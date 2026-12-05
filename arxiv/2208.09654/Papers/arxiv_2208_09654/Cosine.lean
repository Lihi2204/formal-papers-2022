module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Papers.arxiv_2208_09654.Fourier

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Characterization of the Cosine Transform via Cosine Convolution

Formalization of the cosine transform, cosine convolution, d'Alembert property for even
functions, and convolution characterization of the cosine transform on a locally compact abelian
group `G` with regular Haar measure `μ` (Section 2 of Mateusz Krukowski, *Integral transforms
characterized by convolution*, `arXiv:2208.09654v1`).

## Main declarations

* `Papers.arxiv_2208_09654.IsCosineFunction`, `Papers.arxiv_2208_09654.CosineClass`: bounded
  continuous nonzero solutions `χ : G →ᵇ ℂ` to d'Alembert's functional equation
  `χ x * χ y = (χ (x + y) + χ (x - y)) / 2`, together with `χ 0 = 1`, `χ (-y) = χ y`,
  `‖χ x‖ ≤ 1`, the constant witness `1 : CosineClass G`, real cosines
  `Papers.arxiv_2208_09654.CosineClass.realCosine` on `ℝ`, and the classification
  `Papers.arxiv_2208_09654.CosineClass.exists_realCosine_eq`,
  `Papers.arxiv_2208_09654.CosineClass.surjective_realCosine`, and
  `Papers.arxiv_2208_09654.CosineClass.range_realCosine` identifying
  `CosineClass ℝ` with `{ x ↦ cos (y * x) | y ∈ ℝ }`.
* `Papers.arxiv_2208_09654.lcaInv`, `Papers.arxiv_2208_09654.IsEvenL1`: isometric reflection
  `f ↦ (x ↦ f (-x))` on `Lp ℂ 1 μ` and the predicate for even `L¹` functions.
* `Papers.arxiv_2208_09654.cosineConv`, `Papers.arxiv_2208_09654.cosineConv_eq_integral`,
  `Papers.arxiv_2208_09654.norm_cosineConv_le`: the cosine convolution `f ⋆_𝒞 g` as a bounded
  bilinear operator `Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ` defined by an `L¹`-valued Bochner
  integral using `Papers.arxiv_2208_09654.lcaShift` from `Papers.arxiv_2208_09654.Fourier`,
  together with Young's inequality `‖cosineConv μ f g‖ ≤ ‖f‖ * ‖g‖` and pointwise integral
  identities (`Papers.arxiv_2208_09654.coeFn_cosineConv_eq_integral` and
  `Papers.arxiv_2208_09654.coeFn_cosineConv_of_continuous_hasCompactSupport`).
* `Papers.arxiv_2208_09654.cosineTransform`, `Papers.arxiv_2208_09654.cosineTransformLpTop`,
  `Papers.arxiv_2208_09654.cosineEvalWithZero`,
  `Papers.arxiv_2208_09654.cosineTransform_cosineConv`: the cosine transform
  `𝒞(f)(χ) = ∫ x, f x * χ x ∂μ`, its bounded operator realization into
  `lp (fun _ : CosineClass G ↦ ℂ) ∞`, and its multiplicativity on cosine convolutions.
* `Papers.arxiv_2208_09654.cosineConv_lcaShift_of_isEvenL1`: the d'Alembert identity for cosine
  convolutions of shifts `Papers.arxiv_2208_09654.lcaShift` of an even `L¹` function.
* `Papers.arxiv_2208_09654.exists_isEvenL1_apply_ne_zero`: existence of an even `L¹` function at
  which a multiplicative operator does not vanish.
* `Papers.arxiv_2208_09654.characterization_of_cosineTransform`: any bounded linear operator
  `T : Lp ℂ 1 μ →L[ℂ] lp (fun _ : CosineClass G ↦ ℂ) ∞` satisfying
  `T (cosineConv μ f g) = T f * T g` factors as `T f = cosineEvalWithZero μ f ∘ θ` for a map
  `θ : CosineClass G → WithZero (CosineClass G)` vanishing precisely where `T (·) φ ≡ 0`,
  accompanied by the non-vacuity witness
  `Papers.arxiv_2208_09654.characterization_of_cosineTransform_real_witness`.

## Source correspondence

Formalization of the cosine-transform half of Section 2 (`main.tex`,
`arXiv:2208.09654v1`, lines 211–338):
* `\label{cosinetransform}`, `\label{cosineconvolution}` (lines 211–233):
  `IsCosineFunction`, `CosineClass`, `CosineClass.realCosine`, `CosineClass.exists_realCosine_eq`,
  `CosineClass.surjective_realCosine`, `CosineClass.range_realCosine`, `cosineConv`,
  `cosineTransform`, `cosineTransformLpTop`, `cosineEvalWithZero`, `cosineTransform_cosineConv`.
* `\label{dAlembertproperty}` (lines 237–244): `cosineConv_lcaShift_of_isEvenL1`.
* `\label{existenceofevenfunction}` (lines 248–258): `exists_isEvenL1_apply_ne_zero`.
* `\label{cosineconvolutionproperty}`, `\label{mainresultcosine}` (lines 251, 285–294):
  `characterization_of_cosineTransform`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09654

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Pointwise

section CosineClass

/-- Predicate characterizing cosine functions on a topological abelian group `G`: bounded
continuous functions `χ : G →ᵇ ℂ` that are nonzero and satisfy d'Alembert's functional equation
`χ x * χ y = (χ (x + y) + χ (x - y)) / 2`. -/
@[expose]
def IsCosineFunction {G : Type*} [AddCommGroup G] [TopologicalSpace G] (χ : G →ᵇ ℂ) : Prop :=
  χ ≠ 0 ∧ ∀ x y : G, χ x * χ y = (χ (x + y) + χ (x - y)) / 2

/-- Definitional characterization of `IsCosineFunction`. -/
theorem isCosineFunction_def {G : Type*} [AddCommGroup G] [TopologicalSpace G] (χ : G →ᵇ ℂ) :
    IsCosineFunction χ ↔ χ ≠ 0 ∧ ∀ x y : G, χ x * χ y = (χ (x + y) + χ (x - y)) / 2 :=
  Iff.rfl

/-- Simp characterization of `IsCosineFunction`. -/
@[simp, grind =]
theorem isCosineFunction_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G] (χ : G →ᵇ ℂ) :
    IsCosineFunction χ ↔ χ ≠ 0 ∧ ∀ x y : G, χ x * χ y = (χ (x + y) + χ (x - y)) / 2 :=
  Iff.rfl

/-- The class `COS(G)` of cosine functions on a topological abelian group `G`. -/
@[expose]
def CosineClass (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Type _ :=
  { χ : G →ᵇ ℂ // IsCosineFunction χ }

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

namespace CosineClass

instance instFunLike : FunLike (CosineClass G) G ℂ where
  coe χ := χ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance instBoundedContinuousMapClass : BoundedContinuousMapClass (CosineClass G) G ℂ where
  map_continuous χ := χ.1.continuous
  map_bounded χ := χ.1.bounded

/-- Extensionality for cosine functions on `G`. -/
@[ext]
theorem ext {χ₁ χ₂ : CosineClass G} (h : ∀ x : G, χ₁ x = χ₂ x) : χ₁ = χ₂ :=
  DFunLike.ext _ _ h

/-- Constructor for `CosineClass G` from a bounded continuous function satisfying
`IsCosineFunction`. -/
@[expose]
def mk (χ : G →ᵇ ℂ) (hχ : IsCosineFunction χ) : CosineClass G :=
  ⟨χ, hχ⟩

/-- Evaluation of a cosine function constructed from `CosineClass.mk`. -/
@[simp, grind =]
theorem coe_mk (χ : G →ᵇ ℂ) (hχ : IsCosineFunction χ) (x : G) :
    CosineClass.mk χ hχ x = χ x :=
  (rfl)

/-- Coercion of a cosine function to `G →ᵇ ℂ` agrees pointwise with `FunLike` coercion. -/
theorem coe_val (χ : CosineClass G) : (χ.1 : G → ℂ) = χ :=
  (rfl)

/-- Evaluation of the underlying bounded continuous function agrees with `FunLike` application. -/
@[simp, grind =]
theorem val_apply (χ : CosineClass G) (x : G) : χ.1 x = χ x :=
  (rfl)

/-- A cosine function is nonzero as a bounded continuous function. -/
theorem ne_zero (χ : CosineClass G) : χ.1 ≠ 0 :=
  χ.2.1

/-- D'Alembert's functional equation for `χ : CosineClass G`. -/
theorem dAlembert (χ : CosineClass G) (x y : G) :
    χ x * χ y = (χ (x + y) + χ (x - y)) / 2 :=
  χ.2.2 x y

/-- Every cosine function is continuous. -/
@[fun_prop]
theorem continuous (χ : CosineClass G) : Continuous χ :=
  χ.1.continuous

/-- Every cosine function takes the value `1` at `0`. -/
@[simp, grind =]
theorem apply_zero (χ : CosineClass G) : χ 0 = 1 := by
  have h00 : χ 0 * χ 0 = χ 0 := by
    have h := χ.dAlembert 0 0
    rw [add_zero, sub_zero, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at h
    exact h
  have h0_or_1 : χ 0 = 0 ∨ χ 0 = 1 := by
    have hfac : χ 0 * (χ 0 - 1) = 0 := by linear_combination h00
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h0_or_1 with h0 | h1
  · exfalso
    apply χ.ne_zero
    ext x
    have hx := χ.dAlembert x 0
    rw [h0, mul_zero, add_zero, sub_zero, ← two_mul,
      mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at hx
    exact hx.symm
  · exact h1

/-- Every cosine function is even: `χ (-y) = χ y`. -/
@[simp, grind =]
theorem apply_neg (χ : CosineClass G) (y : G) : χ (-y) = χ y := by
  have h := χ.dAlembert 0 y
  rw [apply_zero, one_mul, zero_add, zero_sub] at h
  have h2 : χ y * 2 = χ y + χ (-y) := (eq_div_iff (two_ne_zero' ℂ)).mp h
  linear_combination -h2

/-- Every cosine function equals the average of its values at `y` and `-y`. -/
theorem apply_eq_mean (χ : CosineClass G) (y : G) : χ y = (χ y + χ (-y)) / 2 := by
  rw [apply_neg, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]

private lemma complex_exists_sq (w : ℂ) : ∃ d : ℂ, d ^ 2 = w := by
  let r : ℝ := ‖w‖
  have hr_ge : |w.re| ≤ r := Complex.abs_re_le_norm w
  have hpos1 : 0 ≤ (r + w.re) / 2 := by linarith [abs_le.mp hr_ge]
  have hpos2 : 0 ≤ (r - w.re) / 2 := by linarith [abs_le.mp hr_ge]
  let u : ℝ := Real.sqrt ((r + w.re) / 2)
  let s : ℝ := if 0 ≤ w.im then 1 else -1
  let v : ℝ := s * Real.sqrt ((r - w.re) / 2)
  refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    have hu : u * u = (r + w.re) / 2 := Real.mul_self_sqrt hpos1
    have hv : v * v = (r - w.re) / 2 := by
      have hs : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
      calc
        v * v = (s * s) * (Real.sqrt ((r - w.re) / 2) * Real.sqrt ((r - w.re) / 2)) := by
          dsimp [v]; ring
        _ = (r - w.re) / 2 := by rw [hs, one_mul, Real.mul_self_sqrt hpos2]
    linarith
  · simp only [sq, Complex.mul_im]
    have hr2 : r ^ 2 - w.re ^ 2 = w.im ^ 2 := by
      have hnorm : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [show r = ‖w‖ from rfl, Complex.norm_eq_sqrt_sq_add_sq]
        exact Real.sq_sqrt (by positivity)
      linarith
    have huv : (u * Real.sqrt ((r - w.re) / 2)) ^ 2 = (w.im / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
      nlinarith [hr2]
    have hsqrt : u * Real.sqrt ((r - w.re) / 2) = |w.im| / 2 := by
      have hnn : 0 ≤ u * Real.sqrt ((r - w.re) / 2) := by positivity
      have hsq' : (u * Real.sqrt ((r - w.re) / 2)) ^ 2 = (|w.im| / 2) ^ 2 := by
        rw [huv]; simp [div_pow, sq_abs]
      have hroot := congrArg Real.sqrt hsq'
      rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at hroot
    calc
      u * v + v * u = 2 * s * (u * Real.sqrt ((r - w.re) / 2)) := by dsimp [v]; ring
      _ = 2 * s * (|w.im| / 2) := by rw [hsqrt]
      _ = s * |w.im| := by ring
      _ = w.im := by
        dsimp [s]
        split_ifs with him
        · rw [one_mul, abs_of_nonneg him]
        · rw [neg_one_mul, abs_of_neg (not_le.mp him), neg_neg]

private lemma apply_nsmul_chebyshev (χ : CosineClass G) (x : G) (z : ℂ) (hz : z ≠ 0)
    (hsum : (z + z⁻¹) / 2 = χ x) (n : ℕ) :
    χ (n • x) = (z ^ n + (z⁻¹) ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hsum.symm
  | more n ih0 ih1 =>
    have hstep := χ.dAlembert ((n + 1) • x) x
    have hadd : (n + 1) • x + x = (n + 2) • x := by
      rw [add_nsmul, add_nsmul, one_nsmul, two_nsmul, add_assoc]
    have hsub : (n + 1) • x - x = n • x := by
      rw [add_nsmul, one_nsmul, add_sub_cancel_right]
    rw [hadd, hsub] at hstep
    have hsolve : χ ((n + 2) • x) = 2 * χ ((n + 1) • x) * χ x - χ (n • x) := by
      linear_combination -2 * hstep
    rw [hsolve, ih1, ih0, ← hsum]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      2 * ((z ^ (n + 1) + (z⁻¹) ^ (n + 1)) / 2) * ((z + z⁻¹) / 2) - (z ^ n + (z⁻¹) ^ n) / 2
          = (z ^ (n + 1) * z + z ^ n * (z * z⁻¹) + (z⁻¹) ^ n * (z⁻¹ * z) +
              (z⁻¹) ^ (n + 1) * z⁻¹ - z ^ n - (z⁻¹) ^ n) / 2 := by
            ring
      _ = (z ^ (n + 2) + (z⁻¹) ^ (n + 2)) / 2 := by
            rw [hzz, mul_comm z⁻¹ z, hzz]
            ring

private lemma not_one_lt_norm_chebyshev (χ : CosineClass G) (x : G) (z : ℂ) (hz : z ≠ 0)
    (hsum : (z + z⁻¹) / 2 = χ x) : ¬ 1 < ‖z‖ := by
  intro hz1
  have hzinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz1
  have hbdd : ∀ n : ℕ, ‖χ (n • x)‖ ≤ ‖χ.1‖ := fun n => χ.1.norm_coe_le_norm (n • x)
  have hlow : ∀ n : ℕ, (‖z‖ ^ n - 1) / 2 ≤ ‖χ (n • x)‖ := by
    intro n
    rw [apply_nsmul_chebyshev χ x z hz hsum n, norm_div, Complex.norm_ofNat]
    have htri : ‖z ^ n‖ - ‖(z⁻¹) ^ n‖ ≤ ‖z ^ n + (z⁻¹) ^ n‖ := by
      have := norm_sub_le (z ^ n + (z⁻¹) ^ n) ((z⁻¹) ^ n)
      simp only [add_sub_cancel_right] at this
      linarith
    have hinv_le : ‖(z⁻¹) ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hzinv.le
    rw [norm_pow] at htri
    linarith
  have htend : Tendsto (fun n : ℕ => ‖z‖ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hz1
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (2 * ‖χ.1‖ + 1)).exists
  have h1 := (hlow n).trans (hbdd n)
  linarith

/-- Every bounded cosine function satisfies `‖χ x‖ ≤ 1` for all `x : G`. -/
theorem norm_apply_le_one (χ : CosineClass G) (x : G) : ‖χ x‖ ≤ 1 := by
  let c : ℂ := χ x
  obtain ⟨d, hd⟩ := complex_exists_sq (c ^ 2 - 1)
  let z : ℂ := c + d
  have hzw : z * (c - d) = 1 := by
    calc
      z * (c - d) = c ^ 2 - d ^ 2 := by dsimp [z]; ring
      _ = 1 := by rw [hd]; ring
  have hz : z ≠ 0 := left_ne_zero_of_mul_eq_one hzw
  have hzinv : z⁻¹ = c - d := inv_eq_of_mul_eq_one_right hzw
  have hsum : (z + z⁻¹) / 2 = χ x := by
    rw [hzinv]
    dsimp [z, c]
    ring
  have hz_le : ‖z‖ ≤ 1 := not_lt.mp (not_one_lt_norm_chebyshev χ x z hz hsum)
  have hzinv_le : ‖z⁻¹‖ ≤ 1 := by
    have hsum' : (z⁻¹ + (z⁻¹)⁻¹) / 2 = χ x := by
      rw [inv_inv, add_comm]
      exact hsum
    exact not_lt.mp (not_one_lt_norm_chebyshev χ x z⁻¹ (inv_ne_zero hz) hsum')
  calc
    ‖χ x‖ = ‖(z + z⁻¹) / 2‖ := by rw [hsum]
    _ = ‖z + z⁻¹‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖z‖ + ‖z⁻¹‖) / 2 := by gcongr; exact norm_add_le z z⁻¹
    _ ≤ (1 + 1) / 2 := by gcongr
    _ = 1 := by norm_num

/-- Every cosine function has unit supremum norm `‖χ.1‖ = 1`. -/
theorem norm_val_eq_one (χ : CosineClass G) : ‖χ.1‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (BoundedContinuousFunction.norm_le zero_le_one).2 χ.norm_apply_le_one
  · simpa [apply_zero] using χ.1.norm_coe_le_norm 0

/-- The constant function `1` is a cosine function on any topological abelian group. -/
theorem isCosineFunction_one : IsCosineFunction (1 : G →ᵇ ℂ) := by
  refine ⟨?_, fun x y => by norm_num⟩
  intro h
  have h0 : (1 : G →ᵇ ℂ) 0 = (0 : G →ᵇ ℂ) 0 := DFunLike.congr_fun h 0
  norm_num at h0

instance instOne : One (CosineClass G) :=
  ⟨⟨1, isCosineFunction_one⟩⟩

instance instInhabited : Inhabited (CosineClass G) :=
  ⟨1⟩

/-- Definitional form of the constant cosine function `1 : CosineClass G`. -/
theorem one_def : (1 : CosineClass G) = ⟨1, isCosineFunction_one⟩ :=
  (rfl)

/-- Evaluation of the constant cosine function `1 : CosineClass G`. -/
@[simp, grind =]
theorem one_apply (x : G) : (1 : CosineClass G) x = 1 :=
  (rfl)

/-- Real cosine functions `x ↦ cos (y * x)` as elements of `CosineClass ℝ`. -/
def realCosine (y : ℝ) : CosineClass ℝ :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ => (Real.cos (y * x) : ℂ)) (by fun_prop) 1 fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one (y * x),
    by
      refine ⟨?_, fun x z => ?_⟩
      · intro h
        have h0 := DFunLike.congr_fun h 0
        simp at h0
      · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        norm_cast
        rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
        ring⟩

/-- Definitional form of `realCosine`. -/
theorem realCosine_def (y : ℝ) :
    (realCosine y : ℝ → ℂ) = fun x => (Real.cos (y * x) : ℂ) :=
  (rfl)

/-- Evaluation of `realCosine y` at `x : ℝ`. -/
@[simp, grind =]
theorem realCosine_apply (y x : ℝ) : realCosine y x = (Real.cos (y * x) : ℂ) :=
  (rfl)

instance instNontrivialReal : Nontrivial (CosineClass ℝ) := by
  refine ⟨⟨realCosine 0, realCosine Real.pi, fun h => ?_⟩⟩
  have h1 := DFunLike.congr_fun h 1
  simp only [realCosine_apply, Real.cos_zero, Complex.ofReal_one, mul_one,
    Real.cos_pi, Complex.ofReal_neg] at h1
  norm_num at h1

private lemma realCosine_exists_ode (χ : CosineClass ℝ) :
    ∃ χ' χ'' : ℝ → ℂ, (∀ x, HasDerivAt χ (χ' x) x) ∧ (∀ x, HasDerivAt χ' (χ'' x) x) ∧
      χ' 0 = 0 ∧ ∀ x, χ'' x = χ'' 0 * χ x := by
  have hre : Continuous (fun t : ℝ => (χ t).re) := Complex.continuous_re.comp χ.continuous
  obtain ⟨a, ha_pos, ha_ge⟩ := Metric.eventually_nhds_iff.mp ((hre.continuousAt (x := 0)).eventually
    (Ioi_mem_nhds (a := (1 / 2 : ℝ)) (by dsimp only; rw [χ.apply_zero, Complex.one_re]; norm_num)))
  have hb : 0 < a / 2 := half_pos ha_pos
  let C : ℂ := ∫ t in (0 : ℝ)..(a / 2), χ t
  have hC : C ≠ 0 := fun h0C => by
    have hlow : ∫ _ in Set.Ioc 0 (a / 2), (1 / 2 : ℝ) ∂volume ≤
        ∫ t in Set.Ioc 0 (a / 2), (χ t).re ∂volume :=
      setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        hre.integrableOn_Ioc measurableSet_Ioc fun t ht => (ha_ge (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])).le
    have hCre : (∫ t in Set.Ioc 0 (a / 2), (χ t).re ∂volume) = C.re := by
      simpa [C, intervalIntegral.integral_of_le hb.le] using Complex.reCLM.integral_comp_comm
        (χ.continuous.integrableOn_Ioc (a := 0) (b := a / 2) (μ := volume))
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hb.le, hCre, h0C, Complex.zero_re] at hlow; linarith
  have hχ_eq : ∀ x : ℝ, χ x = (2 * C)⁻¹ * ((∫ t in (0 : ℝ)..(x + a / 2), χ t) -
      ∫ t in (0 : ℝ)..(x - a / 2), χ t) := fun x => by
    have h1 : χ x * C = (∫ u in (x - a / 2)..(x + a / 2), χ u) / 2 := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun y _ =>
        χ.dAlembert x y, intervalIntegral.integral_div, intervalIntegral.integral_add
          ((by fun_prop : Continuous fun y : ℝ => χ (x + y)).intervalIntegrable 0 (a / 2))
          ((by fun_prop : Continuous fun y : ℝ => χ (x - y)).intervalIntegrable 0 (a / 2)),
        intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left]
      simpa [add_comm] using intervalIntegral.integral_add_adjacent_intervals
        (χ.continuous.intervalIntegrable (x - a / 2) x)
        (χ.continuous.intervalIntegrable x (x + a / 2))
    have h2 : χ x * (2 * C) = (∫ t in (0 : ℝ)..(x + a / 2), χ t) -
        ∫ t in (0 : ℝ)..(x - a / 2), χ t := by
      linear_combination (eq_div_iff (two_ne_zero' ℂ)).mp h1 +
        intervalIntegral.integral_add_adjacent_intervals (μ :=
          volume) (χ.continuous.intervalIntegrable
          0 (x - a / 2)) (χ.continuous.intervalIntegrable (x - a / 2) (x + a / 2))
    rw [← mul_inv_cancel_right₀ (mul_ne_zero (two_ne_zero' ℂ) hC) (χ x), h2, mul_comm]
  have hd : ∀ g g' : ℝ → ℂ, (∀ u, HasDerivAt g (g' u) u) → ∀ x : ℝ,
      HasDerivAt (fun u : ℝ => (2 * C)⁻¹ * (g (u + a / 2) - g (u - a / 2)))
        ((2 * C)⁻¹ * (g' (x + a / 2) - g' (x - a / 2))) x := fun g g' hg x =>
    ((((hg (x + a / 2)).scomp x ((hasDerivAt_id x).add_const (a / 2))).sub ((hg (x - a / 2)).scomp
      x ((hasDerivAt_id x).sub_const (a / 2)))).const_mul (2 * C)⁻¹).congr_deriv (by simp)
  let χ' : ℝ → ℂ := fun x => (2 * C)⁻¹ * (χ (x + a / 2) - χ (x - a / 2))
  have hχ' : ∀ x : ℝ, HasDerivAt χ (χ' x) x := fun x => (hd (fun u => ∫ t in (0 : ℝ)..u, χ t) χ
    (fun u => intervalIntegral.integral_hasDerivAt_right (χ.continuous.intervalIntegrable 0 u)
      χ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter χ.continuous.continuousAt)
    x).congr_of_eventuallyEq (Eventually.of_forall hχ_eq)
  refine ⟨χ', _, hχ', hd χ χ' hχ', by simp [χ'], fun x => ?_⟩
  have h1 : ∀ y : ℝ, χ x * χ' y = (χ' (x + y) - χ' (x - y)) / 2 := fun y =>
    ((hχ' y).const_mul (χ x)).unique (((((hχ' (x + y)).scomp y ((hasDerivAt_id y).const_add
      x)).add ((hχ' (x - y)).scomp y ((hasDerivAt_id y).const_sub x))).div_const 2).congr_deriv
      (by simp [sub_eq_add_neg]) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t => χ.dAlembert x t))
  exact (((((hd χ χ' hχ' (x + 0)).scomp 0 ((hasDerivAt_id 0).const_add x)).sub ((hd χ χ' hχ'
    (x - 0)).scomp 0 ((hasDerivAt_id 0).const_sub x))).div_const 2).congr_deriv (by
      simp only [add_zero, sub_zero, one_smul, neg_one_smul, sub_neg_eq_add]; ring) |>.unique
    (((hd χ χ' hχ' 0).const_mul (χ x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (h1 y).symm))).trans (mul_comm _ _)

/-- Every continuous bounded cosine function on `ℝ` has the form `x ↦ cos (y * x)` for some
`y : ℝ`. -/
theorem exists_realCosine_eq (χ : CosineClass ℝ) : ∃ y : ℝ, χ = realCosine y := by
  obtain ⟨χ', χ'', hχ', hχ'', hχ'0, hode⟩ := realCosine_exists_ode χ
  obtain ⟨μ, hμ⟩ := complex_exists_sq (χ'' 0)
  by_cases hμ0 : μ = 0
  · refine ⟨0, CosineClass.ext fun x => ?_⟩
    have hc := is_const_of_deriv_eq_zero (fun t => (hχ'' t).differentiableAt) fun t => by
      rw [(hχ'' t).deriv, hode t, ← hμ, hμ0]; ring
    simpa [χ.apply_zero] using is_const_of_deriv_eq_zero (fun t => (hχ' t).differentiableAt)
      (fun t => by rw [(hχ' t).deriv, hc t 0, hχ'0]) x 0
  · have hH : ∀ s : ℂ, s ^ 2 = μ ^ 2 →
        ∀ x : ℝ, Complex.exp (-s * (x : ℂ)) * (χ' x + s * χ x) = s := fun s hs x => by
      have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-s * (u : ℂ)) * (χ' u + s * χ u))
          0 t := fun t => ((((Complex.hasDerivAt_exp (-s * (t : ℂ))).comp (t : ℂ) ((hasDerivAt_id
          (t : ℂ)).const_mul (-s))).comp_ofReal).mul ((hχ'' t).add ((hχ' t).const_mul
          s))).congr_deriv (by
            dsimp only [Function.comp_apply, Pi.add_apply]; rw [hode t, ← hμ, ← hs]; ring)
      simpa [hχ'0] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) x 0
    have hχ_exp : ∀ x : ℝ, χ x = (Complex.exp (μ * x) + Complex.exp (-μ * x)) / 2 := fun x => by
      have h3 : μ * (2 * χ x - (Complex.exp (μ * x) + Complex.exp (-μ * x))) = 0 := by
        linear_combination congrArg (Complex.exp (μ * x) * ·) (hH μ rfl x) -
          congrArg (Complex.exp (-μ * x) * ·) (hH (-μ) (neg_sq μ) x) -
          (by rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero] : Complex.exp
            (μ * x) * Complex.exp (-μ * x) = 1) * (χ' x + μ * χ x) + (by rw [← Complex.exp_add,
            neg_mul, neg_neg, neg_add_cancel, Complex.exp_zero] : Complex.exp (-μ * x) *
            Complex.exp (- -μ * x) = 1) * (χ' x + -μ * χ x)
      linear_combination (mul_eq_zero.mp h3).resolve_left hμ0 / 2
    have hre0 : μ.re = 0 := by
      by_contra hre
      have htri := norm_sub_le (Complex.exp (μ * ((3 / μ.re : ℝ) : ℂ)) + Complex.exp (-μ *
        ((3 / μ.re : ℝ) : ℂ))) (Complex.exp (-μ * ((3 / μ.re : ℝ) : ℂ)))
      have hbdd := χ.norm_apply_le_one (3 / μ.re)
      rw [hχ_exp _, norm_div, Complex.norm_ofNat, neg_mul] at hbdd
      rw [add_sub_cancel_right, Complex.norm_exp, Complex.norm_exp, neg_mul, Complex.neg_re, show
        (μ * ((3 / μ.re : ℝ) : ℂ)).re = 3 by simp [Complex.mul_re, mul_div_cancel₀ 3 hre]] at htri
      linarith [Real.add_one_le_exp (3 : ℝ), Real.exp_le_one_iff.mpr (by norm_num : (-3 : ℝ) ≤ 0)]
    refine ⟨μ.im, CosineClass.ext fun x => ?_⟩
    rw [realCosine_apply, Complex.ofReal_cos, hχ_exp x, show μ * (x : ℂ) = ((μ.im * x : ℝ) : ℂ) *
      Complex.I by apply Complex.ext <;> simp [hre0, mul_comm], show -μ * (x : ℂ) = (-((μ.im * x :
      ℝ) : ℂ)) * Complex.I by apply Complex.ext <;> simp [hre0, mul_comm], Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul]
    ring

/-- The parametrization `y ↦ (x ↦ cos (y * x))` of `CosineClass ℝ` is surjective. -/
theorem surjective_realCosine : Function.Surjective CosineClass.realCosine := fun χ =>
  let ⟨y, hy⟩ := exists_realCosine_eq χ; ⟨y, hy.symm⟩

/-- On `ℝ`, `CosineClass ℝ` coincides with `{ x ↦ cos (y * x) | y ∈ ℝ }`. -/
theorem range_realCosine : Set.range CosineClass.realCosine = Set.univ :=
  surjective_realCosine.range_eq

end CosineClass
end CosineClass

section InversionAndEven

variable {G : Type*} [InvolutiveNeg G] [MeasurableSpace G] [MeasurableNeg G]

/-- Isometric reflection operator `f ↦ (x ↦ f (-x))` on `Lp ℂ 1 μ`. -/
def lcaInv (μ : Measure G) [μ.IsNegInvariant] : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg μ)
    (Measure.measurePreserving_neg μ) (Filter.EventuallyEq.of_eq (funext neg_neg))

/-- Definitional unfolding of `lcaInv` to `Lp.compMeasurePreserving`. -/
theorem lcaInv_def (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 1 μ) :
    lcaInv μ f = Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg μ) f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ f

/-- Almost-everywhere evaluation of `lcaInv μ f`. -/
theorem coeFn_lcaInv (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 1 μ) :
    ⇑(lcaInv μ f) =ᵐ[μ] fun x => f (-x) := by
  rw [lcaInv]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

/-- Applying `lcaInv` twice yields the identity. -/
@[simp, grind =]
theorem lcaInv_lcaInv (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 1 μ) :
    lcaInv μ (lcaInv μ f) = f := by
  simpa only [lcaInv_def] using
    Lp.leftInverse_compMeasurePreserving (E := ℂ) (p := 1)
      (Measure.measurePreserving_neg μ) (Measure.measurePreserving_neg μ)
      (Filter.EventuallyEq.of_eq (funext neg_neg)) f

/-- `lcaInv` is its own inverse. -/
@[simp, grind =]
theorem lcaInv_symm (μ : Measure G) [μ.IsNegInvariant] : (lcaInv μ).symm = lcaInv μ := by
  refine LinearIsometryEquiv.ext fun f => ?_
  rw [LinearIsometryEquiv.symm_apply_eq, lcaInv_lcaInv]

/-- `lcaInv` preserves the `L¹` norm. -/
theorem norm_lcaInv (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 1 μ) : ‖lcaInv μ f‖ = ‖f‖ :=
  (lcaInv μ).norm_map f

/-- Predicate expressing that `g : Lp ℂ 1 μ` is even (`lcaInv μ g = g`). -/
@[expose]
def IsEvenL1 (μ : Measure G) [μ.IsNegInvariant] (g : Lp ℂ 1 μ) : Prop :=
  lcaInv μ g = g

/-- Definitional characterization of `IsEvenL1`. -/
theorem isEvenL1_def (μ : Measure G) [μ.IsNegInvariant] (g : Lp ℂ 1 μ) :
    IsEvenL1 μ g ↔ lcaInv μ g = g :=
  Iff.rfl

/-- Simp characterization of `IsEvenL1`. -/
@[simp, grind =]
theorem isEvenL1_iff (μ : Measure G) [μ.IsNegInvariant] (g : Lp ℂ 1 μ) :
    IsEvenL1 μ g ↔ lcaInv μ g = g :=
  Iff.rfl

/-- Pointwise almost-everywhere characterization of `IsEvenL1`. -/
theorem isEvenL1_iff_ae (μ : Measure G) [μ.IsNegInvariant] (g : Lp ℂ 1 μ) :
    IsEvenL1 μ g ↔ (g : G → ℂ) =ᵐ[μ] fun x => g (-x) := by
  rw [isEvenL1_iff]
  constructor
  · intro hg
    filter_upwards [coeFn_lcaInv μ g] with x hx
    conv_lhs => rw [← hg]
    exact hx
  · intro h
    apply Lp.ext
    exact (coeFn_lcaInv μ g).trans h.symm

/-- Scalar multiples of an even `L¹` function remain even. -/
theorem isEvenL1_smul (μ : Measure G) [μ.IsNegInvariant] {g : Lp ℂ 1 μ}
    (hg : IsEvenL1 μ g) (c : ℂ) : IsEvenL1 μ (c • g) := by
  rw [isEvenL1_iff, map_smul, hg]

/-- Symmetrizing any `L¹` function via `f + lcaInv μ f` produces an even `L¹` function. -/
theorem isEvenL1_add_lcaInv (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 1 μ) :
    IsEvenL1 μ (f + lcaInv μ f) := by
  rw [isEvenL1_iff, map_add, lcaInv_lcaInv, add_comm]

end InversionAndEven

section CosineConvolution

section AvgShiftHelper

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [μ.IsAddRightInvariant]

private def cosineAvgShift (g : Lp ℂ 1 μ) (u : G) : Lp ℂ 1 μ :=
  (2 : ℂ)⁻¹ • (lcaShift μ (-u) g + lcaShift μ u g)

private lemma norm_cosineAvgShift_le (g : Lp ℂ 1 μ) (u : G) :
    ‖cosineAvgShift μ g u‖ ≤ ‖g‖ := by
  dsimp only [cosineAvgShift]
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  calc
    (2 : ℝ)⁻¹ * ‖lcaShift μ (-u) g + lcaShift μ u g‖
        ≤ (2 : ℝ)⁻¹ * (‖lcaShift μ (-u) g‖ + ‖lcaShift μ u g‖) := by
          gcongr; exact norm_add_le _ _
    _ = (2 : ℝ)⁻¹ * (‖g‖ + ‖g‖) := by simp
    _ = ‖g‖ := by ring

private lemma norm_integral_cosineConv_le (f g : Lp ℂ 1 μ) :
    ‖∫ u : G, f u • cosineAvgShift μ g u ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  calc
    ‖∫ u : G, f u • cosineAvgShift μ g u ∂μ‖
        ≤ ∫ u : G, ‖f u‖ * ‖g‖ ∂μ := by
          refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
            (Eventually.of_forall fun u => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_cosineAvgShift_le μ g u) (norm_nonneg _)
    _ = (∫ u : G, ‖f u‖ ∂μ) * ‖g‖ := integral_mul_const _ _
    _ = ‖f‖ * ‖g‖ := by rw [← L1.norm_eq_integral_norm]

private lemma setIntegral_cosineAvgShift (s : Set G) (g : Lp ℂ 1 μ) (u : G) :
    ∫ x in s, cosineAvgShift μ g u x ∂μ = ∫ x in s, (g (x + u) + g (x - u)) / 2 ∂μ := by
  refine integral_congr_ae ?_
  have h1 : ⇑(lcaShift μ (-u) g) =ᵐ[μ] fun x => g (x + u) := by
    filter_upwards [coeFn_lcaShift μ (-u) g] with x hx
    simpa only [sub_neg_eq_add] using hx
  have h2 : ⇑(lcaShift μ u g) =ᵐ[μ] fun x => g (x - u) := coeFn_lcaShift μ u g
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (2 : ℂ)⁻¹
      (lcaShift μ (-u) g + lcaShift μ u g)),
    ae_restrict_of_ae (Lp.coeFn_add (lcaShift μ (-u) g) (lcaShift μ u g)),
    ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hsmul hadd hx1 hx2
  dsimp only [cosineAvgShift]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hx1, hx2, smul_eq_mul]
  ring

end AvgShiftHelper

section InnerRegularSmul

variable {G : Type*} [TopologicalSpace G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.InnerRegularCompactLTTop]

private lemma integrable_lp_smul_continuous_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : Lp ℂ 1 μ) {h : G → E} (hh : Continuous h) {C : ℝ}
    (hC : ∀ u : G, ‖h u‖ ≤ C) :
    Integrable (fun u : G => f u • h u) μ := by
  have hmeas : AEStronglyMeasurable (fun u : G => f u • h u) μ :=
    (Lp.finStronglyMeasurable f one_ne_zero
      ENNReal.one_ne_top).aefinStronglyMeasurable.aestronglyMeasurable_smul hh
  refine ((L1.integrable_coeFn f).norm.mul_const C).mono' hmeas (Eventually.of_forall fun u => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _)

end InnerRegularSmul

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]

private lemma continuous_cosineAvgShift (g : Lp ℂ 1 μ) :
    Continuous (cosineAvgShift μ g) := by
  have h1 : Continuous fun u : G => lcaShift μ (-u) g :=
    (continuous_lcaShift μ g).comp continuous_neg
  have h2 : Continuous fun u : G => lcaShift μ u g :=
    continuous_lcaShift μ g
  exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (h1.add h2)

private lemma integrable_cosineConv_integrand (f g : Lp ℂ 1 μ) :
    Integrable (fun u : G => f u • cosineAvgShift μ g u) μ :=
  integrable_lp_smul_continuous_bounded μ f (continuous_cosineAvgShift μ g)
    (norm_cosineAvgShift_le μ g)

/-- The cosine convolution `f ⋆_𝒞 g` as a bounded bilinear operator
`Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ`, defined via the `L¹(G, μ)`-valued Bochner integral
`∫ u, f u • ((2 : ℂ)⁻¹ • (lcaShift μ (-u) g + lcaShift μ u g)) ∂μ`. -/
def cosineConv : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun f g => ∫ u : G, f u • cosineAvgShift μ g u ∂μ)
      (fun f₁ f₂ g => by
        rw [← integral_add (integrable_cosineConv_integrand μ f₁ g)
          (integrable_cosineConv_integrand μ f₂ g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with u hu
        rw [hu, Pi.add_apply, add_smul])
      (fun c f g => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f g₁ g₂ => by
        have havg : ∀ u : G,
            cosineAvgShift μ (g₁ + g₂) u = cosineAvgShift μ g₁ u + cosineAvgShift μ g₂ u := by
          intro u
          dsimp only [cosineAvgShift]
          rw [map_add, map_add, add_add_add_comm, smul_add]
        simp_rw [havg, smul_add]
        exact integral_add (integrable_cosineConv_integrand μ f g₁)
          (integrable_cosineConv_integrand μ f g₂))
      (fun c f g => by
        have havg : ∀ u : G, cosineAvgShift μ (c • g) u = c • cosineAvgShift μ g u := by
          intro u
          dsimp only [cosineAvgShift]
          rw [map_smul, map_smul, ← smul_add, smul_comm c (2 : ℂ)⁻¹]
        simp_rw [havg, smul_comm (f _) c]
        exact integral_smul c _))
    1 fun f g => by
      dsimp only [LinearMap.mk₂_apply]
      rw [one_mul]
      exact norm_integral_cosineConv_le μ f g

private lemma cosineConv_eq_integral_avg (f g : Lp ℂ 1 μ) :
    cosineConv μ f g = ∫ u : G, f u • cosineAvgShift μ g u ∂μ :=
  (rfl)

/-- Bochner-integral formula for the cosine convolution in `Lp ℂ 1 μ`. -/
theorem cosineConv_eq_integral (f g : Lp ℂ 1 μ) :
    cosineConv μ f g =
      ∫ u : G, f u • ((2 : ℂ)⁻¹ • (lcaShift μ (-u) g + lcaShift μ u g)) ∂μ :=
  (rfl)

/-- Young's inequality for cosine convolution: `‖cosineConv μ f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_cosineConv_le (f g : Lp ℂ 1 μ) : ‖cosineConv μ f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_integral_cosineConv_le μ f g

/-- Operator norm bound for `cosineConv μ`. -/
theorem opNorm_cosineConv_le : ‖cosineConv μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg f) fun g => by
      simpa only [one_mul] using norm_cosineConv_le μ f g

private def setIntegralCLM (s : Set G) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in s, f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (L1.integrable_coeFn f).integrableOn
          (L1.integrable_coeFn g).integrableOn]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply]
      map_smul' := fun c f => by
        dsimp only [RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul] }
    1 fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖∫ x in s, f x ∂μ‖ ≤ ∫ x in s, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f x‖ ∂μ := setIntegral_le_integral (L1.integrable_coeFn f).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
        _ = 1 * ‖f‖ := by rw [one_mul, ← L1.norm_eq_integral_norm]

private lemma setIntegral_cosineConv (s : Set G) (f g : Lp ℂ 1 μ) :
    ∫ x in s, (cosineConv μ f g) x ∂μ =
      ∫ u : G, ∫ x in s, f u * ((g (x + u) + g (x - u)) / 2) ∂μ ∂μ := by
  have hcomm := (setIntegralCLM μ s).integral_comp_comm (integrable_cosineConv_integrand μ f g)
  change setIntegralCLM μ s (cosineConv μ f g) = _
  rw [cosineConv_eq_integral_avg, ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change ∫ x in s, (f u • cosineAvgShift μ g u) x ∂μ = _
  have hsmul : ⇑(f u • cosineAvgShift μ g u) =ᵐ[μ] fun x => f u * cosineAvgShift μ g u x :=
    Lp.coeFn_smul (f u) (cosineAvgShift μ g u)
  rw [integral_congr_ae (ae_restrict_of_ae hsmul), integral_const_mul,
    setIntegral_cosineAvgShift μ s g u, ← integral_const_mul]

/-- Pointwise almost-everywhere formula for the cosine convolution in terms of the integral
`x ↦ ∫ u, f u * ((g (x + u) + g (x - u)) / 2) ∂μ`, assuming `[SFinite μ]` and `[MeasurableAdd₂ G]`.
-/
theorem coeFn_cosineConv_eq_integral [SFinite μ] [MeasurableAdd₂ G] (f g : Lp ℂ 1 μ) :
    ⇑(cosineConv μ f g) =ᵐ[μ] fun x => ∫ u : G, f u * ((g (x + u) + g (x - u)) / 2) ∂μ := by
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hint_sub : Integrable (fun p : G × G => f p.2 * g (p.1 - p.2)) (μ.prod μ) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
  have hint_add : Integrable (fun p : G × G => f p.2 * g (p.1 + p.2)) (μ.prod μ) := by
    have hmeas_add : AEStronglyMeasurable (fun p : G × G => g (p.1 + p.2)) (μ.prod μ) := by
      have hmp : MeasurePreserving (fun p : G × G => (p.2, p.2 + p.1)) (μ.prod μ) (μ.prod μ) :=
        measurePreserving_prod_add_swap μ μ
      have h1 := (Lp.aestronglyMeasurable g).comp_snd (μ := μ)
      have h2 := h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      refine h2.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, add_comm]
    have hmeas : AEStronglyMeasurable (fun p : G × G => f p.2 * g (p.1 + p.2)) (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_snd.mul hmeas_add
    refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · exact (hg.comp_add_right u).const_mul (f u)
    · have heq : (fun u : G => ∫ x : G, ‖f u * g (x + u)‖ ∂μ) = fun u : G => ‖f u‖ * ‖g‖ := by
        ext u
        simp_rw [norm_mul, integral_const_mul, integral_add_right_eq_self (‖g ·‖),
          L1.norm_eq_integral_norm]
      rw [heq]
      exact hf.norm.mul_const ‖g‖
  have hint_prod :
      Integrable (fun p : G × G => f p.2 * ((g (p.1 + p.2) + g (p.1 - p.2)) / 2)) (μ.prod μ) := by
    have hsum := (hint_add.add hint_sub).smul (2 : ℂ)⁻¹
    refine hsum.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hint_pt : Integrable (fun x : G => ∫ u : G, f u * ((g (x + u) + g (x - u)) / 2) ∂μ) μ :=
    hint_prod.integral_prod_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn (cosineConv μ f g))
    hint_pt fun s _ _ => ?_
  rw [setIntegral_cosineConv μ s f g]
  have hint_s : Integrable
      (Function.uncurry fun x u : G => f u * ((g (x + u) + g (x - u)) / 2))
      ((μ.restrict s).prod μ) :=
    hint_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact (integral_integral_swap hint_s).symm

/-- Pointwise almost-everywhere formula for the cosine convolution of compactly supported
continuous functions, without requiring `[SFinite μ]` or `[MeasurableAdd₂ G]`. -/
theorem coeFn_cosineConv_of_continuous_hasCompactSupport {f g : G → ℂ} (hf : Continuous f)
    (hcf : HasCompactSupport f) (hg : Continuous g) (hcg : HasCompactSupport g) :
    ⇑(cosineConv μ ((hf.integrable_of_hasCompactSupport hcf).toL1 f)
        ((hg.integrable_of_hasCompactSupport hcg).toL1 g)) =ᵐ[μ]
      fun x : G => ∫ u : G, f u * ((g (x + u) + g (x - u)) / 2) ∂μ := by
  have hf_int : Integrable f μ := hf.integrable_of_hasCompactSupport hcf
  have hg_int : Integrable g μ := hg.integrable_of_hasCompactSupport hcg
  let F := hf_int.toL1 f
  let G₁ := hg_int.toL1 g
  let Φ : G × G → ℂ := fun p => f p.2 * ((g (p.1 + p.2) + g (p.1 - p.2)) / 2)
  let h_pt : G → ℂ := fun x => ∫ u : G, Φ (x, u) ∂μ
  let Kf : Set G := tsupport f
  let K : Set G := closure (((-tsupport f) + tsupport g) ∪ (tsupport f + tsupport g))
  have hK_comp : IsCompact K :=
    ((hcf.isCompact.neg.add hcg.isCompact).union (hcf.isCompact.add hcg.isCompact)).closure
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_vanish : ∀ x u : G, (x ∉ K ∨ u ∉ Kf) → Φ (x, u) = 0 := by
    intro x u hxu
    by_cases hu : f u = 0
    · simp [Φ, hu]
    have huKf : u ∈ tsupport f := subset_tsupport f hu
    rcases hxu with hx | hu'
    · by_cases h1 : g (x + u) = 0
      · by_cases h2 : g (x - u) = 0
        · simp [Φ, h1, h2]
        · exfalso
          apply hx
          apply subset_closure
          exact Or.inr ⟨u, huKf, x - u, subset_tsupport g h2, add_sub_cancel u x⟩
      · exfalso
        apply hx
        apply subset_closure
        exact Or.inl ⟨-u, Set.neg_mem_neg.mpr huKf, x + u, subset_tsupport g h1,
          by dsimp only; rw [add_comm x u, neg_add_cancel_left]⟩
    · exact absurd huKf hu'
  have hh_cont : Continuous h_pt := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support hcf.isCompact hΦ_cont.continuousOn
      fun x u _ hu => hΦ_vanish x u (Or.inr hu)
  have hh_comp : HasCompactSupport h_pt := by
    refine HasCompactSupport.intro' hK_comp isClosed_closure fun x hx => ?_
    simp only [h_pt]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => hΦ_vanish x u (Or.inl hx))
  have hh_int : Integrable h_pt μ := hh_cont.integrable_of_hasCompactSupport hh_comp
  have hΦ_comp : HasCompactSupport Φ := by
    refine HasCompactSupport.intro' (hK_comp.prod hcf.isCompact)
      (isClosed_closure.prod (isClosed_tsupport f)) fun p hp => ?_
    rw [Set.mem_prod, not_and_or] at hp
    exact hΦ_vanish p.1 p.2 hp
  have hΦ_sm : StronglyMeasurable Φ := hΦ_comp.stronglyMeasurable_of_prod hΦ_cont
  obtain ⟨C, hC⟩ := hΦ_cont.bounded_above_of_compact_support hΦ_comp
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn (cosineConv μ F G₁))
    hh_int fun s _ hμs => ?_
  have hμs_fact : Fact (μ s < ∞) := ⟨hμs⟩
  have hKf_fact : Fact (μ Kf < ∞) := ⟨hcf.isCompact.measure_lt_top⟩
  have hΦ_prod : Integrable (Function.uncurry fun x u : G => Φ (x, u))
      ((μ.restrict s).prod (μ.restrict Kf)) :=
    ⟨hΦ_sm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hC)⟩
  have hswap := integral_integral_swap hΦ_prod
  have hrhs : ∫ x in s, h_pt x ∂μ = ∫ x in s, ∫ u in Kf, Φ (x, u) ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
      hΦ_vanish x u (Or.inr hu)).symm
  have hlhs : ∫ x in s, (cosineConv μ F G₁) x ∂μ = ∫ u in Kf, ∫ x in s, Φ (x, u) ∂μ ∂μ := by
    rw [setIntegral_cosineConv μ s F G₁]
    have hae : (fun u : G => ∫ x in s, F u * ((G₁ (x + u) + G₁ (x - u)) / 2) ∂μ) =ᵐ[μ]
        fun u : G => ∫ x in s, Φ (x, u) ∂μ := by
      filter_upwards [hf_int.coeFn_toL1] with u hu
      have hadd : (fun x : G => G₁ (x + u)) =ᵐ[μ] fun x : G => g (x + u) :=
        (measurePreserving_add_right μ u).quasiMeasurePreserving.ae_eq_comp hg_int.coeFn_toL1
      have hsub : (fun x : G => G₁ (x - u)) =ᵐ[μ] fun x : G => g (x - u) :=
        (measurePreserving_sub_right μ u).quasiMeasurePreserving.ae_eq_comp hg_int.coeFn_toL1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hadd, ae_restrict_of_ae hsub] with x hxa hxb
      dsimp only [Φ]
      rw [hu, hxa, hxb]
    rw [integral_congr_ae hae]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [hΦ_vanish _ u (Or.inr hu)]).symm
  rw [hlhs, hrhs]
  exact hswap.symm

end CosineConvolution

section CosineTransform

section Basic

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

/-- The cosine transform `𝒞(f)(χ) = ∫ x, f x * χ x ∂μ` for `f : Lp ℂ 1 μ` and
`χ : CosineClass G`. -/
def cosineTransform (f : Lp ℂ 1 μ) (χ : CosineClass G) : ℂ :=
  ∫ x : G, f x * χ x ∂μ

/-- Definitional formula for `cosineTransform`. -/
theorem cosineTransform_def (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ f χ = ∫ x : G, f x * χ x ∂μ :=
  (rfl)

/-- Evaluation of `cosineTransform` at `0 : WithZero (CosineClass G)` vs. `CosineClass G`:
extended evaluation `cosineEvalWithZero` sending `0 ↦ 0` and `(χ : CosineClass G) ↦ 𝒞(f)(χ)`. -/
@[expose]
def cosineEvalWithZero (f : Lp ℂ 1 μ) : WithZero (CosineClass G) → ℂ :=
  WithZero.recZeroCoe 0 (cosineTransform μ f)

/-- Definitional unfolding of `cosineEvalWithZero`. -/
theorem cosineEvalWithZero_def (f : Lp ℂ 1 μ) :
    cosineEvalWithZero μ f = WithZero.recZeroCoe 0 (cosineTransform μ f) :=
  (rfl)

/-- `cosineEvalWithZero` vanishes at `0`. -/
@[simp, grind =]
theorem cosineEvalWithZero_zero (f : Lp ℂ 1 μ) :
    cosineEvalWithZero μ f 0 = 0 :=
  (rfl)

/-- On `CosineClass G`, `cosineEvalWithZero` agrees with `cosineTransform`. -/
@[simp, grind =]
theorem cosineEvalWithZero_coe (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineEvalWithZero μ f (χ : WithZero (CosineClass G)) = cosineTransform μ f χ :=
  (rfl)

/-- The cosine transform of `0` is `0`. -/
@[simp, grind =]
theorem cosineTransform_zero (χ : CosineClass G) : cosineTransform μ 0 χ = 0 := by
  rw [cosineTransform_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 1 μ] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

/-- Homogeneity of the cosine transform under `ℂ`-scalar multiplication. -/
@[simp, grind =]
theorem cosineTransform_smul (c : ℂ) (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ (c • f) χ = c * cosineTransform μ f χ := by
  rw [cosineTransform_def, cosineTransform_def, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Negation under the cosine transform. -/
@[simp, grind =]
theorem cosineTransform_neg (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ (-f) χ = -cosineTransform μ f χ := by
  simpa only [neg_one_smul, neg_one_mul] using cosineTransform_smul μ (-1) f χ

section Linear

variable [BorelSpace G]

private lemma integrable_mul_cosineClass (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    Integrable (fun x : G => f x * χ x) μ := by
  have hmeas : AEStronglyMeasurable (fun x : G => f x * χ x) μ :=
    (Lp.aestronglyMeasurable f).mul χ.continuous.aestronglyMeasurable
  refine ((L1.integrable_coeFn f).norm.mul_const 1).mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (χ.norm_apply_le_one x) (norm_nonneg _)

/-- Additivity of the cosine transform. -/
@[simp, grind =]
theorem cosineTransform_add (f g : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ (f + g) χ = cosineTransform μ f χ + cosineTransform μ g χ := by
  rw [cosineTransform_def, cosineTransform_def, cosineTransform_def,
    ← integral_add (integrable_mul_cosineClass μ f χ) (integrable_mul_cosineClass μ g χ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx, Pi.add_apply, add_mul]

/-- Linearity of the cosine transform under subtraction. -/
@[simp, grind =]
theorem cosineTransform_sub (f g : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ (f - g) χ = cosineTransform μ f χ - cosineTransform μ g χ := by
  rw [sub_eq_add_neg, cosineTransform_add, cosineTransform_neg, sub_eq_add_neg]

/-- Uniform bound on the cosine transform: `‖cosineTransform μ f χ‖ ≤ ‖f‖`. -/
theorem norm_cosineTransform_le (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    ‖cosineTransform μ f χ‖ ≤ ‖f‖ := by
  rw [cosineTransform_def]
  calc
    ‖∫ x : G, f x * χ x ∂μ‖ ≤ ∫ x : G, ‖f x * χ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : G, ‖f x‖ ∂μ := by
          refine integral_mono (integrable_mul_cosineClass μ f χ).norm
            (L1.integrable_coeFn f).norm fun x => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_apply_le_one x)
    _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm

/-- For fixed `χ : CosineClass G`, the cosine transform as a continuous linear functional
`Lp ℂ 1 μ →L[ℂ] ℂ`. -/
def cosineTransformCLM (χ : CosineClass G) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => cosineTransform μ f χ
      map_add' := fun f g => cosineTransform_add μ f g χ
      map_smul' := fun c f => cosineTransform_smul μ c f χ }
    1 fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact norm_cosineTransform_le μ f χ

/-- Definitional evaluation of `cosineTransformCLM`. -/
theorem cosineTransformCLM_def (χ : CosineClass G) (f : Lp ℂ 1 μ) :
    cosineTransformCLM μ χ f = cosineTransform μ f χ :=
  (rfl)

/-- Evaluation of `cosineTransformCLM` agrees with `cosineTransform`. -/
@[simp, grind =]
theorem cosineTransformCLM_apply (χ : CosineClass G) (f : Lp ℂ 1 μ) :
    cosineTransformCLM μ χ f = cosineTransform μ f χ :=
  (rfl)

/-- The cosine transform as a bounded linear operator `Lp ℂ 1 μ →L[ℂ] ℓ^∞(CosineClass G, ℂ)`. -/
def cosineTransformLpTop : Lp ℂ 1 μ →L[ℂ] lp (fun _ : CosineClass G => ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun χ => cosineTransform μ f χ,
          memℓp_infty ⟨‖f‖, by rintro _ ⟨χ, rfl⟩; exact norm_cosineTransform_le μ f χ⟩⟩
      map_add' := fun f g => by ext χ; exact cosineTransform_add μ f g χ
      map_smul' := fun c f => by ext χ; exact cosineTransform_smul μ c f χ }
    1 fun f => by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg f) fun χ => ?_
      exact norm_cosineTransform_le μ f χ

/-- Definitional evaluation of `cosineTransformLpTop`. -/
theorem cosineTransformLpTop_def (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransformLpTop μ f χ = cosineTransform μ f χ :=
  (rfl)

/-- Evaluation of `cosineTransformLpTop` at `χ : CosineClass G`. -/
@[simp, grind =]
theorem cosineTransformLpTop_apply (f : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransformLpTop μ f χ = cosineTransform μ f χ :=
  (rfl)

/-- Norm bound `‖cosineTransformLpTop μ f‖ ≤ ‖f‖`. -/
theorem norm_cosineTransformLpTop_le (f : Lp ℂ 1 μ) :
    ‖cosineTransformLpTop μ f‖ ≤ ‖f‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg f) fun χ => ?_
  exact norm_cosineTransform_le μ f χ

end Linear

end Basic

section ShiftTransformHelper

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddRightInvariant]

private lemma cosineTransform_lcaShift (g : Lp ℂ 1 μ) (χ : CosineClass G) (z : G) :
    cosineTransform μ (lcaShift μ z g) χ = ∫ y : G, g y * χ (y + z) ∂μ := by
  rw [cosineTransform_def]
  have h1 : (fun x : G => (lcaShift μ z g) x * χ x) =ᵐ[μ] fun x : G => g (x - z) * χ x := by
    filter_upwards [coeFn_lcaShift μ z g] with x hx
    rw [hx]
  rw [integral_congr_ae h1, ← integral_add_right_eq_self (fun x : G => g (x - z) * χ x) z]
  simp only [add_sub_cancel_right]

end ShiftTransformHelper

section Multiplicative

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]

/-- The cosine transform converts cosine convolution into pointwise multiplication:
`𝒞(f ⋆_𝒞 g)(χ) = 𝒞(f)(χ) * 𝒞(g)(χ)`. -/
theorem cosineTransform_cosineConv (f g : Lp ℂ 1 μ) (χ : CosineClass G) :
    cosineTransform μ (cosineConv μ f g) χ =
      cosineTransform μ f χ * cosineTransform μ g χ := by
  have hcomm := (cosineTransformCLM μ χ).integral_comp_comm
    (integrable_cosineConv_integrand μ f g)
  change cosineTransformCLM μ χ (cosineConv μ f g) = _
  rw [cosineConv_eq_integral_avg, ← hcomm]
  have heval : ∀ u : G,
      cosineTransformCLM μ χ (f u • cosineAvgShift μ g u) =
        (f u * χ u) * cosineTransform μ g χ := by
    intro u
    rw [map_smul, cosineTransformCLM_apply]
    dsimp only [cosineAvgShift]
    rw [cosineTransform_smul, cosineTransform_add,
      cosineTransform_lcaShift μ g χ (-u), cosineTransform_lcaShift μ g χ u]
    have hgχ : Integrable (fun y : G => g y * χ (y + u)) μ := by
      refine ((L1.integrable_coeFn g).norm.mul_const 1).mono'
        ((Lp.aestronglyMeasurable g).mul
          ((χ.continuous.comp (continuous_add_const u)).aestronglyMeasurable))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (χ.norm_apply_le_one _) (norm_nonneg _)
    have hgχ' : Integrable (fun y : G => g y * χ (y - u)) μ := by
      refine ((L1.integrable_coeFn g).norm.mul_const 1).mono'
        ((Lp.aestronglyMeasurable g).mul
          ((χ.continuous.comp (by fun_prop : Continuous fun y : G => y - u)).aestronglyMeasurable))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (χ.norm_apply_le_one _) (norm_nonneg _)
    have hsum :
        (2 : ℂ)⁻¹ * (∫ y : G, g y * χ (y + -u) ∂μ + ∫ y : G, g y * χ (y + u) ∂μ) =
          cosineTransform μ g χ * χ u := by
      simp_rw [← sub_eq_add_neg]
      rw [add_comm (∫ y : G, g y * χ (y - u) ∂μ), ← integral_add hgχ hgχ', ← integral_const_mul]
      have hint : (fun y : G => (2 : ℂ)⁻¹ * (g y * χ (y + u) + g y * χ (y - u))) =
          fun y : G => (g y * χ y) * χ u := by
        ext y
        have hd := χ.dAlembert y u
        calc
          (2 : ℂ)⁻¹ * (g y * χ (y + u) + g y * χ (y - u))
              = g y * ((χ (y + u) + χ (y - u)) / 2) := by ring
          _ = g y * (χ y * χ u) := by rw [← hd]
          _ = (g y * χ y) * χ u := by ring
      rw [hint, integral_mul_const]
      rfl
    rw [hsum, smul_eq_mul]
    ring
  simp_rw [heval, integral_mul_const]
  rfl

/-- The bounded operator `cosineTransformLpTop μ` is multiplicative with respect to
`cosineConv μ`. -/
theorem cosineTransformLpTop_cosineConv (f g : Lp ℂ 1 μ) :
    cosineTransformLpTop μ (cosineConv μ f g) =
      cosineTransformLpTop μ f * cosineTransformLpTop μ g := by
  ext χ
  exact cosineTransform_cosineConv μ f g χ

end Multiplicative

end CosineTransform

section Characterization

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]

/-- Cosine convolution is invariant under replacing the left factor by its reflection
`lcaInv μ f`. -/
theorem cosineConv_lcaInv_left (f g : Lp ℂ 1 μ) :
    cosineConv μ (lcaInv μ f) g = cosineConv μ f g := by
  rw [cosineConv_eq_integral_avg, cosineConv_eq_integral_avg]
  have havg : ∀ u : G, cosineAvgShift μ g (-u) = cosineAvgShift μ g u := fun u => by
    dsimp only [cosineAvgShift]
    rw [neg_neg, add_comm]
  have h1 : (fun u : G => (lcaInv μ f) u • cosineAvgShift μ g u) =ᵐ[μ]
      fun u : G => f (-u) • cosineAvgShift μ g (-u) := by
    filter_upwards [coeFn_lcaInv μ f] with u hu
    rw [hu, havg]
  rw [integral_congr_ae h1, integral_neg_eq_self (fun u : G => f u • cosineAvgShift μ g u) μ]

/-- **D'Alembert property for cosine convolution**: for any even `g : Lp ℂ 1 μ` and `x y : G`,
`cosineConv μ (lcaShift μ y g) (lcaShift μ x g)` equals
`cosineConv μ g ((2 : ℂ)⁻¹ • (lcaShift μ (x + y) g + lcaShift μ (x - y) g))`. -/
theorem cosineConv_lcaShift_of_isEvenL1 {g : Lp ℂ 1 μ} (hg : IsEvenL1 μ g) (x y : G) :
    cosineConv μ (lcaShift μ y g) (lcaShift μ x g) =
      cosineConv μ g ((2 : ℂ)⁻¹ • (lcaShift μ (x + y) g + lcaShift μ (x - y) g)) := by
  let H1 : G → Lp ℂ 1 μ := fun u =>
    g u • ((2 : ℂ)⁻¹ • (lcaShift μ (x - y - u) g + lcaShift μ (x + y + u) g))
  let H2 : G → Lp ℂ 1 μ := fun u =>
    g u • ((2 : ℂ)⁻¹ • (lcaShift μ (x - y + u) g + lcaShift μ (x + y - u) g))
  have hH1_cont : Continuous fun u : G =>
      (2 : ℂ)⁻¹ • (lcaShift μ (x - y - u) g + lcaShift μ (x + y + u) g) :=
    (continuous_const (y := (2 : ℂ)⁻¹)).smul
      (((continuous_lcaShift μ g).comp (continuous_const.sub continuous_id)).add
        ((continuous_lcaShift μ g).comp (continuous_const.add continuous_id)))
  have hH2_cont : Continuous fun u : G =>
      (2 : ℂ)⁻¹ • (lcaShift μ (x - y + u) g + lcaShift μ (x + y - u) g) :=
    (continuous_const (y := (2 : ℂ)⁻¹)).smul
      (((continuous_lcaShift μ g).comp (continuous_const.add continuous_id)).add
        ((continuous_lcaShift μ g).comp (continuous_const.sub continuous_id)))
  have hnorm1 : ∀ u : G,
      ‖(2 : ℂ)⁻¹ • (lcaShift μ (x - y - u) g + lcaShift μ (x + y + u) g)‖ ≤ ‖g‖ := by
    intro u
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc
      (2 : ℝ)⁻¹ * ‖lcaShift μ (x - y - u) g + lcaShift μ (x + y + u) g‖
          ≤ (2 : ℝ)⁻¹ * (‖lcaShift μ (x - y - u) g‖ + ‖lcaShift μ (x + y + u) g‖) := by
            gcongr; exact norm_add_le _ _
      _ = (2 : ℝ)⁻¹ * (‖g‖ + ‖g‖) := by simp
      _ = ‖g‖ := by ring
  have hnorm2 : ∀ u : G,
      ‖(2 : ℂ)⁻¹ • (lcaShift μ (x - y + u) g + lcaShift μ (x + y - u) g)‖ ≤ ‖g‖ := by
    intro u
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    calc
      (2 : ℝ)⁻¹ * ‖lcaShift μ (x - y + u) g + lcaShift μ (x + y - u) g‖
          ≤ (2 : ℝ)⁻¹ * (‖lcaShift μ (x - y + u) g‖ + ‖lcaShift μ (x + y - u) g‖) := by
            gcongr; exact norm_add_le _ _
      _ = (2 : ℝ)⁻¹ * (‖g‖ + ‖g‖) := by simp
      _ = ‖g‖ := by ring
  have hH1_int : Integrable H1 μ :=
    integrable_lp_smul_continuous_bounded μ g hH1_cont hnorm1
  have hH2_int : Integrable H2 μ :=
    integrable_lp_smul_continuous_bounded μ g hH2_cont hnorm2
  have hlhs_eq_H1 : cosineConv μ (lcaShift μ y g) (lcaShift μ x g) = ∫ u : G, H1 u ∂μ := by
    rw [cosineConv_eq_integral_avg]
    have hae :
        (fun u : G => (lcaShift μ y g) u • cosineAvgShift μ (lcaShift μ x g) u) =ᵐ[μ]
          fun u : G =>
            g (u - y) • ((2 : ℂ)⁻¹ • (lcaShift μ (x - u) g + lcaShift μ (x + u) g)) := by
      filter_upwards [coeFn_lcaShift μ y g] with u hu
      dsimp only [cosineAvgShift]
      rw [hu, ← lcaShift_add, ← lcaShift_add, neg_add_eq_sub, add_comm u x]
    rw [integral_congr_ae hae,
      ← integral_add_right_eq_self
        (fun u : G => g (u - y) • ((2 : ℂ)⁻¹ • (lcaShift μ (x - u) g + lcaShift μ (x + u) g)))
        y]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hsub : x - (u + y) = x - y - u := by abel
    have hadd : x + (u + y) = x + y + u := by abel
    simp only [H1, add_sub_cancel_right, hsub, hadd]
  have hH1_eq_H2 : ∫ u : G, H1 u ∂μ = ∫ u : G, H2 u ∂μ := by
    rw [← integral_neg_eq_self H1 μ]
    refine integral_congr_ae ?_
    filter_upwards [(isEvenL1_iff_ae μ g).mp hg] with u hu
    have h1 : x - y - (-u) = x - y + u := sub_neg_eq_add _ _
    have h2 : x + y + (-u) = x + y - u := (sub_eq_add_neg _ _).symm
    dsimp only [H1, H2]
    rw [← hu, h1, h2]
  have hlhs_avg :
      cosineConv μ (lcaShift μ y g) (lcaShift μ x g) =
        (2 : ℂ)⁻¹ • (∫ u : G, H1 u ∂μ + ∫ u : G, H2 u ∂μ) := by
    rw [hlhs_eq_H1, ← hH1_eq_H2, ← two_smul ℂ (∫ u : G, H1 u ∂μ), smul_smul]
    norm_num
  have hrhs_avg :
      cosineConv μ g ((2 : ℂ)⁻¹ • (lcaShift μ (x + y) g + lcaShift μ (x - y) g)) =
        (2 : ℂ)⁻¹ • (∫ u : G, H1 u ∂μ + ∫ u : G, H2 u ∂μ) := by
    rw [map_smul, map_add, cosineConv_eq_integral_avg, cosineConv_eq_integral_avg,
      ← integral_add (integrable_cosineConv_integrand μ g (lcaShift μ (x + y) g))
        (integrable_cosineConv_integrand μ g (lcaShift μ (x - y) g)),
      ← integral_add hH1_int hH2_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [cosineAvgShift, H1, H2]
    rw [← lcaShift_add, ← lcaShift_add, ← lcaShift_add, ← lcaShift_add]
    have e1 : -u + (x + y) = x + y - u := by abel
    have e2 : u + (x + y) = x + y + u := by abel
    have e3 : -u + (x - y) = x - y - u := by abel
    have e4 : u + (x - y) = x - y + u := by abel
    rw [e1, e2, e3, e4]
    simp only [smul_add, smul_smul]
    abel
  exact hlhs_avg.trans hrhs_avg.symm

/-- Existence of an even `L¹` function on which a cosine-convolution-multiplicative operator
does not vanish at a given point `φ : CosineClass G`. -/
theorem exists_isEvenL1_apply_ne_zero
    (T : Lp ℂ 1 μ →L[ℂ] lp (fun _ : CosineClass G => ℂ) ⊤)
    (hT : ∀ f g : Lp ℂ 1 μ, T (cosineConv μ f g) = T f * T g)
    {φ : CosineClass G} {f₀ : Lp ℂ 1 μ} (hf₀ : T f₀ φ ≠ 0) :
    ∃ g₀ : Lp ℂ 1 μ, IsEvenL1 μ g₀ ∧ T g₀ φ ≠ 0 := by
  have hmul : T (lcaInv μ f₀) φ * T f₀ φ = T f₀ φ * T f₀ φ := by
    have hconv := congrArg (fun h : lp (fun _ : CosineClass G => ℂ) ⊤ => h φ)
      (congrArg T (cosineConv_lcaInv_left μ f₀ f₀))
    have h1 := congrArg (fun h : lp (fun _ : CosineClass G => ℂ) ⊤ => h φ)
      (hT (lcaInv μ f₀) f₀)
    have h2 := congrArg (fun h : lp (fun _ : CosineClass G => ℂ) ⊤ => h φ)
      (hT f₀ f₀)
    change T (cosineConv μ (lcaInv μ f₀) f₀) φ = T (lcaInv μ f₀) φ * T f₀ φ at h1
    change T (cosineConv μ f₀ f₀) φ = T f₀ φ * T f₀ φ at h2
    exact h1.symm.trans (hconv.trans h2)
  have heq : T (lcaInv μ f₀) φ = T f₀ φ := mul_right_cancel₀ hf₀ hmul
  refine ⟨f₀ + lcaInv μ f₀, isEvenL1_add_lcaInv μ f₀, ?_⟩
  rw [map_add]
  change T f₀ φ + T (lcaInv μ f₀) φ ≠ 0
  rw [heq, ← two_mul]
  exact mul_ne_zero (two_ne_zero' ℂ) hf₀

/-- **Characterization of the cosine transform**: any bounded linear operator
`T : Lp ℂ 1 μ →L[ℂ] ℓ^∞(CosineClass G, ℂ)` turning cosine convolution into pointwise
multiplication factors as `T f = cosineEvalWithZero μ f ∘ θ` for some
`θ : CosineClass G → WithZero (CosineClass G)` such that `θ φ = 0 ↔ ∀ f, T f φ = 0`. -/
theorem characterization_of_cosineTransform
    (T : Lp ℂ 1 μ →L[ℂ] lp (fun _ : CosineClass G => ℂ) ⊤)
    (hT : ∀ f g : Lp ℂ 1 μ, T (cosineConv μ f g) = T f * T g) :
    ∃ θ : CosineClass G → WithZero (CosineClass G),
      (∀ f : Lp ℂ 1 μ, ⇑(T f) = cosineEvalWithZero μ f ∘ θ) ∧
      (∀ φ : CosineClass G, θ φ = 0 ↔ ∀ f : Lp ℂ 1 μ, T f φ = 0) := by
  classical
  have hpoint : ∀ φ : CosineClass G,
      (∀ f : Lp ℂ 1 μ, T f φ = 0) ∨
        ∃ χ : CosineClass G, ∀ f : Lp ℂ 1 μ, T f φ = cosineTransform μ f χ := by
    intro φ
    by_cases hzero : ∀ f : Lp ℂ 1 μ, T f φ = 0
    · exact Or.inl hzero
    · push Not at hzero
      obtain ⟨f₀, hf₀⟩ := hzero
      obtain ⟨g₁, hg₁_even, hg₁_ne⟩ := exists_isEvenL1_apply_ne_zero μ T hT hf₀
      let Tφ : Lp ℂ 1 μ →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : CosineClass G => ℂ) ⊤ φ).comp T
      let g₀ : Lp ℂ 1 μ := (Tφ g₁)⁻¹ • g₁
      have hg₀_even : IsEvenL1 μ g₀ := isEvenL1_smul μ hg₁_even _
      have hg₀_one : Tφ g₀ = 1 := by
        change T ((Tφ g₁)⁻¹ • g₁) φ = 1
        rw [map_smul]
        exact inv_mul_cancel₀ hg₁_ne
      let χ_raw : G → ℂ := fun x => Tφ (lcaShift μ x g₀)
      have hχ_cont : Continuous χ_raw := Tφ.continuous.comp (continuous_lcaShift μ g₀)
      have hχ_bdd : ∀ x : G, ‖χ_raw x‖ ≤ ‖Tφ‖ * ‖g₀‖ := fun x => by
        calc
          ‖χ_raw x‖ ≤ ‖Tφ‖ * ‖lcaShift μ x g₀‖ := Tφ.le_opNorm _
          _ = ‖Tφ‖ * ‖g₀‖ := by rw [norm_lcaShift]
      let χ_bcf : G →ᵇ ℂ :=
        BoundedContinuousFunction.ofNormedAddCommGroup χ_raw hχ_cont (‖Tφ‖ * ‖g₀‖) hχ_bdd
      have hχ_cos : IsCosineFunction χ_bcf := by
        refine ⟨?_, fun x y => ?_⟩
        · intro h
          have h0 : χ_bcf 0 = (0 : G →ᵇ ℂ) 0 := DFunLike.congr_fun h 0
          simp only [χ_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
            FunLike.coe_zero, Pi.zero_apply] at h0
          have hχ0 : χ_raw 0 = 1 := by
            dsimp only [χ_raw]
            rw [lcaShift_zero]
            exact hg₀_one
          rw [hχ0] at h0
          exact one_ne_zero h0
        · simp only [χ_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          dsimp only [χ_raw]
          have hmult : ∀ a b : Lp ℂ 1 μ, Tφ (cosineConv μ a b) = Tφ a * Tφ b := fun a b => by
            have := congrArg (fun h : lp (fun _ : CosineClass G => ℂ) ⊤ => h φ) (hT a b)
            exact this
          calc
            Tφ (lcaShift μ x g₀) * Tφ (lcaShift μ y g₀)
                = Tφ (lcaShift μ y g₀) * Tφ (lcaShift μ x g₀) := mul_comm _ _
            _ = Tφ (cosineConv μ (lcaShift μ y g₀) (lcaShift μ x g₀)) :=
                  (hmult _ _).symm
            _ = Tφ (cosineConv μ g₀
                  ((2 : ℂ)⁻¹ • (lcaShift μ (x + y) g₀ + lcaShift μ (x - y) g₀))) := by
                  rw [cosineConv_lcaShift_of_isEvenL1 μ hg₀_even x y]
            _ = Tφ g₀ * Tφ ((2 : ℂ)⁻¹ • (lcaShift μ (x + y) g₀ + lcaShift μ (x - y) g₀)) :=
                  hmult _ _
            _ = (Tφ (lcaShift μ (x + y) g₀) + Tφ (lcaShift μ (x - y) g₀)) / 2 := by
                  rw [hg₀_one, one_mul, map_smul, map_add, smul_eq_mul]
                  ring
      let χ : CosineClass G := ⟨χ_bcf, hχ_cos⟩
      refine Or.inr ⟨χ, fun f => ?_⟩
      have hcomm := Tφ.integral_comp_comm (integrable_cosineConv_integrand μ f g₀)
      have hmean : ∀ u : G, χ u = (χ u + χ (-u)) / 2 := fun u => χ.apply_eq_mean u
      have hcalc : cosineTransform μ f χ = Tφ (cosineConv μ f g₀) := by
        rw [cosineTransform_def, cosineConv_eq_integral_avg, ← hcomm]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [hmean u]
        have hχ_eval : ∀ z : G, χ z = Tφ (lcaShift μ z g₀) := fun _ => rfl
        have havg : Tφ (cosineAvgShift μ g₀ u) =
            (2 : ℂ)⁻¹ * (Tφ (lcaShift μ (-u) g₀) + Tφ (lcaShift μ u g₀)) := by
          dsimp only [cosineAvgShift]
          rw [Tφ.map_smul, Tφ.map_add, smul_eq_mul]
        rw [Tφ.map_smul, havg, smul_eq_mul, hχ_eval u, hχ_eval (-u)]
        ring
      have hmult : Tφ (cosineConv μ f g₀) = Tφ f * Tφ g₀ := by
        have := congrArg (fun h : lp (fun _ : CosineClass G => ℂ) ⊤ => h φ) (hT f g₀)
        exact this
      rw [hcalc, hmult, hg₀_one, mul_one]
      rfl
  let θ : CosineClass G → WithZero (CosineClass G) := fun φ =>
    if h : ∀ f : Lp ℂ 1 μ, T f φ = 0 then 0
    else ((Classical.choose ((hpoint φ).resolve_left h) : CosineClass G) : WithZero (CosineClass G))
  refine ⟨θ, fun f => ?_, fun φ => ?_⟩
  · ext φ
    dsimp only [Function.comp_apply, θ]
    split_ifs with h
    · simp [h f]
    · rw [cosineEvalWithZero_coe]
      exact (Classical.choose_spec ((hpoint φ).resolve_left h) f)
  · dsimp only [θ]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · refine ⟨fun hc => absurd hc WithZero.coe_ne_zero, fun h0 => absurd h0 h⟩

end Characterization

section Witness

private lemma memLp_realCosineInterval :
    MemLp (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x => (Real.cos x : ℂ)))
      1 (volume : Measure ℝ) := by
  rw [memLp_one_iff_integrable]
  have hint : IntegrableOn (fun x : ℝ => (Real.cos x : ℂ)) (Set.Ioo (0 : ℝ) 1) volume :=
    ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioo_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hint

/-- Concrete `L¹` witness on `ℝ`: the function `x ↦ (cos x : ℂ)` restricted to `(0, 1)`. -/
def realCosineIntervalL1 : Lp ℂ 1 (volume : Measure ℝ) :=
  memLp_realCosineInterval.toLp _

private lemma coeFn_realCosineIntervalL1 :
    ⇑realCosineIntervalL1 =ᵐ[volume]
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x => (Real.cos x : ℂ)) :=
  memLp_realCosineInterval.coeFn_toLp

/-- Nonvanishing of `cosineTransformLpTop volume realCosineIntervalL1` at
`CosineClass.realCosine 1`. -/
theorem cosineTransformLpTop_realCosineIntervalL1_ne_zero :
    cosineTransformLpTop (volume : Measure ℝ) realCosineIntervalL1
      (CosineClass.realCosine 1) ≠ 0 := by
  rw [cosineTransformLpTop_apply, cosineTransform_def]
  have hae : (fun x : ℝ => realCosineIntervalL1 x * CosineClass.realCosine 1 x) =ᵐ[volume]
      fun x : ℝ => Set.indicator (Set.Ioo (0 : ℝ) 1) (fun t : ℝ => (Real.cos t ^ 2 : ℂ)) x := by
    filter_upwards [coeFn_realCosineIntervalL1] with x hx
    change realCosineIntervalL1 x * (Real.cos (1 * x) : ℂ) = _
    rw [hx, one_mul]
    by_cases hmem : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hmem]
      push_cast
      ring
    · simp [hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo]
  have hreal : ∫ x in Set.Ioo (0 : ℝ) 1, (Real.cos x ^ 2 : ℂ) =
      ((∫ x in Set.Ioo (0 : ℝ) 1, Real.cos x ^ 2 : ℝ) : ℂ) := by
    have h := integral_complex_ofReal (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun x : ℝ => Real.cos x ^ 2)
    simpa only [Complex.ofReal_pow] using h
  rw [hreal]
  have h1_lt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos1 : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1_lt⟩
  have hlower : ∫ _ in Set.Ioo (0 : ℝ) 1, Real.cos 1 ^ 2 ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, Real.cos x ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun x hx => ?_
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioo_subset_Icc_self
    · have hx_le : Real.cos 1 ≤ Real.cos x := by
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hx.2.le
        · exact ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_gt_three])⟩
        · exact ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
      exact pow_le_pow_left₀ hcos1.le hx_le 2
  have hconst : ∫ _ in Set.Ioo (0 : ℝ) 1, Real.cos 1 ^ 2 = Real.cos 1 ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
    norm_num
  have hpos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, Real.cos x ^ 2 := by
    have hsq : 0 < Real.cos 1 ^ 2 := sq_pos_of_pos hcos1
    linarith
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Non-vacuity witness instantiating `characterization_of_cosineTransform` on `G = ℝ` with
Lebesgue measure `volume` and `T = cosineTransformLpTop volume`, together with an explicit pair
`(realCosineIntervalL1, CosineClass.realCosine 1)` on which `T` is nonzero. -/
theorem characterization_of_cosineTransform_real_witness :
    ∃ θ : CosineClass ℝ → WithZero (CosineClass ℝ),
      (∀ f : Lp ℂ 1 (volume : Measure ℝ),
        ⇑(cosineTransformLpTop volume f) = cosineEvalWithZero volume f ∘ θ) ∧
      (∀ φ : CosineClass ℝ,
        θ φ = 0 ↔ ∀ f : Lp ℂ 1 (volume : Measure ℝ), cosineTransformLpTop volume f φ = 0) ∧
      cosineTransformLpTop volume realCosineIntervalL1 (CosineClass.realCosine 1) ≠ 0 := by
  obtain ⟨θ, h1, h2⟩ := characterization_of_cosineTransform (volume : Measure ℝ)
    (cosineTransformLpTop volume) (cosineTransformLpTop_cosineConv volume)
  exact ⟨θ, h1, h2, cosineTransformLpTop_realCosineIntervalL1_ne_zero⟩

end Witness

end Papers.arxiv_2208_09654
