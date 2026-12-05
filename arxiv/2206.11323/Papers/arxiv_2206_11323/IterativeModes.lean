module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.IterativeDefs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Duhamel Modal Functions for Iterative Linearization (`arXiv:2206.11323v2`, Section 4)

This module constructs the scalar Dirichlet Fourier-sine modal iterates `u^{ε, q}_j(x)` and their
first and second `x`-derivatives for the Section 4 iterative linearization scheme via Duhamel's
formula, and establishes their continuity, differentiability, summability, and uniform bounds on
`[0, 1]`.

## Main definitions

* `iterOmega`: square root `ω_j = √μ_j = (j + 1) π` of the `j`-th Dirichlet eigenvalue.
* `iterCoeff0`: `j`-th Dirichlet Fourier-sine coefficient `⟪u₀^ε, φ_j⟫` of the initial datum.
* `iterBetaBound`: uniform mode-independent bound `k² + 2 (log γ)²` on `iterBeta k γ j`.
* `iterModeScale`: recursive geometric growth factor `(1 + iterBetaBound k γ)^q`.
* `iterModeVal`, `iterModeDeriv`, `iterModeSecondDeriv`: recursive scalar modal trajectories
  `u^{ε, q}_j(x)`, `∂_x u^{ε, q}_j(x)`, and `∂_{xx} u^{ε, q+1}_j(x)`.

## Main results

* `hasDerivAt_iterModeVal`, `hasDerivAt_iterModeDeriv`: classical `x`-differentiability of each
  modal iterate and its first derivative, solving the scalar modal ODE
  `u^{ε, q+1}_{j, xx} + μ_j u^{ε, q+1}_j = β_j u^{ε, q}_j`.
* `abs_iterModeVal_le`, `abs_iterModeDeriv_le`, `abs_iterModeVal_succ_sub_cos_le`: uniform bounds
  on `[0, 1]` controlling modal series convergence in `C([0, 1]; H¹₀)`, `C([0, 1]; L²)`, and
  `L²(0, 1; (H¹)')`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-! ### Modal Frequencies, Initial Coefficients, and Growth Constants -/

/-- Square root `ω_j = √μ_j` of the `j`-th 1D Dirichlet Laplacian eigenvalue on `(0, 1)`. -/
def iterOmega (j : ℕ) : ℝ :=
  Real.sqrt (dirichletEigenvalue j)

/-- Closed-form formula `iterOmega j = (j + 1) π`. -/
theorem iterOmega_eq (j : ℕ) : iterOmega j = ((j : ℝ) + 1) * Real.pi := by
  rw [iterOmega, dirichletEigenvalue_def]
  exact Real.sqrt_sq (by positivity)

/-- Strict positivity of `iterOmega j`. -/
theorem iterOmega_pos (j : ℕ) : 0 < iterOmega j :=
  Real.sqrt_pos.mpr (dirichletEigenvalue_pos j)

private lemma one_le_iterOmega (j : ℕ) : 1 ≤ iterOmega j := by
  rw [iterOmega_eq]
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith

/-- Squaring identity `(iterOmega j)^2 = dirichletEigenvalue j`. -/
theorem iterOmega_sq (j : ℕ) : (iterOmega j) ^ 2 = dirichletEigenvalue j :=
  Real.sq_sqrt (dirichletEigenvalue_pos j).le

/-- The `j`-th Dirichlet Fourier-sine coefficient `⟪u₀^ε, φ_j⟫` of the initial datum `u0ε`. -/
def iterCoeff0 (u0ε : H01Unit) (j : ℕ) : ℝ :=
  ⟪h01ValL u0ε, dirichletSineL2 j⟫

/-- Inner-product characterization of `iterCoeff0`. -/
theorem iterCoeff0_eq (u0ε : H01Unit) (j : ℕ) :
    iterCoeff0 u0ε j = ⟪h01ValL u0ε, dirichletSineL2 j⟫ := by rfl

/-- Square-summability of the initial Dirichlet Fourier-sine coefficients. -/
theorem summable_iterCoeff0_sq (u0ε : H01Unit) :
    Summable fun j : ℕ ↦ (iterCoeff0 u0ε j) ^ 2 := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner (h01ValL u0ε) (h01ValL u0ε)
  refine (h.congr_fun fun j ↦ ?_).summable
  rw [dirichletSineBasis_apply, iterCoeff0, sq]
  exact congrArg (⟪h01ValL u0ε, dirichletSineL2 j⟫ * ·) (real_inner_comm _ _)

/-- Weighted `H¹₀`-summability `∑_j μ_j c_j^2 < ∞` for `u0ε : H01Unit`. -/
theorem summable_eigenvalue_mul_iterCoeff0_sq (u0ε : H01Unit) :
    Summable fun j : ℕ ↦ dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2 :=
  summable_eigenvalue_mul_sq_of_h01 u0ε

/-- Absolute summability `∑_j |c_j| < ∞` of the initial Dirichlet Fourier-sine coefficients
for `u0ε : H01Unit`. -/
theorem summable_abs_iterCoeff0 (u0ε : H01Unit) :
    Summable fun j : ℕ ↦ |iterCoeff0 u0ε j| := by
  have hsum_inv2 : Summable fun j : ℕ ↦ (dirichletEigenvalue j)⁻¹ := by
    have hs := Real.summable_nat_rpow_inv.mpr one_lt_two
    rw [← summable_nat_add_iff 1] at hs
    have hs' := hs.mul_left ((Real.pi ^ 2)⁻¹)
    refine hs'.congr fun j ↦ ?_
    rw [dirichletEigenvalue_def]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, mul_pow, mul_inv, mul_comm]
    simp
  have hdom : Summable fun j : ℕ ↦
      dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2 + (dirichletEigenvalue j)⁻¹ :=
    (summable_eigenvalue_mul_iterCoeff0_sq u0ε).add hsum_inv2
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hdom
  have h2 := two_mul_le_add_sq (iterOmega j * |iterCoeff0 u0ε j|) ((iterOmega j)⁻¹)
  have hmul : iterOmega j * |iterCoeff0 u0ε j| * (iterOmega j)⁻¹ = |iterCoeff0 u0ε j| := by
    field_simp [(iterOmega_pos j).ne']
  rw [mul_assoc, hmul, mul_pow, sq_abs, inv_pow, iterOmega_sq] at h2
  linarith [abs_nonneg (iterCoeff0 u0ε j)]

/-- Uniform mode-independent upper bound `k² + 2 (log γ)²` on the modal coupling coefficients
`iterBeta k γ j`. -/
def iterBetaBound (k γ : ℝ) : ℝ :=
  k ^ 2 + 2 * (Real.log γ) ^ 2

/-- Non-negativity of `iterBetaBound k γ`. -/
theorem iterBetaBound_nonneg (k γ : ℝ) : 0 ≤ iterBetaBound k γ := by
  unfold iterBetaBound; positivity

/-- Mode-independent bound `iterBeta k γ j ≤ iterBetaBound k γ`. -/
theorem iterBeta_le_iterBetaBound (k γ : ℝ) (j : ℕ) :
    iterBeta k γ j ≤ iterBetaBound k γ :=
  iterBeta_le k γ j

/-- Geometric modal amplification factor `(1 + iterBetaBound k γ)^q` at iteration `q`. -/
def iterModeScale (k γ : ℝ) (q : ℕ) : ℝ :=
  (1 + iterBetaBound k γ) ^ q

/-- Lower bound `1 ≤ iterModeScale k γ q`. -/
theorem one_le_iterModeScale (k γ : ℝ) (q : ℕ) : 1 ≤ iterModeScale k γ q :=
  one_le_pow₀ (by linarith [iterBetaBound_nonneg k γ])

private lemma iterModeScale_step (k γ : ℝ) (q : ℕ) :
    1 + iterBetaBound k γ * iterModeScale k γ q ≤ iterModeScale k γ (q + 1) := by
  have h1 := one_le_iterModeScale k γ q
  dsimp only [iterModeScale] at h1 ⊢
  rw [pow_succ']
  linarith

/-! ### Duhamel Trigonometric Convolution Integrals -/

private def iterSinInt (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sin (ω * x) * (∫ s in (0 : ℝ)..x, Real.cos (ω * s) * f s) -
    Real.cos (ω * x) * (∫ s in (0 : ℝ)..x, Real.sin (ω * s) * f s)

private def iterCosInt (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.cos (ω * x) * (∫ s in (0 : ℝ)..x, Real.cos (ω * s) * f s) +
    Real.sin (ω * x) * (∫ s in (0 : ℝ)..x, Real.sin (ω * s) * f s)

private lemma iterSinInt_zero (ω : ℝ) (f : ℝ → ℝ) : iterSinInt ω f 0 = 0 := by
  simp [iterSinInt]

private lemma iterCosInt_zero (ω : ℝ) (f : ℝ → ℝ) : iterCosInt ω f 0 = 0 := by
  simp [iterCosInt]

private lemma continuous_iterSinInt (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (iterSinInt ω f) := by
  have hc : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.cos (ω * s) * f s :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun s ↦ Real.cos (ω * s) * f s).intervalIntegrable a b)
      0
  have hs : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.sin (ω * s) * f s :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun s ↦ Real.sin (ω * s) * f s).intervalIntegrable a b)
      0
  unfold iterSinInt; fun_prop

private lemma continuous_iterCosInt (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (iterCosInt ω f) := by
  have hc : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.cos (ω * s) * f s :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun s ↦ Real.cos (ω * s) * f s).intervalIntegrable a b)
      0
  have hs : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.sin (ω * s) * f s :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (by fun_prop : Continuous fun s ↦ Real.sin (ω * s) * f s).intervalIntegrable a b)
      0
  unfold iterCosInt; fun_prop

private lemma hasDerivAt_iterSinInt (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (iterSinInt ω f) (ω * iterCosInt ω f x) x := by
  have hfc : Continuous fun s : ℝ ↦ Real.cos (ω * s) * f s := by fun_prop
  have hfs : Continuous fun s : ℝ ↦ Real.sin (ω * s) * f s := by fun_prop
  have hIc : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.cos (ω * s) * f s)
      (Real.cos (ω * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hIs : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * f s)
      (Real.sin (ω * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfs.intervalIntegrable 0 x)
      hfs.aestronglyMeasurable.stronglyMeasurableAtFilter hfs.continuousAt
  have h1 := ((hasDerivAt_mul_const ω x).sin).fun_mul hIc
  have h2 := ((hasDerivAt_mul_const ω x).cos).fun_mul hIs
  refine (h1.fun_sub h2).congr_deriv ?_
  unfold iterCosInt; ring

private lemma hasDerivAt_iterCosInt (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (iterCosInt ω f) (f x - ω * iterSinInt ω f x) x := by
  have hfc : Continuous fun s : ℝ ↦ Real.cos (ω * s) * f s := by fun_prop
  have hfs : Continuous fun s : ℝ ↦ Real.sin (ω * s) * f s := by fun_prop
  have hIc : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.cos (ω * s) * f s)
      (Real.cos (ω * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hIs : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * f s)
      (Real.sin (ω * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfs.intervalIntegrable 0 x)
      hfs.aestronglyMeasurable.stronglyMeasurableAtFilter hfs.continuousAt
  have h1 := ((hasDerivAt_mul_const ω x).cos).fun_mul hIc
  have h2 := ((hasDerivAt_mul_const ω x).sin).fun_mul hIs
  refine (h1.fun_add h2).congr_deriv ?_
  unfold iterSinInt
  linear_combination f x * Real.cos_sq_add_sin_sq (ω * x)

private lemma iterSinInt_eq_integral (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    iterSinInt ω f x = ∫ s in (0 : ℝ)..x, Real.sin (ω * (x - s)) * f s := by
  have hc : IntervalIntegrable (fun s ↦ Real.sin (ω * x) * (Real.cos (ω * s) * f s))
      MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
  have hs : IntervalIntegrable (fun s ↦ Real.cos (ω * x) * (Real.sin (ω * s) * f s))
      MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
  rw [iterSinInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hc hs]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mul_sub, Real.sin_sub]
  ring

private lemma iterCosInt_eq_integral (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    iterCosInt ω f x = ∫ s in (0 : ℝ)..x, Real.cos (ω * (x - s)) * f s := by
  have hc : IntervalIntegrable (fun s ↦ Real.cos (ω * x) * (Real.cos (ω * s) * f s))
      MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
  have hs : IntervalIntegrable (fun s ↦ Real.sin (ω * x) * (Real.sin (ω * s) * f s))
      MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
  rw [iterCosInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hc hs]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mul_sub, Real.cos_sub]
  ring

private lemma abs_iterSinInt_le (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterSinInt ω f x| ≤ M := by
  rw [iterSinInt_eq_integral ω hf x, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) x, ‖Real.sin (ω * (x - s)) * f s‖ ≤ M := by
    intro s hs
    rw [Set.uIoc_of_le hx.1] at hs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.sin (ω * (x - s))| * |f s| ≤ 1 * M :=
        mul_le_mul (Real.abs_sin_le_one _) (hM s ⟨hs.1.le, hs.2.trans hx.2⟩)
          (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hlen : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_of_le_one_right hM_nn hlen)

private lemma abs_iterCosInt_le (ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterCosInt ω f x| ≤ M := by
  rw [iterCosInt_eq_integral ω hf x, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) x, ‖Real.cos (ω * (x - s)) * f s‖ ≤ M := by
    intro s hs
    rw [Set.uIoc_of_le hx.1] at hs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.cos (ω * (x - s))| * |f s| ≤ 1 * M :=
        mul_le_mul (Real.abs_cos_le_one _) (hM s ⟨hs.1.le, hs.2.trans hx.2⟩)
          (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hlen : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_of_le_one_right hM_nn hlen)

/-! ### Recursive Modal Functions and Bounds -/

/-- Recursive scalar `j`-th Fourier-sine mode `u^{ε, q}_j(x)` of the `q`-th iterate. -/
def iterModeVal (k γ : ℝ) (u0ε : H01Unit) : ℕ → ℕ → ℝ → ℝ
  | 0, j, _ => iterCoeff0 u0ε j
  | q + 1, j, x =>
      iterCoeff0 u0ε j * Real.cos (iterOmega j * x) +
        (iterBeta k γ j / iterOmega j) *
          iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x

/-- First `x`-derivative `∂_x u^{ε, q}_j(x)` of the `q`-th scalar modal iterate. -/
def iterModeDeriv (k γ : ℝ) (u0ε : H01Unit) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | q + 1, j, x =>
      -(iterOmega j * iterCoeff0 u0ε j * Real.sin (iterOmega j * x)) +
        iterBeta k γ j * iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x

/-- Second `x`-derivative `∂_{xx} u^{ε, q+1}_j(x) = β_j u^{ε, q}_j(x) - μ_j u^{ε, q+1}_j(x)`. -/
def iterModeSecondDeriv (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) (x : ℝ) : ℝ :=
  iterBeta k γ j * iterModeVal k γ u0ε q j x -
    dirichletEigenvalue j * iterModeVal k γ u0ε (q + 1) j x

/-- Constant-in-`x` initial iterate `u^{ε, 0}_j(x) = c_j`. -/
theorem iterModeVal_zero_step (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) :
    iterModeVal k γ u0ε 0 j x = iterCoeff0 u0ε j := by rfl

/-- Zero `x`-derivative of the constant-in-`x` initial iterate `u^{ε, 0}_j`. -/
theorem iterModeDeriv_zero_step (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) :
    iterModeDeriv k γ u0ε 0 j x = 0 := by rfl

/-- Modal ODE identity `u^{ε, q+1}_{j, xx}(x) = β_j u^{ε, q}_j(x) - μ_j u^{ε, q+1}_j(x)`. -/
theorem iterModeSecondDeriv_eq (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) (x : ℝ) :
    iterModeSecondDeriv k γ u0ε q j x =
      iterBeta k γ j * iterModeVal k γ u0ε q j x -
        dirichletEigenvalue j * iterModeVal k γ u0ε (q + 1) j x := by rfl

/-- Continuity of `x ↦ iterModeVal k γ u0ε q j x`. -/
theorem continuous_iterModeVal (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) :
    Continuous (iterModeVal k γ u0ε q j) := by
  induction q with
  | zero => exact continuous_const
  | succ q ih =>
    have hsin := continuous_iterSinInt (iterOmega j) ih
    change Continuous fun x ↦ iterCoeff0 u0ε j * Real.cos (iterOmega j * x) +
      (iterBeta k γ j / iterOmega j) * iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x
    fun_prop

/-- Continuity of `x ↦ iterModeDeriv k γ u0ε q j x`. -/
theorem continuous_iterModeDeriv (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) :
    Continuous (iterModeDeriv k γ u0ε q j) := by
  cases q with
  | zero => exact continuous_const
  | succ q =>
    have hcos := continuous_iterCosInt (iterOmega j) (continuous_iterModeVal k γ u0ε q j)
    change Continuous fun x ↦ -(iterOmega j * iterCoeff0 u0ε j * Real.sin (iterOmega j * x)) +
      iterBeta k γ j * iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x
    fun_prop

/-- Continuity of `x ↦ iterModeSecondDeriv k γ u0ε q j x`. -/
theorem continuous_iterModeSecondDeriv (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) :
    Continuous (iterModeSecondDeriv k γ u0ε q j) := by
  have h1 := continuous_iterModeVal k γ u0ε q j
  have h2 := continuous_iterModeVal k γ u0ε (q + 1) j
  unfold iterModeSecondDeriv; fun_prop

/-- Initial value `u^{ε, q}_j(0) = c_j` at `x = 0` for every iterate `q`. -/
theorem iterModeVal_zero (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) :
    iterModeVal k γ u0ε q j 0 = iterCoeff0 u0ε j := by
  cases q with
  | zero => rfl
  | succ q => simp [iterModeVal, iterSinInt_zero]

/-- Initial derivative `∂_x u^{ε, q}_j(0) = 0` at `x = 0` for every iterate `q`. -/
theorem iterModeDeriv_zero (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) :
    iterModeDeriv k γ u0ε q j 0 = 0 := by
  cases q with
  | zero => rfl
  | succ q => simp [iterModeDeriv, iterCosInt_zero]

/-- Classical `x`-derivative of `iterModeVal k γ u0ε (q + 1) j`. -/
theorem hasDerivAt_iterModeVal (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) (x : ℝ) :
    HasDerivAt (iterModeVal k γ u0ε (q + 1) j) (iterModeDeriv k γ u0ε (q + 1) j x) x := by
  have h1 := ((hasDerivAt_mul_const (iterOmega j) x).cos).const_mul (iterCoeff0 u0ε j)
  have h2 := (hasDerivAt_iterSinInt (iterOmega j) (continuous_iterModeVal k γ u0ε q j) x).const_mul
    (iterBeta k γ j / iterOmega j)
  refine (h1.fun_add h2).congr_deriv ?_
  have hne : iterOmega j ≠ 0 := (iterOmega_pos j).ne'
  simp only [iterModeDeriv]
  field_simp [hne]

/-- Classical `x`-derivative of `iterModeDeriv k γ u0ε (q + 1) j`. -/
theorem hasDerivAt_iterModeDeriv (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ) (x : ℝ) :
    HasDerivAt (iterModeDeriv k γ u0ε (q + 1) j) (iterModeSecondDeriv k γ u0ε q j x) x := by
  have h1 := (((hasDerivAt_mul_const (iterOmega j) x).sin).const_mul
    (iterOmega j * iterCoeff0 u0ε j)).fun_neg
  have h2 := (hasDerivAt_iterCosInt (iterOmega j) (continuous_iterModeVal k γ u0ε q j) x).const_mul
    (iterBeta k γ j)
  refine (h1.fun_add h2).congr_deriv ?_
  have hne : iterOmega j ≠ 0 := (iterOmega_pos j).ne'
  have hsq : dirichletEigenvalue j = (iterOmega j) ^ 2 := (iterOmega_sq j).symm
  simp only [iterModeSecondDeriv, iterModeVal, hsq]
  field_simp [hne]
  ring

/-- Uniform amplitude bound `|u^{ε, q}_j(x)| ≤ (1 + B)^q |c_j|` on `x ∈ [0, 1]`. -/
theorem abs_iterModeVal_le (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterModeVal k γ u0ε q j x| ≤ iterModeScale k γ q * |iterCoeff0 u0ε j| := by
  induction q generalizing x with
  | zero =>
    simp [iterModeVal, iterModeScale]
  | succ q ih =>
    have hS : |iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x| ≤
        iterModeScale k γ q * |iterCoeff0 u0ε j| :=
      abs_iterSinInt_le (iterOmega j) (continuous_iterModeVal k γ u0ε q j)
        (mul_nonneg (zero_le_one.trans (one_le_iterModeScale k γ q)) (abs_nonneg _))
        (fun s hs ↦ ih hs) hx
    have hβ_nn : 0 ≤ iterBeta k γ j := iterBeta_nonneg k γ j
    have hβ_le : iterBeta k γ j ≤ iterBetaBound k γ := iterBeta_le_iterBetaBound k γ j
    have hdiv_le : iterBeta k γ j / iterOmega j ≤ iterBetaBound k γ :=
      (div_le_self hβ_nn (one_le_iterOmega j)).trans hβ_le
    have h1 : |iterCoeff0 u0ε j * Real.cos (iterOmega j * x)| ≤ |iterCoeff0 u0ε j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |(iterBeta k γ j / iterOmega j) *
        iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x| ≤
        iterBetaBound k γ * (iterModeScale k γ q * |iterCoeff0 u0ε j|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hβ_nn (iterOmega_pos j).le)]
      exact mul_le_mul hdiv_le hS (abs_nonneg _) (iterBetaBound_nonneg k γ)
    calc
      |iterModeVal k γ u0ε (q + 1) j x|
          ≤ |iterCoeff0 u0ε j * Real.cos (iterOmega j * x)| +
            |(iterBeta k γ j / iterOmega j) *
              iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x| := abs_add_le _ _
      _ ≤ |iterCoeff0 u0ε j| +
            iterBetaBound k γ * (iterModeScale k γ q * |iterCoeff0 u0ε j|) := add_le_add h1 h2
      _ = (1 + iterBetaBound k γ * iterModeScale k γ q) * |iterCoeff0 u0ε j| := by ring
      _ ≤ iterModeScale k γ (q + 1) * |iterCoeff0 u0ε j| :=
            mul_le_mul_of_nonneg_right (iterModeScale_step k γ q) (abs_nonneg _)

/-- Uniform first-derivative bound `|∂_x u^{ε, q+1}_j(x)| ≤ (1 + B)^{q+1} ω_j |c_j|` on
`x ∈ [0, 1]`. -/
theorem abs_iterModeDeriv_le (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterModeDeriv k γ u0ε (q + 1) j x| ≤
      iterModeScale k γ (q + 1) * iterOmega j * |iterCoeff0 u0ε j| := by
  have hC : |iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x| ≤
      iterModeScale k γ q * |iterCoeff0 u0ε j| :=
    abs_iterCosInt_le (iterOmega j) (continuous_iterModeVal k γ u0ε q j)
      (mul_nonneg (zero_le_one.trans (one_le_iterModeScale k γ q)) (abs_nonneg _))
      (fun s hs ↦ abs_iterModeVal_le k γ u0ε q j hs) hx
  have hβ_nn : 0 ≤ iterBeta k γ j := iterBeta_nonneg k γ j
  have hβ_le : iterBeta k γ j ≤ iterBetaBound k γ := iterBeta_le_iterBetaBound k γ j
  have hω_pos : 0 < iterOmega j := iterOmega_pos j
  have h1 : |-(iterOmega j * iterCoeff0 u0ε j * Real.sin (iterOmega j * x))| ≤
      iterOmega j * |iterCoeff0 u0ε j| := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hω_pos]
    exact mul_le_of_le_one_right (mul_nonneg hω_pos.le (abs_nonneg _)) (Real.abs_sin_le_one _)
  have h2 : |iterBeta k γ j * iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x| ≤
      iterBetaBound k γ * iterModeScale k γ q * iterOmega j * |iterCoeff0 u0ε j| := by
    rw [abs_mul, abs_of_nonneg hβ_nn]
    have hmul : iterBeta k γ j * |iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x| ≤
        iterBetaBound k γ * (iterModeScale k γ q * |iterCoeff0 u0ε j|) :=
      mul_le_mul hβ_le hC (abs_nonneg _) (iterBetaBound_nonneg k γ)
    have hle1 : iterBetaBound k γ * (iterModeScale k γ q * |iterCoeff0 u0ε j|) ≤
        iterBetaBound k γ * (iterModeScale k γ q * |iterCoeff0 u0ε j|) * iterOmega j :=
      le_mul_of_one_le_right
        (mul_nonneg (iterBetaBound_nonneg k γ)
          (mul_nonneg (zero_le_one.trans (one_le_iterModeScale k γ q)) (abs_nonneg _)))
        (one_le_iterOmega j)
    linarith
  calc
    |iterModeDeriv k γ u0ε (q + 1) j x|
        ≤ |-(iterOmega j * iterCoeff0 u0ε j * Real.sin (iterOmega j * x))| +
          |iterBeta k γ j * iterCosInt (iterOmega j) (iterModeVal k γ u0ε q j) x| :=
          abs_add_le _ _
    _ ≤ iterOmega j * |iterCoeff0 u0ε j| +
          iterBetaBound k γ * iterModeScale k γ q * iterOmega j * |iterCoeff0 u0ε j| :=
          add_le_add h1 h2
    _ = (1 + iterBetaBound k γ * iterModeScale k γ q) *
          (iterOmega j * |iterCoeff0 u0ε j|) := by ring
    _ ≤ iterModeScale k γ (q + 1) * (iterOmega j * |iterCoeff0 u0ε j|) :=
          mul_le_mul_of_nonneg_right (iterModeScale_step k γ q)
            (mul_nonneg hω_pos.le (abs_nonneg _))
    _ = iterModeScale k γ (q + 1) * iterOmega j * |iterCoeff0 u0ε j| := by ring

/-- Uniform bound on the Duhamel remainder `ω_j u^{ε, q+1}_j(x) - ω_j c_j cos(ω_j x)` on
`x ∈ [0, 1]`. -/
theorem abs_iterModeVal_succ_sub_cos_le (k γ : ℝ) (u0ε : H01Unit) (q j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterOmega j * iterModeVal k γ u0ε (q + 1) j x -
        iterOmega j * iterCoeff0 u0ε j * Real.cos (iterOmega j * x)| ≤
      iterBetaBound k γ * iterModeScale k γ q * |iterCoeff0 u0ε j| := by
  have hne : iterOmega j ≠ 0 := (iterOmega_pos j).ne'
  have hdiff : iterOmega j * iterModeVal k γ u0ε (q + 1) j x -
        iterOmega j * iterCoeff0 u0ε j * Real.cos (iterOmega j * x) =
      iterBeta k γ j * iterSinInt (iterOmega j) (iterModeVal k γ u0ε q j) x := by
    simp only [iterModeVal]
    field_simp [hne]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (iterBeta_nonneg k γ j), mul_assoc]
  exact mul_le_mul (iterBeta_le_iterBetaBound k γ j)
    (abs_iterSinInt_le (iterOmega j) (continuous_iterModeVal k γ u0ε q j)
      (mul_nonneg (zero_le_one.trans (one_le_iterModeScale k γ q)) (abs_nonneg _))
      (fun s hs ↦ abs_iterModeVal_le k γ u0ε q j hs) hx)
    (abs_nonneg _) (iterBetaBound_nonneg k γ)

end Papers.arxiv_2206_11323
