module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Shared Definitions for Importance Sampling Weak Derivative (ISWD) Estimators

Core definitions and `@[simp]` evaluation lemmas for Cheng Jie and Michael C. Fu,
*Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v1`).
-/

@[expose] public section

open MeasureTheory Finset

namespace Papers.arxiv_2209_13184

section ImportanceSamplingDefs

variable {α : Type*}

/-- Single-sample importance sampling summand $Y(x) p(x) / q(x)$. -/
noncomputable def isWeight (Y p q : α → ℝ) (x : α) : ℝ :=
  Y x * p x / q x

lemma isWeight_def (Y p q : α → ℝ) :
    isWeight Y p q = fun x ↦ Y x * p x / q x := rfl

@[simp]
lemma isWeight_apply (Y p q : α → ℝ) (x : α) :
    isWeight Y p q x = Y x * p x / q x := rfl

/-- The $n$-sample importance sampling estimator $\hat{\mu}_p(X_1, \dots, X_n)$. -/
noncomputable def isEstimator {n : ℕ} (Y p q : α → ℝ) (X : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, isWeight Y p q (X i)

lemma isEstimator_def {n : ℕ} (Y p q : α → ℝ) :
    isEstimator Y p q = fun X : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, isWeight Y p q (X i) := rfl

@[simp]
lemma isEstimator_apply {n : ℕ} (Y p q : α → ℝ) (X : Fin n → α) :
    isEstimator Y p q X = (n : ℝ)⁻¹ * ∑ i : Fin n, Y (X i) * p (X i) / q (X i) := rfl

/-- The sample variance estimator $\hat{\sigma}_q^2(X_1, \dots, X_n)$. -/
noncomputable def isSampleVariance {n : ℕ} (Y p q : α → ℝ) (X : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (isWeight Y p q (X i) - isEstimator Y p q X) ^ 2

lemma isSampleVariance_def {n : ℕ} (Y p q : α → ℝ) :
    isSampleVariance Y p q = fun X : Fin n → α ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (isWeight Y p q (X i) - isEstimator Y p q X) ^ 2 := rfl

@[simp]
lemma isSampleVariance_apply {n : ℕ} (Y p q : α → ℝ) (X : Fin n → α) :
    isSampleVariance Y p q X =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (isWeight Y p q (X i) - isEstimator Y p q X) ^ 2 := rfl

/-- Single-sample importance sampling variance $\sigma_q^2$. -/
noncomputable def isAsymptoticVariance [MeasurableSpace α] (ν : Measure α)
    (Y p q : α → ℝ) (μ : ℝ) : ℝ :=
  (∫ x, (Y x * p x) ^ 2 / q x ∂ν) - μ ^ 2

lemma isAsymptoticVariance_def [MeasurableSpace α] (ν : Measure α) (Y p q : α → ℝ) (μ : ℝ) :
    isAsymptoticVariance ν Y p q μ = (∫ x, (Y x * p x) ^ 2 / q x ∂ν) - μ ^ 2 := rfl

@[simp]
lemma isAsymptoticVariance_apply [MeasurableSpace α] (ν : Measure α) (Y p q : α → ℝ) (μ : ℝ) :
    isAsymptoticVariance ν Y p q μ = (∫ x, (Y x * p x) ^ 2 / q x ∂ν) - μ ^ 2 := rfl

end ImportanceSamplingDefs

section WeakDerivativeDefs

/-- Weak derivative decomposition of a one-parameter family of probability densities
$f(\cdot, \theta)$ on `ℝ` at $\theta$ outside a Lebesgue-null set $S$. -/
structure HasWeakDensityDeriv (f fPos fNeg : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (S : Set ℝ) (θ : ℝ) : Prop where
  null_except : volume S = 0
  pos_nonneg : ∀ x, 0 ≤ fPos x θ
  neg_nonneg : ∀ x, 0 ≤ fNeg x θ
  pos_measurable : Measurable (fun x ↦ fPos x θ)
  neg_measurable : Measurable (fun x ↦ fNeg x θ)
  pos_integral_one : ∫ x, fPos x θ = 1
  neg_integral_one : ∫ x, fNeg x θ = 1
  hasDerivAt_density : ∀ x, x ∉ S →
    HasDerivAt (fun t ↦ f x t) (c θ * (fPos x θ - fNeg x θ)) θ

lemma hasWeakDensityDeriv_iff (f fPos fNeg : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (S : Set ℝ) (θ : ℝ) :
    HasWeakDensityDeriv f fPos fNeg c S θ ↔
      volume S = 0 ∧ (∀ x, 0 ≤ fPos x θ) ∧ (∀ x, 0 ≤ fNeg x θ) ∧
      Measurable (fun x ↦ fPos x θ) ∧ Measurable (fun x ↦ fNeg x θ) ∧
      (∫ x, fPos x θ = 1) ∧ (∫ x, fNeg x θ = 1) ∧
      (∀ x, x ∉ S → HasDerivAt (fun t ↦ f x t) (c θ * (fPos x θ - fNeg x θ)) θ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2⟩⟩

/-- Cumulative distribution integral $F(x; \theta) = \int_{-\infty}^x f(t; \theta)\,dt$. -/
noncomputable def cdfOfDensity (f : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, f t θ

lemma cdfOfDensity_def (f : ℝ → ℝ → ℝ) :
    cdfOfDensity f = fun θ x ↦ ∫ t in Set.Iic x, f t θ := rfl

@[simp]
lemma cdfOfDensity_apply (f : ℝ → ℝ → ℝ) (θ x : ℝ) :
    cdfOfDensity f θ x = ∫ t in Set.Iic x, f t θ := rfl

/-- Joint product density $f(x_1, \dots, x_N) = \prod_{i=1}^N f_i(x_i)$. -/
noncomputable def prodDensity {N : ℕ} (f : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, f i (x i)

lemma prodDensity_def {N : ℕ} (f : Fin N → ℝ → ℝ) :
    prodDensity f = fun x ↦ ∏ i : Fin N, f i (x i) := rfl

@[simp]
lemma prodDensity_apply {N : ℕ} (f : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    prodDensity f x = ∏ i : Fin N, f i (x i) := rfl

/-- Leave-one-out product density $f_{-i}(x) = \prod_{j \ne i} f_j(x_j)$. -/
noncomputable def prodDensityExcept {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∏ j ∈ univ.erase i, f j (x j)

lemma prodDensityExcept_def {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) :
    prodDensityExcept f i = fun x ↦ ∏ j ∈ univ.erase i, f j (x j) := rfl

@[simp]
lemma prodDensityExcept_apply {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    prodDensityExcept f i x = ∏ j ∈ univ.erase i, f j (x j) := rfl

/-- Classical single-coordinate weak derivative estimator (Equations (6)–(8)). -/
noncomputable def wdCoordEstimator {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (i : Fin N) (X XPos XNeg : Fin N → ℝ) : ℝ :=
  c i * (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i)))

lemma wdCoordEstimator_def {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N) :
    wdCoordEstimator c Y i = fun X XPos XNeg ↦
      c i * (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i))) := rfl

@[simp]
lemma wdCoordEstimator_apply {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (i : Fin N) (X XPos XNeg : Fin N → ℝ) :
    wdCoordEstimator c Y i X XPos XNeg =
      c i * (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i))) := rfl

/-- Classical multi-parameter summed weak derivative estimator (Equation (8)). -/
noncomputable def wdSumEstimator {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (X XPos XNeg : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, wdCoordEstimator c Y i X XPos XNeg

lemma wdSumEstimator_def {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ) :
    wdSumEstimator c Y = fun X XPos XNeg ↦ ∑ i : Fin N, wdCoordEstimator c Y i X XPos XNeg := rfl

@[simp]
lemma wdSumEstimator_apply {N : ℕ} (c : Fin N → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (X XPos XNeg : Fin N → ℝ) :
    wdSumEstimator c Y X XPos XNeg = ∑ i : Fin N, wdCoordEstimator c Y i X XPos XNeg := rfl

/-- Classical i.i.d. weak derivative estimator (Equation (10)). -/
noncomputable def wdIidEstimator {N : ℕ} (cθ : ℝ) (Y : (Fin N → ℝ) → ℝ)
    (X XPos XNeg : Fin N → ℝ) : ℝ :=
  cθ * ∑ i : Fin N, (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i)))

lemma wdIidEstimator_def {N : ℕ} (cθ : ℝ) (Y : (Fin N → ℝ) → ℝ) :
    wdIidEstimator cθ Y = fun X XPos XNeg ↦
      cθ * ∑ i : Fin N, (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i))) := rfl

@[simp]
lemma wdIidEstimator_apply {N : ℕ} (cθ : ℝ) (Y : (Fin N → ℝ) → ℝ)
    (X XPos XNeg : Fin N → ℝ) :
    wdIidEstimator cθ Y X XPos XNeg =
      cθ * ∑ i : Fin N, (Y (Function.update X i (XPos i)) - Y (Function.update X i (XNeg i))) := rfl

/-- Single-coordinate Importance Sampling Weak Derivative (ISWD) estimator (Section 3.2). -/
noncomputable def iswdCoordEstimator {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (i : Fin N) (X : Fin N → ℝ) : ℝ :=
  c i * Y X * (fPos i (X i) / f i (X i) - fNeg i (X i) / f i (X i))

lemma iswdCoordEstimator_def {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (i : Fin N) :
    iswdCoordEstimator c f fPos fNeg Y i = fun X ↦
      c i * Y X * (fPos i (X i) / f i (X i) - fNeg i (X i) / f i (X i)) := rfl

@[simp]
lemma iswdCoordEstimator_apply {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ)
    (i : Fin N) (X : Fin N → ℝ) :
    iswdCoordEstimator c f fPos fNeg Y i X =
      c i * Y X * (fPos i (X i) / f i (X i) - fNeg i (X i) / f i (X i)) := rfl

/-- Multi-parameter summed ISWD estimator (Equation (14)). -/
noncomputable def iswdSumEstimator {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (X : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, iswdCoordEstimator c f fPos fNeg Y i X

lemma iswdSumEstimator_def {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) :
    iswdSumEstimator c f fPos fNeg Y = fun X ↦
      ∑ i : Fin N, iswdCoordEstimator c f fPos fNeg Y i X := rfl

@[simp]
lemma iswdSumEstimator_apply {N : ℕ} (c : Fin N → ℝ)
    (f fPos fNeg : Fin N → ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) (X : Fin N → ℝ) :
    iswdSumEstimator c f fPos fNeg Y X =
      ∑ i : Fin N, iswdCoordEstimator c f fPos fNeg Y i X := rfl

/-- Single-run i.i.d. ISWD estimator (Equation (15)). -/
noncomputable def iswdIidEstimator {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ)
    (Y : (Fin N → ℝ) → ℝ) (X : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, cθ * Y X * (fPos (X i) / f (X i) - fNeg (X i) / f (X i))

lemma iswdIidEstimator_def {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ) (Y : (Fin N → ℝ) → ℝ) :
    iswdIidEstimator cθ f fPos fNeg Y = fun X ↦
      ∑ i : Fin N, cθ * Y X * (fPos (X i) / f (X i) - fNeg (X i) / f (X i)) := rfl

@[simp]
lemma iswdIidEstimator_apply {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ)
    (Y : (Fin N → ℝ) → ℝ) (X : Fin N → ℝ) :
    iswdIidEstimator cθ f fPos fNeg Y X =
      ∑ i : Fin N, cθ * Y X * (fPos (X i) / f (X i) - fNeg (X i) / f (X i)) := rfl

end WeakDerivativeDefs

end Papers.arxiv_2209_13184
