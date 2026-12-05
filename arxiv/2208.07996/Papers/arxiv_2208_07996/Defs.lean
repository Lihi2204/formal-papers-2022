module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Problem Settings, Bootstrap Expectations, and Debiasing Estimators

This module formalizes the foundational sampling laws, empirical and bootstrap sample averages,
conditional and joint bootstrap expectations, additive shifting debiasing, second-order covariance
debiasing, multiplicative scaling debiasing, and probability-functional debiasing estimators under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.sampleLaw`, `Papers.arxiv_2208_07996.xStar`,
  `Papers.arxiv_2208_07996.sampleAvg`, `Papers.arxiv_2208_07996.bootstrapMean`:
  population sampling product measure, population mean $\mathbf{x}^* = \mathbb{E}_\mu \mathbf{x}$,
  empirical sample mean $\bar{\mathbf{x}}$, and bootstrap resampled mean $\tilde{\mathbf{x}}$.
- `Papers.arxiv_2208_07996.bootstrapSingleExpect`,
  `Papers.arxiv_2208_07996.bootstrapMultiExpect`, `Papers.arxiv_2208_07996.jointExpect`:
  conditional bootstrap expectations over single and $K$-fold resamples and joint expectation over
  population sampling and bootstrap resampling.
- `Papers.arxiv_2208_07996.naiveEstimate`, `Papers.arxiv_2208_07996.jensen_convexity_bias`:
  plug-in estimator $F(\bar{\mathbf{x}})$ and its nonnegative convexity bias
  $F(\mathbf{x}^*) \le \mathbb{E}[F(\bar{\mathbf{x}})]$.
- `Papers.arxiv_2208_07996.populationShiftMSE`, `Papers.arxiv_2208_07996.idealShiftC`,
  `Papers.arxiv_2208_07996.empiricalShiftC`, `Papers.arxiv_2208_07996.shiftDebiasedEstimate`,
  `Papers.arxiv_2208_07996.expectedShiftC`, `Papers.arxiv_2208_07996.shiftDelta`:
  shifting debiasing method, population MSE minimization, and bootstrap shift decomposition
  $\hat{c} = \bar{c} + \delta$.
- `Papers.arxiv_2208_07996.quadForm`, `Papers.arxiv_2208_07996.sampleCovMatrix`,
  `Papers.arxiv_2208_07996.covEstimateShiftC`,
  `Papers.arxiv_2208_07996.covEstimateShiftC_eq_neg_trace`:
  quadratic form $\|\mathbf{v}\|_A^2 = \mathbf{v}^T A \mathbf{v}$, unbiased sample covariance
  matrix, and second-order covariance debiasing estimator.
- `Papers.arxiv_2208_07996.populationScaleMSE`, `Papers.arxiv_2208_07996.idealScaleS`,
  `Papers.arxiv_2208_07996.empiricalScaleS`, `Papers.arxiv_2208_07996.scaleDebiasedEstimate`:
  multiplicative scaling debiasing method and population MSE minimization.
- `Papers.arxiv_2208_07996.functionalEmpiricalShiftC`,
  `Papers.arxiv_2208_07996.functionalEmpiricalScaleS`:
  empirical shifting and scaling debiasing quantities for functionals of probability distributions.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{sec:general}` (§2.1–§2.4): `sampleLaw`, `xStar`, `sampleAvg`, `bootstrapMean`,
  `bootstrapSingleExpect`, `bootstrapMultiExpect`, `jointExpect`,
  `bootstrapSingleExpect_bootstrapMean_eq_sampleAvg`, `naiveEstimate`, `jensen_convexity_bias`,
  `functionalEmpiricalShiftC`, `functionalEmpiricalScaleS`.
- `\label{eqn:shifting_c_def_1}`,
  `\label{alg:shift_bs}` (§2.2): `populationShiftMSE`, `idealShiftC`,
  `populationShiftMSE_eq_quadratic`, `populationShiftMSE_eq_min_add_sq`,
  `populationShiftMSE_minimal`, `idealShiftC_nonpos_of_convex`, `empiricalShiftC`,
  `shiftDebiasedEstimate`, `expectedShiftC`, `shiftDelta`,
  `empiricalShiftC_eq_expectedShiftC_add_shiftDelta`, `bootstrapMultiExpect_shiftDelta_eq_zero`,
  `bootstrapMultiExpect_empiricalShiftC_eq_expectedShiftC`.
- `\label{eqn:cov_est}` (§2.2): `quadForm`, `sampleCovMatrix`, `covEstimateShiftC`,
  `covEstimateShiftC_eq_neg_trace`.
- `\label{eqn:scaling_s_def_1}`, `\label{alg:scale_bs}` (§2.3):
  `populationScaleMSE`, `idealScaleS`, `populationScaleMSE_eq_quadratic`,
  `populationScaleMSE_minimal`, `empiricalScaleS`, `empiricalScaleS_eq_div_mean`,
  `scaleDebiasedEstimate`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Ambient Euclidean Space, Sampling Law, and Expectations -/

/-- The $n$-fold product measure $\mu^{\otimes n}$ governing $n$ independent and identically
distributed observations $\mathbf{x}_1, \dots, \mathbf{x}_n \in \mathbb{R}^d$ drawn from $\mu$. -/
noncomputable def sampleLaw {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- Defining formula for `sampleLaw`. -/
lemma sampleLaw_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    sampleLaw μ n = Measure.pi fun _ : Fin n ↦ μ :=
  by rfl

/-- When $\mu$ is a probability measure on $\mathbb{R}^d$, the $n$-sample product law
`sampleLaw μ n` is a probability measure on $(\mathbb{R}^d)^n$. -/
instance isProbabilityMeasure_sampleLaw {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sampleLaw μ n) := by
  rw [sampleLaw_def]
  infer_instance

/-- The population mean $\mathbf{x}^* = \mathbb{E}_\mu \mathbf{x} \in \mathbb{R}^d$ of a
distribution $\mu$ on $\mathbb{R}^d$. -/
noncomputable def xStar {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂μ

/-- Defining formula for `xStar`. -/
lemma xStar_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    xStar μ = ∫ x, x ∂μ :=
  by rfl

/-- Coordinate projection of the population mean $\mathbf{x}^* = \mathbb{E}_\mu \mathbf{x}$:
for an integrable distribution $\mu$, the $a$-th coordinate of `xStar μ` is the expectation of
the $a$-th coordinate $x^a$. -/
theorem xStar_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) (a : Fin d) :
    xStar μ a = ∫ x, x a ∂μ := by
  change (EuclideanSpace.proj a) (∫ x, id x ∂μ) = ∫ x, (EuclideanSpace.proj a) (id x) ∂μ
  exact ((EuclideanSpace.proj a).integral_comp_comm hμ).symm

/-- The empirical sample average $\bar{\mathbf{x}} = \frac{1}{n} \sum_{i=1}^n \mathbf{x}_i$ of $n$
observations $\mathbf{x}_1, \dots, \mathbf{x}_n \in \mathbb{R}^d$. -/
noncomputable def sampleAvg {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

/-- Defining formula for `sampleAvg`. -/
lemma sampleAvg_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleAvg x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i :=
  by rfl

/-- Continuity of the empirical sample average `sampleAvg`. -/
theorem continuous_sampleAvg {d n : ℕ} :
    Continuous (sampleAvg : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) := by
  unfold sampleAvg
  fun_prop

/-- Coordinate evaluation of the sample average $\bar{\mathbf{x}}$. -/
@[simp, grind =]
theorem sampleAvg_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    sampleAvg x a = (n : ℝ)⁻¹ * ∑ i : Fin n, x i a := by
  change (EuclideanSpace.proj a) (sampleAvg x) = (n : ℝ)⁻¹ * ∑ i : Fin n, x i a
  rw [sampleAvg_def, map_smul, map_sum, smul_eq_mul]
  rfl

/-- For $n \ge 1$, the deviations $\mathbf{x}_i - \bar{\mathbf{x}}$ from the sample average sum to
zero. -/
theorem sum_sub_sampleAvg_eq_zero {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (x i - sampleAvg x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    sampleAvg_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0, one_smul,
    sub_self]

/-- Each coordinate evaluation $x \mapsto x_i$ is integrable under `sampleLaw μ n` when
`Integrable id μ`. -/
theorem integrable_eval_sampleLaw {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) (i : Fin n) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x i) (sampleLaw μ n) := by
  rw [sampleLaw_def]
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have hmap : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      ((Measure.pi fun _ : Fin n ↦ μ).map (Function.eval i)) := by
    rwa [hmp.map_eq]
  exact (integrable_map_measure hmap.1 hmp.measurable.aemeasurable).mp hmap

/-- The sample average `sampleAvg` is integrable under `sampleLaw μ n` when `Integrable id μ`. -/
theorem integrable_sampleAvg {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) :
    Integrable (sampleAvg : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
      (sampleLaw μ n) := by
  unfold sampleAvg
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_eval_sampleLaw μ hμ i).smul (n : ℝ)⁻¹

/-- Unbiasedness of the sample average: for $n \ge 1$ and an integrable probability distribution
$\mu$, $\mathbb{E}[\bar{\mathbf{x}}] = \mathbf{x}^*$. -/
theorem integral_sampleAvg_eq_xStar {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) :
    ∫ x, sampleAvg x ∂sampleLaw μ n = xStar μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∀ i : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x i) (sampleLaw μ n) :=
    integrable_eval_sampleLaw μ hμ
  have heval : ∀ i : Fin n,
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), x i ∂sampleLaw μ n = xStar μ := by
    intro i
    rw [sampleLaw_def, xStar_def]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hmap_asm : AEStronglyMeasurable
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        ((Measure.pi fun _ : Fin n ↦ μ).map (Function.eval i)) := by
      rw [hmp.map_eq]
      exact hμ.1
    calc ∫ x : Fin n → EuclideanSpace ℝ (Fin d), id (x i) ∂Measure.pi (fun _ : Fin n ↦ μ)
        = ∫ y, id y ∂(Measure.pi (fun _ : Fin n ↦ μ)).map (Function.eval i) :=
          (integral_map hmp.measurable.aemeasurable hmap_asm).symm
      _ = ∫ y, y ∂μ := by rw [hmp.map_eq]; rfl
  simp_rw [sampleAvg_def]
  rw [integral_smul, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- The bootstrap resampled mean $\tilde{\mathbf{x}} = \frac{1}{m} \sum_{j=1}^m \mathbf{x}_{k_j}$
associated with a resample selection map $k : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
noncomputable def bootstrapMean {d n m : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin m → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, x (k j)

/-- Defining formula for `bootstrapMean`. -/
lemma bootstrapMean_def {d n m : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin m → Fin n) :
    bootstrapMean x k = (m : ℝ)⁻¹ • ∑ j : Fin m, x (k j) :=
  by rfl

/-- Continuity of `x ↦ bootstrapMean x k` for any fixed resample selection map $k$. -/
theorem continuous_bootstrapMean {d n m : ℕ} (k : Fin m → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ bootstrapMean x k) := by
  unfold bootstrapMean
  fun_prop

/-- Coordinate evaluation of the bootstrap resampled mean $\tilde{\mathbf{x}}$. -/
@[simp, grind =]
theorem bootstrapMean_apply {d n m : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin m → Fin n) (a : Fin d) :
    bootstrapMean x k a = (m : ℝ)⁻¹ * ∑ j : Fin m, x (k j) a := by
  change (EuclideanSpace.proj a) (bootstrapMean x k) = (m : ℝ)⁻¹ * ∑ j : Fin m, x (k j) a
  rw [bootstrapMean_def, map_smul, map_sum, smul_eq_mul]
  rfl

/-- Conditional bootstrap expectation $\mathbb{E}_{\tilde{\mathbf{x}}}[\phi]$ over a single
uniformly drawn bootstrap resample $k : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ of size $m$ from $n$
observations. -/
noncomputable def bootstrapSingleExpect {n m : ℕ} (ϕ : (Fin m → Fin n) → ℝ) : ℝ :=
  (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ * ∑ k : Fin m → Fin n, ϕ k

/-- Defining formula for `bootstrapSingleExpect`. -/
lemma bootstrapSingleExpect_def {n m : ℕ} (ϕ : (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect ϕ =
      (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ * ∑ k : Fin m → Fin n, ϕ k :=
  by rfl

/-- Continuity of `bootstrapSingleExpect` with respect to a topological parameter. -/
theorem continuous_bootstrapSingleExpect {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {Φ : X → (Fin m → Fin n) → ℝ} (hΦ : ∀ k : Fin m → Fin n, Continuous (fun x ↦ Φ x k)) :
    Continuous (fun x ↦ bootstrapSingleExpect (Φ x)) := by
  unfold bootstrapSingleExpect
  fun_prop

/-- Additivity of `bootstrapSingleExpect`. -/
theorem bootstrapSingleExpect_add {n m : ℕ} (ϕ₁ ϕ₂ : (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect (fun k ↦ ϕ₁ k + ϕ₂ k) =
      bootstrapSingleExpect ϕ₁ + bootstrapSingleExpect ϕ₂ := by
  simp only [bootstrapSingleExpect_def, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `bootstrapSingleExpect`. -/
theorem bootstrapSingleExpect_sub {n m : ℕ} (ϕ₁ ϕ₂ : (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect (fun k ↦ ϕ₁ k - ϕ₂ k) =
      bootstrapSingleExpect ϕ₁ - bootstrapSingleExpect ϕ₂ := by
  simp only [bootstrapSingleExpect_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar multiplication linearity of `bootstrapSingleExpect`. -/
theorem bootstrapSingleExpect_const_mul {n m : ℕ} (c : ℝ) (ϕ : (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect (fun k ↦ c * ϕ k) = c * bootstrapSingleExpect ϕ := by
  simp only [bootstrapSingleExpect_def, ← Finset.mul_sum]
  ring

/-- Linearity of `bootstrapSingleExpect` over a finite sum. -/
theorem bootstrapSingleExpect_sum {ι : Type*} {n m : ℕ} (s : Finset ι)
    (ϕ : ι → (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect (fun k ↦ ∑ i ∈ s, ϕ i k) =
      ∑ i ∈ s, bootstrapSingleExpect (ϕ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bootstrapSingleExpect_def]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [bootstrapSingleExpect_add, ih]

/-- When $n \ge 1$, the single-resample bootstrap expectation of a constant $c$ is $c$. -/
@[simp]
theorem bootstrapSingleExpect_const {n m : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    bootstrapSingleExpect (fun _ : Fin m → Fin n ↦ c) = c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bootstrapSingleExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Monotonicity of `bootstrapSingleExpect`. -/
theorem bootstrapSingleExpect_mono {n m : ℕ} {ϕ₁ ϕ₂ : (Fin m → Fin n) → ℝ}
    (h : ∀ k : Fin m → Fin n, ϕ₁ k ≤ ϕ₂ k) :
    bootstrapSingleExpect ϕ₁ ≤ bootstrapSingleExpect ϕ₂ := by
  rw [bootstrapSingleExpect_def, bootstrapSingleExpect_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h k) (by positivity)

/-- Projection identity for `bootstrapSingleExpect`: a function depending only on the $j_0$-th
resample draw has expectation equal to the uniform average over $\mathrm{Fin}\,n$. -/
theorem bootstrapSingleExpect_eval {n m : ℕ} (hn : 1 ≤ n) (j₀ : Fin m) (g : Fin n → ℝ) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ g (k j₀)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g i := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Rest := {j : Fin m // j ≠ j₀} → Fin n
  let e : (Fin m → Fin n) ≃ Fin n × Rest :=
    Equiv.piSplitAt j₀ (fun _ : Fin m ↦ Fin n)
  have hcard_eq : Fintype.card (Fin m → Fin n) = n * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ k : Fin m → Fin n, g (k j₀)) =
      (Fintype.card Rest : ℝ) * ∑ i : Fin n, g i := by
    rw [← Equiv.sum_comp e.symm]
    have he : ∀ p : Fin n × Rest, g (e.symm p j₀) = g p.1 := fun p ↦ by
      change g ((e (e.symm p)).1) = g p.1
      rw [Equiv.apply_symm_apply]
    simp_rw [he]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, mul_comm]
  rw [bootstrapSingleExpect_def, hcard_eq, Nat.cast_mul, hsum]
  field_simp [hRest_ne]

/-- Independence of distinct draw coordinates $j_1 \ne j_2$ under `bootstrapSingleExpect`. -/
theorem bootstrapSingleExpect_eval_mul_of_ne {n m : ℕ} (hn : 1 ≤ n) {j₁ j₂ : Fin m}
    (hj : j₁ ≠ j₂) (g₁ g₂ : Fin n → ℝ) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ g₁ (k j₁) * g₂ (k j₂)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, g₁ i) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g₂ i) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Sub₁ := {j : Fin m // j ≠ j₁}
  let j₂' : Sub₁ := ⟨j₂, hj.symm⟩
  let Rest := {u : Sub₁ // u ≠ j₂'} → Fin n
  let e₁ : (Fin m → Fin n) ≃ Fin n × (Sub₁ → Fin n) :=
    Equiv.piSplitAt j₁ (fun _ : Fin m ↦ Fin n)
  let e₂ : (Sub₁ → Fin n) ≃ Fin n × Rest :=
    Equiv.piSplitAt j₂' (fun _ : Sub₁ ↦ Fin n)
  let e : (Fin m → Fin n) ≃ Fin n × (Fin n × Rest) :=
    e₁.trans (Equiv.prodCongr (Equiv.refl _) e₂)
  have hcard_eq : Fintype.card (Fin m → Fin n) = n * (n * Fintype.card Rest) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ k : Fin m → Fin n, g₁ (k j₁) * g₂ (k j₂)) =
      (Fintype.card Rest : ℝ) * ((∑ i₁ : Fin n, g₁ i₁) * ∑ i₂ : Fin n, g₂ i₂) := by
    rw [← Equiv.sum_comp e.symm]
    have he : ∀ p : Fin n × (Fin n × Rest),
        g₁ (e.symm p j₁) * g₂ (e.symm p j₂) = g₁ p.1 * g₂ p.2.1 := fun p ↦ by
      have hp1 : e.symm p j₁ = p.1 := by
        change (e₁ (e.symm p)).1 = p.1
        have htrans : e₁ (e.symm p) = (p.1, e₂.symm p.2) := by
          dsimp [e]
          rw [Equiv.apply_symm_apply]
          rfl
        rw [htrans]
      have hp2 : e.symm p j₂ = p.2.1 := by
        change (e₂ (e₁ (e.symm p)).2).1 = p.2.1
        exact congrArg (fun q ↦ q.2.1) (Equiv.apply_symm_apply e p)
      rw [hp1, hp2]
    simp_rw [he]
    calc (∑ p : Fin n × (Fin n × Rest), g₁ p.1 * g₂ p.2.1)
        = ∑ i₁ : Fin n, ∑ q : Fin n × Rest, g₁ i₁ * g₂ q.1 := Fintype.sum_prod_type _
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ _ : Rest, g₁ i₁ * g₂ i₂ :=
          Finset.sum_congr rfl fun i₁ _ ↦ Fintype.sum_prod_type _
      _ = (Fintype.card Rest : ℝ) * ((∑ i₁ : Fin n, g₁ i₁) * ∑ i₂ : Fin n, g₂ i₂) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [bootstrapSingleExpect_def, hcard_eq, Nat.cast_mul, Nat.cast_mul, hsum]
  field_simp [hRest_ne]

/-- Unbiasedness of the bootstrap resampled mean conditional on the observations:
for $n \ge 1$ and $m \ge 1$, the single-resample bootstrap expectation of the $a$-th coordinate of
`bootstrapMean x k` equals `sampleAvg x a`. -/
theorem bootstrapSingleExpect_bootstrapMean_eq_sampleAvg {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ bootstrapMean x k a) = sampleAvg x a := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [bootstrapMean_apply]
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_eval hn _ (fun i : Fin n ↦ x i a)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hm0, one_mul, sampleAvg_apply]

/-- Bridge theorem connecting `bootstrapSingleExpect` to integration against the product measure
`(ProbabilityMeasure.pi fun _ : Fin m ↦
  TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure`. -/
theorem integral_pi_empiricalMeasureOfFintype_eq_bootstrapSingleExpect {d n m : ℕ}
    (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {Φ : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : StronglyMeasurable Φ) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    ∫ y, Φ y ∂(ProbabilityMeasure.pi fun _ : Fin m ↦
        TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure =
      bootstrapSingleExpect (fun k : Fin m → Fin n ↦ Φ (fun j ↦ x (k j))) := by
  dsimp only
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsel : Measurable (fun k : Fin m → Fin n ↦ fun j : Fin m ↦ x (k j)) :=
    measurable_of_finite _
  rw [TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn,
    integral_map hsel.aemeasurable hΦ.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformOn_univ, bootstrapSingleExpect_def, smul_eq_mul]

/-- Conditional bootstrap expectation $\mathbb{E}_{\tilde{\mathbf{x}}}[\psi]$ over $K$ independent
bootstrap resamples $k_1, \dots, k_K : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ of size $n$. -/
noncomputable def bootstrapMultiExpect {n K : ℕ} (ψ : (Fin K → Fin n → Fin n) → ℝ) : ℝ :=
  (Fintype.card (Fin K → Fin n → Fin n) : ℝ)⁻¹ * ∑ k : Fin K → Fin n → Fin n, ψ k

/-- Defining formula for `bootstrapMultiExpect`. -/
lemma bootstrapMultiExpect_def {n K : ℕ} (ψ : (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect ψ =
      (Fintype.card (Fin K → Fin n → Fin n) : ℝ)⁻¹ * ∑ k : Fin K → Fin n → Fin n, ψ k :=
  by rfl

/-- Continuity of `bootstrapMultiExpect` with respect to a topological parameter. -/
theorem continuous_bootstrapMultiExpect {X : Type*} [TopologicalSpace X] {n K : ℕ}
    {Ψ : X → (Fin K → Fin n → Fin n) → ℝ}
    (hΨ : ∀ k : Fin K → Fin n → Fin n, Continuous (fun x ↦ Ψ x k)) :
    Continuous (fun x ↦ bootstrapMultiExpect (Ψ x)) := by
  unfold bootstrapMultiExpect
  fun_prop

/-- Additivity of `bootstrapMultiExpect`. -/
theorem bootstrapMultiExpect_add {n K : ℕ} (ψ₁ ψ₂ : (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k ↦ ψ₁ k + ψ₂ k) =
      bootstrapMultiExpect ψ₁ + bootstrapMultiExpect ψ₂ := by
  simp only [bootstrapMultiExpect_def, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `bootstrapMultiExpect`. -/
theorem bootstrapMultiExpect_sub {n K : ℕ} (ψ₁ ψ₂ : (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k ↦ ψ₁ k - ψ₂ k) =
      bootstrapMultiExpect ψ₁ - bootstrapMultiExpect ψ₂ := by
  simp only [bootstrapMultiExpect_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar multiplication linearity of `bootstrapMultiExpect`. -/
theorem bootstrapMultiExpect_const_mul {n K : ℕ} (c : ℝ) (ψ : (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k ↦ c * ψ k) = c * bootstrapMultiExpect ψ := by
  simp only [bootstrapMultiExpect_def, ← Finset.mul_sum]
  ring

/-- The $K$-resample bootstrap expectation of a constant $c$ is $c$. -/
@[simp]
theorem bootstrapMultiExpect_const {n K : ℕ} (c : ℝ) :
    bootstrapMultiExpect (fun _ : Fin K → Fin n → Fin n ↦ c) = c := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have hcard : (Fintype.card (Fin K → Fin n → Fin n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bootstrapMultiExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Monotonicity of `bootstrapMultiExpect`. -/
theorem bootstrapMultiExpect_mono {n K : ℕ} {ψ₁ ψ₂ : (Fin K → Fin n → Fin n) → ℝ}
    (h : ∀ k : Fin K → Fin n → Fin n, ψ₁ k ≤ ψ₂ k) :
    bootstrapMultiExpect ψ₁ ≤ bootstrapMultiExpect ψ₂ := by
  rw [bootstrapMultiExpect_def, bootstrapMultiExpect_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h k) (by positivity)

/-- Linearity of `bootstrapMultiExpect` over a finite sum. -/
theorem bootstrapMultiExpect_sum {ι : Type*} {n K : ℕ} (s : Finset ι)
    (ψ : ι → (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k ↦ ∑ i ∈ s, ψ i k) =
      ∑ i ∈ s, bootstrapMultiExpect (ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bootstrapMultiExpect_def]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [bootstrapMultiExpect_add, ih]

/-- Projection identity for `bootstrapMultiExpect`: a function depending only on the $r$-th
bootstrap resample has expectation equal to `bootstrapSingleExpect`. -/
theorem bootstrapMultiExpect_eval {n K : ℕ} (r : Fin K) (g : (Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ g (k r)) =
      bootstrapSingleExpect g := by
  classical
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  let Rest := {r' : Fin K // r' ≠ r} → (Fin n → Fin n)
  let e : (Fin K → Fin n → Fin n) ≃ (Fin n → Fin n) × Rest :=
    Equiv.piSplitAt r (fun _ : Fin K ↦ Fin n → Fin n)
  have hcard_eq : Fintype.card (Fin K → Fin n → Fin n) =
      Fintype.card (Fin n → Fin n) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ k : Fin K → Fin n → Fin n, g (k r)) =
      (Fintype.card Rest : ℝ) * ∑ k₀ : Fin n → Fin n, g k₀ := by
    rw [← Equiv.sum_comp e.symm]
    have he : ∀ p : (Fin n → Fin n) × Rest, g (e.symm p r) = g p.1 := by
      intro p
      change g ((e (e.symm p)).1) = g p.1
      rw [Equiv.apply_symm_apply]
    simp_rw [he]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, mul_comm]
  rw [bootstrapMultiExpect_def, bootstrapSingleExpect_def, hcard_eq, Nat.cast_mul, hsum]
  field_simp [hRest_ne]

/-- Independence of distinct bootstrap resamples $r_1 \ne r_2$ under `bootstrapMultiExpect`:
the expectation of $g_1(k_{r_1}) g_2(k_{r_2})$ factors as the product of their single-resample
expectations. -/
theorem bootstrapMultiExpect_eval_mul_of_ne {n K : ℕ} {r₁ r₂ : Fin K} (hr : r₁ ≠ r₂)
    (g₁ g₂ : (Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ g₁ (k r₁) * g₂ (k r₂)) =
      bootstrapSingleExpect g₁ * bootstrapSingleExpect g₂ := by
  classical
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  let Sub₁ := {r' : Fin K // r' ≠ r₁}
  let r₂' : Sub₁ := ⟨r₂, hr.symm⟩
  let Rest := {u : Sub₁ // u ≠ r₂'} → (Fin n → Fin n)
  let e₁ : (Fin K → Fin n → Fin n) ≃ (Fin n → Fin n) × (Sub₁ → Fin n → Fin n) :=
    Equiv.piSplitAt r₁ (fun _ : Fin K ↦ Fin n → Fin n)
  let e₂ : (Sub₁ → Fin n → Fin n) ≃ (Fin n → Fin n) × Rest :=
    Equiv.piSplitAt r₂' (fun _ : Sub₁ ↦ Fin n → Fin n)
  let e : (Fin K → Fin n → Fin n) ≃ (Fin n → Fin n) × ((Fin n → Fin n) × Rest) :=
    e₁.trans (Equiv.prodCongr (Equiv.refl _) e₂)
  have hcard_eq : Fintype.card (Fin K → Fin n → Fin n) =
      Fintype.card (Fin n → Fin n) * (Fintype.card (Fin n → Fin n) * Fintype.card Rest) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ k : Fin K → Fin n → Fin n, g₁ (k r₁) * g₂ (k r₂)) =
      (Fintype.card Rest : ℝ) *
        ((∑ k₁ : Fin n → Fin n, g₁ k₁) * ∑ k₂ : Fin n → Fin n, g₂ k₂) := by
    rw [← Equiv.sum_comp e.symm]
    have he : ∀ p : (Fin n → Fin n) × ((Fin n → Fin n) × Rest),
        g₁ (e.symm p r₁) * g₂ (e.symm p r₂) = g₁ p.1 * g₂ p.2.1 := by
      intro p
      have hp1 : e.symm p r₁ = p.1 := by
        change (e₁ (e.symm p)).1 = p.1
        have htrans : e₁ (e.symm p) = (p.1, e₂.symm p.2) := by
          dsimp [e]
          rw [Equiv.apply_symm_apply]
          rfl
        rw [htrans]
      have hp2 : e.symm p r₂ = p.2.1 := by
        change (e₂ (e₁ (e.symm p)).2).1 = p.2.1
        have htrans : e (e.symm p) = p := Equiv.apply_symm_apply e p
        exact congrArg (fun q ↦ q.2.1) htrans
      rw [hp1, hp2]
    simp_rw [he]
    calc (∑ p : (Fin n → Fin n) × ((Fin n → Fin n) × Rest), g₁ p.1 * g₂ p.2.1)
        = ∑ k₁ : Fin n → Fin n, ∑ q : (Fin n → Fin n) × Rest, g₁ k₁ * g₂ q.1 :=
          Fintype.sum_prod_type _
      _ = ∑ k₁ : Fin n → Fin n, ∑ k₂ : Fin n → Fin n, ∑ _ : Rest, g₁ k₁ * g₂ k₂ :=
          Finset.sum_congr rfl fun k₁ _ ↦ Fintype.sum_prod_type _
      _ = (Fintype.card Rest : ℝ) *
            ((∑ k₁ : Fin n → Fin n, g₁ k₁) * ∑ k₂ : Fin n → Fin n, g₂ k₂) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [bootstrapMultiExpect_def, bootstrapSingleExpect_def, bootstrapSingleExpect_def,
    hcard_eq, Nat.cast_mul, Nat.cast_mul, hsum]
  field_simp [hRest_ne]

/-- The joint expectation $\mathbb{E}[\Psi]$ over both the population sample
$\mathbf{x}_1, \dots, \mathbf{x}_n \stackrel{\mathrm{i.i.d.}}{\sim} \mu$ and the $K$ bootstrap
resamples. -/
noncomputable def jointExpect {d n K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ) : ℝ :=
  ∫ x, bootstrapMultiExpect (Ψ x) ∂sampleLaw μ n

/-- Defining formula for `jointExpect`. -/
lemma jointExpect_def {d n K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ) :
    jointExpect μ Ψ = ∫ x, bootstrapMultiExpect (Ψ x) ∂sampleLaw μ n :=
  by rfl

/-! ### Section 2: Naive Estimator, Jensen Bias, Shifting, Covariance, and Scaling Methods -/

/-- The naive plug-in estimator $F(\bar{\mathbf{x}})$ evaluating $F$ at the sample average. -/
noncomputable def naiveEstimate {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (sampleAvg x)

/-- Defining formula for `naiveEstimate`. -/
lemma naiveEstimate_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    naiveEstimate F x = F (sampleAvg x) :=
  by rfl

/-- Jensen's convexity bias inequality: for a convex function $F : \mathbb{R}^d \to \mathbb{R}$ and
$n \ge 1$ i.i.d. observations from $\mu$, the naive plug-in estimator $F(\bar{\mathbf{x}})$ has
nonnegative bias $F(\mathbf{x}^*) \le \mathbb{E}[F(\bar{\mathbf{x}})]$. -/
theorem jensen_convexity_bias {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n)) :
    F (xStar μ) ≤ ∫ x, F (sampleAvg x) ∂sampleLaw μ n := by
  have hcont : ContinuousOn F Set.univ := hF.continuousOn isOpen_univ
  have havg_int : Integrable sampleAvg (sampleLaw μ n) := integrable_sampleAvg μ hμ
  have hle := hF.map_integral_le hcont isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) havg_int hF_int
  rwa [integral_sampleAvg_eq_xStar hn μ hμ] at hle

/-- Population mean squared error $\mathbb{E}[(F(\bar{\mathbf{x}}) + c - F(\mathbf{x}^*))^2]$ of
the additive shifting estimator $F(\bar{\mathbf{x}}) + c$. -/
noncomputable def populationShiftMSE {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (c : ℝ) : ℝ :=
  ∫ x, (F (sampleAvg x) + c - F (xStar μ)) ^ 2 ∂sampleLaw μ n

/-- Defining formula for `populationShiftMSE`. -/
lemma populationShiftMSE_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (c : ℝ) :
    populationShiftMSE F μ n c =
      ∫ x, (F (sampleAvg x) + c - F (xStar μ)) ^ 2 ∂sampleLaw μ n :=
  by rfl

/-- The ideal population shifting debiasing constant
$c = F(\mathbf{x}^*) - \mathbb{E}F(\bar{\mathbf{x}})$. -/
noncomputable def idealShiftC {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  F (xStar μ) - ∫ x, F (sampleAvg x) ∂sampleLaw μ n

/-- Defining formula for `idealShiftC`. -/
lemma idealShiftC_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    idealShiftC F μ n = F (xStar μ) - ∫ x, F (sampleAvg x) ∂sampleLaw μ n :=
  by rfl

/-- Quadratic expansion of the population shifting mean squared error in $c$:
$\mathbb{E}[(F(\bar{\mathbf{x}}) + c - F(\mathbf{x}^*))^2] = c^2 +
2c\,\mathbb{E}[F(\bar{\mathbf{x}}) - F(\mathbf{x}^*)] +
\mathbb{E}[(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2]$. -/
theorem populationShiftMSE_eq_quadratic {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n))
    (hF_sq : Integrable (fun x ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2) (sampleLaw μ n))
    (c : ℝ) :
    populationShiftMSE F μ n c =
      c ^ 2 + 2 * c * (∫ x, (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n) +
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  have hD_int : Integrable (fun x ↦ F (sampleAvg x) - F (xStar μ)) (sampleLaw μ n) :=
    hF_int.sub (integrable_const (F (xStar μ)))
  have h1 : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin d) ↦ c ^ 2) (sampleLaw μ n) :=
    integrable_const (c ^ 2)
  have h2 : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ 2 * c * (F (sampleAvg x) - F (xStar μ)))
      (sampleLaw μ n) :=
    hD_int.const_mul (2 * c)
  have h12 : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        c ^ 2 + 2 * c * (F (sampleAvg x) - F (xStar μ)))
      (sampleLaw μ n) :=
    h1.add h2
  have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (F (sampleAvg x) + c - F (xStar μ)) ^ 2) =
      fun x ↦ (c ^ 2 + 2 * c * (F (sampleAvg x) - F (xStar μ))) +
        (F (sampleAvg x) - F (xStar μ)) ^ 2 := by
    funext x
    ring
  rw [populationShiftMSE_def, hexp, integral_add h12 hF_sq, integral_add h1 h2,
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Decomposition of the population shifting MSE around its unique minimizer `idealShiftC`:
$\mathrm{MSE}(c) = \mathrm{MSE}(c^*) + (c - c^*)^2$. -/
theorem populationShiftMSE_eq_min_add_sq {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n))
    (hF_sq : Integrable (fun x ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2) (sampleLaw μ n))
    (c : ℝ) :
    populationShiftMSE F μ n c =
      populationShiftMSE F μ n (idealShiftC F μ n) + (c - idealShiftC F μ n) ^ 2 := by
  have hmean : ∫ x, (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n = -idealShiftC F μ n := by
    rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul,
      idealShiftC_def]
    ring
  rw [populationShiftMSE_eq_quadratic F μ hF_int hF_sq c,
    populationShiftMSE_eq_quadratic F μ hF_int hF_sq (idealShiftC F μ n), hmean]
  ring

/-- The ideal shifting constant `idealShiftC` minimizes `populationShiftMSE` over all
$c \in \mathbb{R}$. -/
theorem populationShiftMSE_minimal {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n))
    (hF_sq : Integrable (fun x ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2) (sampleLaw μ n))
    (c : ℝ) :
    populationShiftMSE F μ n (idealShiftC F μ n) ≤ populationShiftMSE F μ n c := by
  rw [populationShiftMSE_eq_min_add_sq F μ hF_int hF_sq c]
  linarith [sq_nonneg (c - idealShiftC F μ n)]

/-- For a convex function $F$, the ideal shifting constant `idealShiftC F μ n` is nonpositive. -/
theorem idealShiftC_nonpos_of_convex {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n)) :
    idealShiftC F μ n ≤ 0 := by
  rw [idealShiftC_def, sub_nonpos]
  exact jensen_convexity_bias hn μ hF hμ hF_int

/-- The empirical bootstrap shifting debiasing quantity
$\hat{c} = F(\bar{\mathbf{x}}) - \frac{1}{K} \sum_{r=1}^K F(\tilde{\mathbf{x}}_r)$. -/
noncomputable def empiricalShiftC {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  F (sampleAvg x) - (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r))

/-- Defining formula for `empiricalShiftC`. -/
lemma empiricalShiftC_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    empiricalShiftC F x k =
      F (sampleAvg x) - (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) :=
  by rfl

/-- The shifting-debiased estimator $F(\bar{\mathbf{x}}) + \hat{c}$. -/
noncomputable def shiftDebiasedEstimate {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  F (sampleAvg x) + empiricalShiftC F x k

/-- Defining formula for `shiftDebiasedEstimate`. -/
lemma shiftDebiasedEstimate_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    shiftDebiasedEstimate F x k = F (sampleAvg x) + empiricalShiftC F x k :=
  by rfl

/-- The conditional bootstrap expectation of the shifting quantity
$\bar{c} = \mathbb{E}_{\tilde{\mathbf{x}}}[\hat{c}] =
F(\bar{\mathbf{x}}) - \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})]$. -/
noncomputable def expectedShiftC {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (sampleAvg x) - bootstrapSingleExpect (fun k : Fin n → Fin n ↦ F (bootstrapMean x k))

/-- Defining formula for `expectedShiftC`. -/
lemma expectedShiftC_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    expectedShiftC F x =
      F (sampleAvg x) - bootstrapSingleExpect (fun k : Fin n → Fin n ↦ F (bootstrapMean x k)) :=
  by rfl

/-- The bootstrap resampling fluctuation
$\delta = \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})] -
\frac{1}{K} \sum_{r=1}^K F(\tilde{\mathbf{x}}_r)$. -/
noncomputable def shiftDelta {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) -
    (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r))

/-- Defining formula for `shiftDelta`. -/
lemma shiftDelta_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    shiftDelta F x k =
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) -
        (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) :=
  by rfl

/-- Decomposition $\hat{c} = \bar{c} + \delta$ of the empirical shifting debiasing quantity into its
conditional bootstrap mean and zero-mean resampling fluctuation. -/
theorem empiricalShiftC_eq_expectedShiftC_add_shiftDelta {d n K : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k : Fin K → Fin n → Fin n) :
    empiricalShiftC F x k = expectedShiftC F x + shiftDelta F x k := by
  rw [empiricalShiftC_def, expectedShiftC_def, shiftDelta_def]
  ring

/-- For $K \ge 1$, the conditional bootstrap expectation of the resampling fluctuation $\delta$
is zero: $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta] = 0$. -/
theorem bootstrapMultiExpect_shiftDelta_eq_zero {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (shiftDelta (K := K) F x) = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold shiftDelta
  rw [bootstrapMultiExpect_sub, bootstrapMultiExpect_const, bootstrapMultiExpect_const_mul,
    bootstrapMultiExpect_sum]
  simp_rw [bootstrapMultiExpect_eval (g := fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hK0, one_mul, sub_self]

/-- For $K \ge 1$, the conditional bootstrap expectation of $\hat{c}$ equals $\bar{c}$:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\hat{c}] = \bar{c}$. -/
theorem bootstrapMultiExpect_empiricalShiftC_eq_expectedShiftC {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (empiricalShiftC (K := K) F x) = expectedShiftC F x := by
  have hfun : empiricalShiftC (K := K) F x =
      fun k : Fin K → Fin n → Fin n ↦ expectedShiftC F x + shiftDelta F x k :=
    funext fun k ↦ empiricalShiftC_eq_expectedShiftC_add_shiftDelta F x k
  rw [hfun, bootstrapMultiExpect_add, bootstrapMultiExpect_const,
    bootstrapMultiExpect_shiftDelta_eq_zero hK, add_zero]

/-- The quadratic form
$\|\mathbf{v}\|_A^2 = \mathbf{v}^T A \mathbf{v} = \sum_{a,b=1}^d v^a A_{ab} v^b$
associated with a $d \times d$ matrix $A$ and vector $\mathbf{v} \in \mathbb{R}^d$. -/
noncomputable def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, v a * A a b * v b

/-- Defining formula for `quadForm`. -/
lemma quadForm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A v = ∑ a : Fin d, ∑ b : Fin d, v a * A a b * v b :=
  by rfl

/-- Continuity of `quadForm A` for any matrix $A$. -/
theorem continuous_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadForm A) := by
  unfold quadForm
  fun_prop

/-- `quadForm` at the zero vector is zero. -/
@[simp, grind =]
theorem quadForm_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    quadForm A (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [quadForm_def]

/-- `quadForm` is invariant under negation of the vector argument. -/
@[simp, grind =]
theorem quadForm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A (-v) = quadForm A v := by
  simp only [quadForm_def, PiLp.neg_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- `quadForm` scales quadratically under scalar multiplication of the vector argument. -/
theorem quadForm_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm A (c • v) = c ^ 2 * quadForm A v := by
  simp only [quadForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Linearity of `quadForm` in the matrix argument under addition. -/
theorem quadForm_add_matrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp only [quadForm_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Linearity of `quadForm` in the matrix argument under subtraction. -/
theorem quadForm_sub_matrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  simp only [quadForm_def, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The unbiased sample covariance matrix
$\widehat{C} = \frac{1}{n-1} \sum_{i=1}^n
(\mathbf{x}_i - \bar{\mathbf{x}})(\mathbf{x}_i - \bar{\mathbf{x}})^T$. -/
noncomputable def sampleCovMatrix {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)

/-- Defining formula for `sampleCovMatrix`. -/
lemma sampleCovMatrix_def {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    sampleCovMatrix x a b =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b) :=
  by rfl

/-- The covariance-estimate shifting debiasing quantity
$\hat{c}_{\mathrm{cov}} = -\frac{1}{2n(n-1)} \sum_{i=1}^n
(\mathbf{x}_i - \bar{\mathbf{x}})^T H (\mathbf{x}_i - \bar{\mathbf{x}})$. -/
noncomputable def covEstimateShiftC {d n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, quadForm H (x i - sampleAvg x)

/-- Defining formula for `covEstimateShiftC`. -/
lemma covEstimateShiftC_def {d n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    covEstimateShiftC H x =
      -(2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, quadForm H (x i - sampleAvg x) :=
  by rfl

/-- Equivalence of the trace representation and quadratic-form representation of the
covariance-estimate debiasing shift:
$-\frac{1}{2n} \mathrm{Tr}(\widehat{C} H) =
-\frac{1}{2n(n-1)} \sum_{i=1}^n
(\mathbf{x}_i - \bar{\mathbf{x}})^T H (\mathbf{x}_i - \bar{\mathbf{x}})$. -/
theorem covEstimateShiftC_eq_neg_trace {d n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    -(2 * (n : ℝ))⁻¹ * Matrix.trace (sampleCovMatrix x * H) = covEstimateShiftC H x := by
  have htr : Matrix.trace (sampleCovMatrix x * H) =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, quadForm H (x i - sampleAvg x) := by
    rw [Matrix.trace, Finset.mul_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sampleCovMatrix_def, quadForm_def]
    calc (∑ a : Fin d, ∑ b : Fin d,
          (((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) *
            H b a)
        = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n,
            ((n : ℝ) - 1)⁻¹ * ((x i a - sampleAvg x a) * (x i b - sampleAvg x b) * H b a) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ b : Fin d, ∑ a : Fin d, ∑ i : Fin n,
            ((n : ℝ) - 1)⁻¹ * ((x i a - sampleAvg x a) * (x i b - sampleAvg x b) * H b a) :=
          Finset.sum_comm
      _ = ∑ b : Fin d, ∑ i : Fin n, ∑ a : Fin d,
            ((n : ℝ) - 1)⁻¹ * ((x i a - sampleAvg x a) * (x i b - sampleAvg x b) * H b a) :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ b : Fin d, ∑ a : Fin d,
            ((n : ℝ) - 1)⁻¹ * ((x i a - sampleAvg x a) * (x i b - sampleAvg x b) * H b a) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ((n : ℝ) - 1)⁻¹ * ∑ b : Fin d, ∑ a : Fin d,
            (x i b - sampleAvg x b) * H b a * (x i a - sampleAvg x a) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change ((n : ℝ) - 1)⁻¹ *
              ((x i a - sampleAvg x a) * (x i b - sampleAvg x b) * H b a) =
            ((n : ℝ) - 1)⁻¹ *
              ((x i b - sampleAvg x b) * H b a * (x i a - sampleAvg x a))
          ring
  have hinv : (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ = ((n : ℝ) - 1)⁻¹ * (2 * (n : ℝ))⁻¹ :=
    mul_inv_rev (2 * (n : ℝ)) ((n : ℝ) - 1)
  rw [htr, covEstimateShiftC_def, hinv]
  ring

/-- Population mean squared error $\mathbb{E}[(s F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2]$ of the
multiplicative scaling estimator $s F(\bar{\mathbf{x}})$. -/
noncomputable def populationScaleMSE {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ x, (s * F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n

/-- Defining formula for `populationScaleMSE`. -/
lemma populationScaleMSE_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (s : ℝ) :
    populationScaleMSE F μ n s =
      ∫ x, (s * F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n :=
  by rfl

/-- The ideal population scaling factor
$s = \frac{F(\mathbf{x}^*)\,\mathbb{E}[F(\bar{\mathbf{x}})]}{\mathbb{E}[F(\bar{\mathbf{x}})^2]}$. -/
noncomputable def idealScaleS {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  (F (xStar μ) * ∫ x, F (sampleAvg x) ∂sampleLaw μ n) /
    ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n

/-- Defining formula for `idealScaleS`. -/
lemma idealScaleS_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    idealScaleS F μ n =
      (F (xStar μ) * ∫ x, F (sampleAvg x) ∂sampleLaw μ n) /
        ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n :=
  by rfl

/-- Quadratic expansion of the population scaling mean squared error in $s$. -/
theorem populationScaleMSE_eq_quadratic {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n))
    (hF_sq : Integrable (fun x ↦ (F (sampleAvg x)) ^ 2) (sampleLaw μ n))
    (s : ℝ) :
    populationScaleMSE F μ n s =
      s ^ 2 * (∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n) -
        2 * s * F (xStar μ) * (∫ x, F (sampleAvg x) ∂sampleLaw μ n) +
        F (xStar μ) ^ 2 := by
  have h1 : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ s ^ 2 * (F (sampleAvg x)) ^ 2)
      (sampleLaw μ n) :=
    hF_sq.const_mul (s ^ 2)
  have h2 : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ 2 * s * F (xStar μ) * F (sampleAvg x))
      (sampleLaw μ n) :=
    hF_int.const_mul (2 * s * F (xStar μ))
  have h12 : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        s ^ 2 * (F (sampleAvg x)) ^ 2 - 2 * s * F (xStar μ) * F (sampleAvg x))
      (sampleLaw μ n) :=
    h1.sub h2
  have h3 : Integrable
      (fun _ : Fin n → EuclideanSpace ℝ (Fin d) ↦ F (xStar μ) ^ 2)
      (sampleLaw μ n) :=
    integrable_const (F (xStar μ) ^ 2)
  have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (s * F (sampleAvg x) - F (xStar μ)) ^ 2) =
      fun x ↦ (s ^ 2 * (F (sampleAvg x)) ^ 2 - 2 * s * F (xStar μ) * F (sampleAvg x)) +
        F (xStar μ) ^ 2 := by
    funext x
    ring
  rw [populationScaleMSE_def, hexp, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The ideal scaling factor `idealScaleS` minimizes `populationScaleMSE` over all
$s \in \mathbb{R}$ whenever $\mathbb{E}[F(\bar{\mathbf{x}})^2] > 0$. -/
theorem populationScaleMSE_minimal {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hF_int : Integrable (fun x ↦ F (sampleAvg x)) (sampleLaw μ n))
    (hF_sq : Integrable (fun x ↦ (F (sampleAvg x)) ^ 2) (sampleLaw μ n))
    (hpos : 0 < ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n) (s : ℝ) :
    populationScaleMSE F μ n (idealScaleS F μ n) ≤ populationScaleMSE F μ n s := by
  have hdiff : populationScaleMSE F μ n s - populationScaleMSE F μ n (idealScaleS F μ n) =
      (s - idealScaleS F μ n) ^ 2 * ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n := by
    rw [populationScaleMSE_eq_quadratic F μ hF_int hF_sq s,
      populationScaleMSE_eq_quadratic F μ hF_int hF_sq (idealScaleS F μ n), idealScaleS_def]
    have hne : ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  have hnonneg : 0 ≤ (s - idealScaleS F μ n) ^ 2 * ∫ x, (F (sampleAvg x)) ^ 2 ∂sampleLaw μ n :=
    mul_nonneg (sq_nonneg _) hpos.le
  linarith

/-- The empirical bootstrap scaling debiasing factor
$\hat{s} = \frac{F(\bar{\mathbf{x}}) \sum_{r=1}^K F(\tilde{\mathbf{x}}_r)}
{\sum_{r=1}^K F(\tilde{\mathbf{x}}_r)^2}$. -/
noncomputable def empiricalScaleS {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  (F (sampleAvg x) * ∑ r : Fin K, F (bootstrapMean x (k r))) /
    ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2

/-- Defining formula for `empiricalScaleS`. -/
lemma empiricalScaleS_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    empiricalScaleS F x k =
      (F (sampleAvg x) * ∑ r : Fin K, F (bootstrapMean x (k r))) /
        ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 :=
  by rfl

/-- For $K \ge 1$, the ratio of $\frac{1}{K}$-averaged bootstrap moments coincides with
`empiricalScaleS`. -/
theorem empiricalScaleS_eq_div_mean {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k : Fin K → Fin n → Fin n) :
    (F (sampleAvg x) * ((K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)))) /
        ((K : ℝ)⁻¹ * ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2) =
      empiricalScaleS F x k := by
  have hK0 : (K : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [empiricalScaleS_def, ← mul_left_comm (K : ℝ)⁻¹, mul_div_mul_left _ _ hK0]

/-- The scaling-debiased estimator $\hat{s} F(\bar{\mathbf{x}})$. -/
noncomputable def scaleDebiasedEstimate {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  empiricalScaleS F x k * F (sampleAvg x)

/-- Defining formula for `scaleDebiasedEstimate`. -/
lemma scaleDebiasedEstimate_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scaleDebiasedEstimate F x k = empiricalScaleS F x k * F (sampleAvg x) :=
  by rfl

/-! ### Section 3: Debiasing Estimators for Functionals of Probability Distributions -/

/-- Empirical bootstrap shifting debiasing quantity
$\hat{c} = F[\bar{p}] - \frac{1}{K} \sum_{r=1}^K F[\tilde{p}_r]$ for a real-valued functional
$F : \mathcal{P}(\Omega) \to \mathbb{R}$ on probability measures, where
$\bar{p} = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ and
$\tilde{p}_r = \frac{1}{n} \sum_{j=1}^n \delta_{x_{k_{r,j}}}$. -/
noncomputable def functionalEmpiricalShiftC {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    [Nonempty (Fin n)] (F : ProbabilityMeasure Ω → ℝ) (x : Fin n → Ω)
    (k : Fin K → Fin n → Fin n) : ℝ :=
  F (TauCeti.Probability.empiricalMeasureOfFintype x) -
    (K : ℝ)⁻¹ * ∑ r : Fin K, F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r))

/-- Defining formula for `functionalEmpiricalShiftC`. -/
lemma functionalEmpiricalShiftC_def {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    [Nonempty (Fin n)] (F : ProbabilityMeasure Ω → ℝ) (x : Fin n → Ω)
    (k : Fin K → Fin n → Fin n) :
    functionalEmpiricalShiftC F x k =
      F (TauCeti.Probability.empiricalMeasureOfFintype x) -
        (K : ℝ)⁻¹ * ∑ r : Fin K, F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r)) :=
  by rfl

/-- Empirical bootstrap scaling debiasing factor
$\hat{s} = \frac{F[\bar{p}] \sum_{r=1}^K F[\tilde{p}_r]}{\sum_{r=1}^K F[\tilde{p}_r]^2}$ for a
real-valued functional $F : \mathcal{P}(\Omega) \to \mathbb{R}$ on probability measures. -/
noncomputable def functionalEmpiricalScaleS {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    [Nonempty (Fin n)] (F : ProbabilityMeasure Ω → ℝ) (x : Fin n → Ω)
    (k : Fin K → Fin n → Fin n) : ℝ :=
  (F (TauCeti.Probability.empiricalMeasureOfFintype x) *
      ∑ r : Fin K, F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r))) /
    ∑ r : Fin K, (F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r))) ^ 2

/-- Defining formula for `functionalEmpiricalScaleS`. -/
lemma functionalEmpiricalScaleS_def {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    [Nonempty (Fin n)] (F : ProbabilityMeasure Ω → ℝ) (x : Fin n → Ω)
    (k : Fin K → Fin n → Fin n) :
    functionalEmpiricalScaleS F x k =
      (F (TauCeti.Probability.empiricalMeasureOfFintype x) *
          ∑ r : Fin K, F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r))) /
        ∑ r : Fin K, (F (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ k r))) ^ 2 :=
  by rfl

end Papers.arxiv_2208_07996
