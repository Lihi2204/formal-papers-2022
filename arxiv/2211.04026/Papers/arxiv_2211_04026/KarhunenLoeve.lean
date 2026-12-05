module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihang Xu, Qifeng Liao, Jinglai Li,
   "Domain-decomposed Bayesian inversion based on local Karhunen-Lo\`{e}ve expansions",
   arXiv:2211.04026v1, https://arxiv.org/abs/2211.04026. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Measure.Real

/-!
# Karhunen–Loève Expansion and Non-Overlapping Domain Decomposition

This module formalizes the mathematical setup for truncated Karhunen–Loève (KL) expansions
and non-overlapping domain decompositions from Xu, Liao, and Li (`arXiv:2211.04026v1`, Sections
2.2 and 3.1–3.2), working over a general measurable space `(X, μ)` and measurable domain
`D : Set X` under standard Lean axioms.

## Main definitions and results

* `IsCovEigenpair`, `mercerTruncatedCov`, `isCovarianceKernel_mercerTruncatedCov`,
  `isCovEigenpair_mercerTruncatedCov`, `integral_diag_mercerTruncatedCov`:
  Fredholm covariance eigenpairs, finite-rank Mercer kernels, positive semidefiniteness,
  eigenpair verification, and the Mercer trace identity.
* `centralizedKL`, `truncatedKL`, `centralizedKLLp`, `truncatedKLLp`, `globalKLSpan`,
  `klCoord_eq_inv_sqrt_mul_inner`, `klCoord_eq_inv_sqrt_mul_integral`:
  Pointwise and `L²(D)` truncated KL expansions, the global KL mode span, and coordinate
  recovery from orthonormal eigenfunctions.
* `varianceCaptureRatio`, `varianceCaptureRatio_nonneg`, `varianceCaptureRatio_mono`:
  Variance capture ratio and its monotonicity with respect to retained modes.
* `IsDomainDecomp`, `interfaceSet`, `neighborSet`, `interfaceIndexSet`, `zeroExtend`,
  `zeroExtendLp`, `integral_zeroExtend_mul`, `inner_zeroExtendLp_eq_integral`,
  `sum_zeroExtend_ae_eq`, `sum_zeroExtendLp_eq`:
  Non-overlapping domain decomposition, topological interfaces and neighbors, zero-extension
  into `L²(D)`, inner-product localization, and decomposition of global `L²(D)` functions.
-/

public section

namespace Papers.arxiv_2211_04026

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section PrivateHelpers

private theorem integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) ν := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) ν :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, Integrable (f i) ν := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) ν :=
      integrable_finset_sum_fun s hf_s
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int, ih hf_s]

private theorem memLp_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hzero : (fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : X → ℝ) := by
      ext x
      simp
    rw [hzero]
    exact MemLp.zero
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 ν := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem coeFn_finset_sum_lp {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) (f : ι → Lp ℝ 2 ν) :
    (⇑(∑ i ∈ s, f i) : X → ℝ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

end PrivateHelpers

section CovarianceEigenpairs

variable {X : Type*}

/-- `L²` inner product of two square-integrable real functions on `D` equals the integral of
their pointwise product over `D`. -/
theorem inner_toLp_eq_integral [MeasurableSpace X] {μ : Measure X} {D : Set X} {f g : X → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) (hg : MemLp g 2 (μ.restrict D)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in D, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- An eigenvalue–eigenfunction pair `(lam, ψ)` for a covariance kernel `C` on `D` with respect
to a measure `μ`, satisfying `∫ x in D, C x y * ψ x ∂μ = lam * ψ y` for all `y ∈ D`. -/
def IsCovEigenpair [MeasurableSpace X] (μ : Measure X) (D : Set X) (C : X → X → ℝ)
    (lam : ℝ) (ψ : X → ℝ) : Prop :=
  ∀ y ∈ D, ∫ x in D, C x y * ψ x ∂μ = lam * ψ y

theorem isCovEigenpair_def [MeasurableSpace X] (μ : Measure X) (D : Set X) (C : X → X → ℝ)
    (lam : ℝ) (ψ : X → ℝ) :
    IsCovEigenpair μ D C lam ψ = ∀ y ∈ D, ∫ x in D, C x y * ψ x ∂μ = lam * ψ y := by
  rfl

theorem isCovEigenpair_iff [MeasurableSpace X] {μ : Measure X} {D : Set X} {C : X → X → ℝ}
    {lam : ℝ} {ψ : X → ℝ} :
    IsCovEigenpair μ D C lam ψ ↔ ∀ y ∈ D, ∫ x in D, C x y * ψ x ∂μ = lam * ψ y := by
  rfl

/-- Finite-rank Mercer covariance kernel formed from `d` eigenvalues `lam` and functions `ψ`. -/
def mercerTruncatedCov {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ) (x y : X) : ℝ :=
  ∑ r : Fin d, lam r * ψ r x * ψ r y

theorem mercerTruncatedCov_def {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ) :
    mercerTruncatedCov lam ψ = fun x y ↦ ∑ r : Fin d, lam r * ψ r x * ψ r y := by
  rfl

@[simp]
theorem mercerTruncatedCov_apply {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ) (x y : X) :
    mercerTruncatedCov lam ψ x y = ∑ r : Fin d, lam r * ψ r x * ψ r y := by
  rfl

/-- The finite-rank Mercer covariance kernel is symmetric. -/
theorem mercerTruncatedCov_symm {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ) (x y : X) :
    mercerTruncatedCov lam ψ x y = mercerTruncatedCov lam ψ y x := by
  simp only [mercerTruncatedCov_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private theorem isCovarianceKernel_finset_sum {ι : Type*} (s : Finset ι)
    (lam : ι → ℝ) (hlam : ∀ r ∈ s, 0 ≤ lam r) (ψ : ι → X → ℝ) :
    IsCovarianceKernel (fun x y ↦ ∑ r ∈ s, lam r * ψ r x * ψ r y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using (isCovarianceKernel_zero (T := X))
  | @insert a s ha ih =>
    have hhead : IsCovarianceKernel (fun x y ↦ lam a * ψ a x * ψ a y) := by
      have h1 : IsCovarianceKernel (fun x y ↦ lam a * ⟪ψ a x, ψ a y⟫_ℝ) :=
        (isCovarianceKernel_inner (φ := fun x ↦ ψ a x)).smul (hlam a (Finset.mem_insert_self a s))
      have heq : (fun x y ↦ lam a * ⟪ψ a x, ψ a y⟫_ℝ) =
          fun x y ↦ lam a * ψ a x * ψ a y := by
        ext x y
        rw [RCLike.inner_apply, conj_trivial]
        ring
      rwa [← heq]
    have htail : IsCovarianceKernel (fun x y ↦ ∑ r ∈ s, lam r * ψ r x * ψ r y) :=
      ih fun r hr ↦ hlam r (Finset.mem_insert_of_mem hr)
    have hsum : (fun x y ↦ ∑ r ∈ insert a s, lam r * ψ r x * ψ r y) =
        fun x y ↦ lam a * ψ a x * ψ a y + ∑ r ∈ s, lam r * ψ r x * ψ r y := by
      ext x y
      exact Finset.sum_insert ha
    rw [hsum]
    exact hhead.add htail

/-- A finite-rank Mercer kernel with nonnegative eigenvalues is a valid covariance kernel. -/
theorem isCovarianceKernel_mercerTruncatedCov {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (ψ : Fin d → X → ℝ) :
    IsCovarianceKernel (mercerTruncatedCov lam ψ) := by
  rw [mercerTruncatedCov_def]
  exact isCovarianceKernel_finset_sum Finset.univ lam (fun r _ ↦ hlam r) ψ

/-- Every mode `(lam r, ψ r)` of a finite-rank Mercer covariance kernel with `L²(D)`-orthonormal
modes satisfies the covariance eigenpair integral equation on `D`. -/
theorem isCovEigenpair_mercerTruncatedCov [MeasurableSpace X] {d : ℕ} {μ : Measure X}
    {D : Set X} (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ_mem : ∀ r, MemLp (ψ r) 2 (μ.restrict D))
    (hψ_orth : Orthonormal ℝ (fun r ↦ (hψ_mem r).toLp (ψ r))) (r : Fin d) :
    IsCovEigenpair μ D (mercerTruncatedCov lam ψ) (lam r) (ψ r) := by
  rw [isCovEigenpair_iff]
  intro y _
  have hrew : (fun x ↦ mercerTruncatedCov lam ψ x y * ψ r x) =
      fun x ↦ ∑ t : Fin d, (lam t * ψ t y) * (ψ t x * ψ r x) := by
    ext x
    simp only [mercerTruncatedCov_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hrew, integral_finset_sum_fun]
  · simp_rw [integral_const_mul]
    have hterm : ∀ t : Fin d,
        lam t * ψ t y * ∫ x in D, ψ t x * ψ r x ∂μ =
          if t = r then lam r * ψ r y else 0 := by
      intro t
      rw [← inner_toLp_eq_integral (hψ_mem t) (hψ_mem r), orthonormal_iff_ite.mp hψ_orth t r]
      split_ifs with htr
      · subst htr; ring
      · ring
    simp [hterm]
  · intro t _
    exact ((hψ_mem t).integrable_mul (hψ_mem r)).const_mul (lam t * ψ t y)

/-- Mercer trace identity for a finite-rank Mercer kernel with `L²(D)`-orthonormal modes:
`∫ x in D, C(x, x) ∂μ = ∑ r, lam r`. -/
theorem integral_diag_mercerTruncatedCov [MeasurableSpace X] {d : ℕ} {μ : Measure X}
    {D : Set X} (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ_mem : ∀ r, MemLp (ψ r) 2 (μ.restrict D))
    (hψ_orth : Orthonormal ℝ (fun r ↦ (hψ_mem r).toLp (ψ r))) :
    ∫ x in D, mercerTruncatedCov lam ψ x x ∂μ = ∑ r : Fin d, lam r := by
  have hrew : (fun x ↦ mercerTruncatedCov lam ψ x x) =
      fun x ↦ ∑ r : Fin d, lam r * (ψ r x * ψ r x) := by
    ext x
    simp only [mercerTruncatedCov_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hrew, integral_finset_sum_fun]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, ← inner_toLp_eq_integral (hψ_mem r) (hψ_mem r),
      orthonormal_iff_ite.mp hψ_orth r r]
    simp
  · intro r _
    exact ((hψ_mem r).integrable_mul (hψ_mem r)).const_mul (lam r)

end CovarianceEigenpairs

section TruncatedKL

variable {X : Type*}

/-- Pointwise centralized truncated Karhunen–Loève expansion
`∑ r, √(lam r) * ψ r x * ξ r`. -/
noncomputable def centralizedKL {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) (x : X) : ℝ :=
  ∑ r : Fin d, Real.sqrt (lam r) * ψ r x * ξ r

theorem centralizedKL_def {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ) (ξ : Fin d → ℝ) :
    centralizedKL lam ψ ξ = fun x ↦ ∑ r : Fin d, Real.sqrt (lam r) * ψ r x * ξ r := by
  rfl

@[simp]
theorem centralizedKL_apply {d : ℕ} (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) (x : X) :
    centralizedKL lam ψ ξ x = ∑ r : Fin d, Real.sqrt (lam r) * ψ r x * ξ r := by
  rfl

/-- Pointwise truncated Karhunen–Loève expansion `a₀ x + ∑ r, √(lam r) * ψ r x * ξ r`. -/
noncomputable def truncatedKL {d : ℕ} (a₀ : X → ℝ) (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) (x : X) : ℝ :=
  a₀ x + centralizedKL lam ψ ξ x

theorem truncatedKL_def {d : ℕ} (a₀ : X → ℝ) (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) :
    truncatedKL a₀ lam ψ ξ = fun x ↦ a₀ x + centralizedKL lam ψ ξ x := by
  rfl

@[simp]
theorem truncatedKL_apply {d : ℕ} (a₀ : X → ℝ) (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) (x : X) :
    truncatedKL a₀ lam ψ ξ x = a₀ x + centralizedKL lam ψ ξ x := by
  rfl

/-- Subtracting the mean `a₀ x` from `truncatedKL` recovers `centralizedKL`. -/
theorem truncatedKL_sub_mean {d : ℕ} (a₀ : X → ℝ) (lam : Fin d → ℝ) (ψ : Fin d → X → ℝ)
    (ξ : Fin d → ℝ) (x : X) :
    truncatedKL a₀ lam ψ ξ x - a₀ x = centralizedKL lam ψ ξ x := by
  rw [truncatedKL_apply, add_sub_cancel_left]

/-- Centralized truncated Karhunen–Loève expansion as an element of `L²(D)`. -/
noncomputable def centralizedKLLp [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (lam : Fin d → ℝ) (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    Lp ℝ 2 (μ.restrict D) :=
  ∑ r : Fin d, (Real.sqrt (lam r) * ξ r) • ψLp r

theorem centralizedKLLp_def [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (lam : Fin d → ℝ) (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    centralizedKLLp lam ψLp ξ = ∑ r : Fin d, (Real.sqrt (lam r) * ξ r) • ψLp r := by
  rfl

/-- Truncated Karhunen–Loève expansion as an element of `L²(D)`. -/
noncomputable def truncatedKLLp [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (a₀Lp : Lp ℝ 2 (μ.restrict D)) (lam : Fin d → ℝ)
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    Lp ℝ 2 (μ.restrict D) :=
  a₀Lp + centralizedKLLp lam ψLp ξ

theorem truncatedKLLp_def [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (a₀Lp : Lp ℝ 2 (μ.restrict D)) (lam : Fin d → ℝ)
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    truncatedKLLp a₀Lp lam ψLp ξ = a₀Lp + centralizedKLLp lam ψLp ξ := by
  rfl

/-- Linear span in `L²(D)` generated by the retained global KL eigenfunctions. -/
noncomputable def globalKLSpan [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) :
    Submodule ℝ (Lp ℝ 2 (μ.restrict D)) :=
  Submodule.span ℝ (Set.range ψLp)

theorem globalKLSpan_def [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) :
    globalKLSpan ψLp = Submodule.span ℝ (Set.range ψLp) := by
  rfl

/-- The centralized truncated KL expansion is square-integrable on `D` when each eigenfunction
is in `L²(D)`. -/
theorem memLp_centralizedKL [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ : ∀ r, MemLp (ψ r) 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    MemLp (centralizedKL lam ψ ξ) 2 (μ.restrict D) := by
  have hrew : centralizedKL lam ψ ξ =
      fun x ↦ ∑ r : Fin d, (Real.sqrt (lam r) * ξ r) • ψ r x := by
    ext x
    simp only [centralizedKL_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hrew]
  exact memLp_finset_sum_fun Finset.univ fun r _ ↦ (hψ r).const_smul (Real.sqrt (lam r) * ξ r)

/-- The `L²(D)` equivalence class of `centralizedKL` equals `centralizedKLLp`. -/
theorem toLp_centralizedKL_eq [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ : ∀ r, MemLp (ψ r) 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    (memLp_centralizedKL lam hψ ξ).toLp (centralizedKL lam ψ ξ) =
      centralizedKLLp lam (fun r ↦ (hψ r).toLp (ψ r)) ξ := by
  rw [centralizedKLLp_def]
  apply Lp.ext
  have hterms : ∀ᵐ x ∂(μ.restrict D), ∀ r : Fin d,
      ((Real.sqrt (lam r) * ξ r) • (hψ r).toLp (ψ r)) x =
        Real.sqrt (lam r) * ψ r x * ξ r := by
    rw [ae_all_iff]
    intro r
    filter_upwards [Lp.coeFn_smul (Real.sqrt (lam r) * ξ r) ((hψ r).toLp (ψ r)),
      (hψ r).coeFn_toLp] with x hsmul hψx
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, hψx]
    ring
  filter_upwards [(memLp_centralizedKL lam hψ ξ).coeFn_toLp,
    coeFn_finset_sum_lp Finset.univ (fun r ↦ (Real.sqrt (lam r) * ξ r) • (hψ r).toLp (ψ r)),
    hterms] with x hL hR ht
  rw [hL, hR, centralizedKL_apply]
  refine Finset.sum_congr rfl fun r _ ↦ (ht r).symm

/-- The truncated KL expansion is square-integrable on `D` when the mean and all eigenfunctions
are in `L²(D)`. -/
theorem memLp_truncatedKL [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ : ∀ r, MemLp (ψ r) 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    MemLp (truncatedKL a₀ lam ψ ξ) 2 (μ.restrict D) := by
  rw [truncatedKL_def]
  exact ha₀.add (memLp_centralizedKL lam hψ ξ)

/-- The `L²(D)` equivalence class of `truncatedKL` equals `truncatedKLLp`. -/
theorem toLp_truncatedKL_eq [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lam : Fin d → ℝ) {ψ : Fin d → X → ℝ}
    (hψ : ∀ r, MemLp (ψ r) 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    (memLp_truncatedKL ha₀ lam hψ ξ).toLp (truncatedKL a₀ lam ψ ξ) =
      truncatedKLLp (ha₀.toLp a₀) lam (fun r ↦ (hψ r).toLp (ψ r)) ξ := by
  rw [truncatedKLLp_def, ← toLp_centralizedKL_eq lam hψ ξ]
  apply Lp.ext
  filter_upwards [(memLp_truncatedKL ha₀ lam hψ ξ).coeFn_toLp,
    Lp.coeFn_add (ha₀.toLp a₀) ((memLp_centralizedKL lam hψ ξ).toLp (centralizedKL lam ψ ξ)),
    ha₀.coeFn_toLp, (memLp_centralizedKL lam hψ ξ).coeFn_toLp] with x hL hadd ha hc
  rw [hL, hadd, Pi.add_apply, ha, hc, truncatedKL_apply]

/-- Every centralized truncated KL expansion belongs to `globalKLSpan ψLp`. -/
theorem centralizedKLLp_mem_globalKLSpan [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (lam : Fin d → ℝ) (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    centralizedKLLp lam ψLp ξ ∈ globalKLSpan ψLp := by
  rw [centralizedKLLp_def, globalKLSpan_def]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))

/-- Subtracting the mean `a₀Lp` from `truncatedKLLp` recovers `centralizedKLLp`. -/
theorem truncatedKLLp_sub_mean_eq [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (a₀Lp : Lp ℝ 2 (μ.restrict D)) (lam : Fin d → ℝ)
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) (ξ : Fin d → ℝ) :
    truncatedKLLp a₀Lp lam ψLp ξ - a₀Lp = centralizedKLLp lam ψLp ξ := by
  rw [truncatedKLLp_def, add_sub_cancel_left]

/-- Coordinate recovery in `L²(D)`: for orthonormal eigenfunctions and positive eigenvalue
`lam r`, the `r`-th KL coordinate is `(√(lam r))⁻¹ * ⟪centralizedKLLp lam ψLp ξ, ψLp r⟫_ℝ`. -/
theorem klCoord_eq_inv_sqrt_mul_inner [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    {lam : Fin d → ℝ} {ψLp : Fin d → Lp ℝ 2 (μ.restrict D)}
    (hψ_orth : Orthonormal ℝ ψLp) (ξ : Fin d → ℝ) {r : Fin d} (hlam : 0 < lam r) :
    (Real.sqrt (lam r))⁻¹ * ⟪centralizedKLLp lam ψLp ξ, ψLp r⟫_ℝ = ξ r := by
  rw [centralizedKLLp_def, sum_inner]
  have hterm : ∀ t : Fin d,
      ⟪(Real.sqrt (lam t) * ξ t) • ψLp t, ψLp r⟫_ℝ =
        if t = r then Real.sqrt (lam r) * ξ r else 0 := by
    intro t
    rw [real_inner_smul_left, orthonormal_iff_ite.mp hψ_orth t r]
    split_ifs with htr
    · subst htr; ring
    · ring
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hlam).ne' (ξ r)

/-- Integral form of KL coordinate recovery on `D`: for orthonormal `L²(D)` eigenfunctions and
positive eigenvalue `lam r`, `(√(lam r))⁻¹ * ∫ x in D, (a(x, ξ) - a₀(x)) * ψ r x ∂μ = ξ r`. -/
theorem klCoord_eq_inv_sqrt_mul_integral [MeasurableSpace X] {d : ℕ} {μ : Measure X} {D : Set X}
    (a₀ : X → ℝ) {lam : Fin d → ℝ} {ψ : Fin d → X → ℝ}
    (hψ_mem : ∀ t, MemLp (ψ t) 2 (μ.restrict D))
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψ_mem t).toLp (ψ t)))
    (ξ : Fin d → ℝ) {r : Fin d} (hlam : 0 < lam r) :
    (Real.sqrt (lam r))⁻¹ *
      ∫ x in D, (truncatedKL a₀ lam ψ ξ x - a₀ x) * ψ r x ∂μ = ξ r := by
  simp_rw [truncatedKL_sub_mean]
  rw [← inner_toLp_eq_integral (memLp_centralizedKL lam hψ_mem ξ) (hψ_mem r),
    toLp_centralizedKL_eq lam hψ_mem ξ]
  exact klCoord_eq_inv_sqrt_mul_inner hψ_orth ξ hlam

end TruncatedKL

section VarianceCapture

variable {X : Type*} [MeasurableSpace X]

/-- Fraction of total variance `|D| * σ²` captured by the first `d` KL eigenvalues. -/
noncomputable def varianceCaptureRatio {d : ℕ} (μ : Measure X) (D : Set X) (σ : ℝ)
    (lam : Fin d → ℝ) : ℝ :=
  (∑ r : Fin d, lam r) / (μ.real D * σ ^ 2)

theorem varianceCaptureRatio_def {d : ℕ} (μ : Measure X) (D : Set X) (σ : ℝ)
    (lam : Fin d → ℝ) :
    varianceCaptureRatio μ D σ lam = (∑ r : Fin d, lam r) / (μ.real D * σ ^ 2) := by
  rfl

/-- The variance capture ratio is nonnegative whenever all retained eigenvalues are
nonnegative. -/
theorem varianceCaptureRatio_nonneg {d : ℕ} (μ : Measure X) (D : Set X) (σ : ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    0 ≤ varianceCaptureRatio μ D σ lam := by
  rw [varianceCaptureRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun r _ ↦ hlam r)
    (mul_nonneg measureReal_nonneg (sq_nonneg σ))

/-- Retaining additional nonnegative KL modes does not decrease the variance capture ratio. -/
theorem varianceCaptureRatio_mono {d₁ d₂ : ℕ} (μ : Measure X) (D : Set X) (σ : ℝ)
    {lam : ℕ → ℝ} (hd : d₁ ≤ d₂) (hlam : ∀ r < d₂, 0 ≤ lam r) :
    varianceCaptureRatio μ D σ (fun r : Fin d₁ ↦ lam r) ≤
      varianceCaptureRatio μ D σ (fun r : Fin d₂ ↦ lam r) := by
  rw [varianceCaptureRatio_def, varianceCaptureRatio_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg measureReal_nonneg (sq_nonneg σ))
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) ?_
  intro r hr _
  exact hlam r (Finset.mem_range.mp hr)

end VarianceCapture

section DomainDecomposition

variable {X : Type*}

/-- Non-overlapping measurable domain decomposition of `D` into `M` subdomains `sub i` whose
pairwise intersections and uncovered remainder in `D` are `μ`-null. -/
def IsDomainDecomp [MeasurableSpace X] {M : ℕ} (μ : Measure X) (D : Set X)
    (sub : Fin M → Set X) : Prop :=
  (∀ i, MeasurableSet (sub i)) ∧
  (∀ i, sub i ⊆ D) ∧
  Pairwise (fun i j ↦ μ (sub i ∩ sub j) = 0) ∧
  μ (D \ ⋃ i, sub i) = 0

theorem isDomainDecomp_def [MeasurableSpace X] {M : ℕ} (μ : Measure X) (D : Set X)
    (sub : Fin M → Set X) :
    IsDomainDecomp μ D sub =
      ((∀ i, MeasurableSet (sub i)) ∧
       (∀ i, sub i ⊆ D) ∧
       Pairwise (fun i j ↦ μ (sub i ∩ sub j) = 0) ∧
       μ (D \ ⋃ i, sub i) = 0) := by
  rfl

theorem isDomainDecomp_iff [MeasurableSpace X] {M : ℕ} {μ : Measure X} {D : Set X}
    {sub : Fin M → Set X} :
    IsDomainDecomp μ D sub ↔
      (∀ i, MeasurableSet (sub i)) ∧
      (∀ i, sub i ⊆ D) ∧
      Pairwise (fun i j ↦ μ (sub i ∩ sub j) = 0) ∧
      μ (D \ ⋃ i, sub i) = 0 := by
  rfl

namespace IsDomainDecomp

variable [MeasurableSpace X] {M : ℕ} {μ : Measure X} {D : Set X} {sub : Fin M → Set X}

theorem measurableSet (h : IsDomainDecomp μ D sub) (i : Fin M) : MeasurableSet (sub i) := by
  exact (isDomainDecomp_iff.mp h).1 i

theorem subset (h : IsDomainDecomp μ D sub) (i : Fin M) : sub i ⊆ D := by
  exact (isDomainDecomp_iff.mp h).2.1 i

theorem pairwise_ae_disjoint (h : IsDomainDecomp μ D sub) :
    Pairwise (fun i j ↦ μ (sub i ∩ sub j) = 0) := by
  exact (isDomainDecomp_iff.mp h).2.2.1

theorem measure_diff_iUnion_eq_zero (h : IsDomainDecomp μ D sub) :
    μ (D \ ⋃ i, sub i) = 0 := by
  exact (isDomainDecomp_iff.mp h).2.2.2

end IsDomainDecomp

/-- Interface `τ^{(i, j)} = ∂D^{(i)} ∩ ∂D^{(j)}` between subdomains `i` and `j`. -/
def interfaceSet [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) (i j : Fin M) : Set X :=
  frontier (sub i) ∩ frontier (sub j)

theorem interfaceSet_def [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) (i j : Fin M) :
    interfaceSet sub i j = frontier (sub i) ∩ frontier (sub j) := by
  rfl

@[simp]
theorem mem_interfaceSet [TopologicalSpace X] {M : ℕ} {sub : Fin M → Set X}
    {i j : Fin M} {x : X} :
    x ∈ interfaceSet sub i j ↔ x ∈ frontier (sub i) ∧ x ∈ frontier (sub j) := by
  rfl

theorem interfaceSet_symm [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) (i j : Fin M) :
    interfaceSet sub i j = interfaceSet sub j i := by
  rw [interfaceSet_def, interfaceSet_def]
  exact Set.inter_comm (frontier (sub i)) (frontier (sub j))

/-- Set of neighboring subdomain indices `N^{(i)} = {j ≠ i | ∂D^{(i)} ∩ ∂D^{(j)} ≠ ∅}`. -/
def neighborSet [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) (i : Fin M) : Set (Fin M) :=
  {j | j ≠ i ∧ (interfaceSet sub i j).Nonempty}

theorem neighborSet_def [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) (i : Fin M) :
    neighborSet sub i = {j | j ≠ i ∧ (interfaceSet sub i j).Nonempty} := by
  rfl

@[simp]
theorem mem_neighborSet [TopologicalSpace X] {M : ℕ} {sub : Fin M → Set X}
    {i j : Fin M} :
    j ∈ neighborSet sub i ↔ j ≠ i ∧ (interfaceSet sub i j).Nonempty := by
  rfl

theorem mem_neighborSet_symm [TopologicalSpace X] {M : ℕ} {sub : Fin M → Set X}
    {i j : Fin M} :
    j ∈ neighborSet sub i ↔ i ∈ neighborSet sub j := by
  simp only [mem_neighborSet, ne_comm, interfaceSet_symm sub i j]

/-- Set of all ordered interface index pairs `{(i, j) | j ∈ N^{(i)}}`. -/
def interfaceIndexSet [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) :
    Set (Fin M × Fin M) :=
  {p | p.2 ∈ neighborSet sub p.1}

theorem interfaceIndexSet_def [TopologicalSpace X] {M : ℕ} (sub : Fin M → Set X) :
    interfaceIndexSet sub = {p | p.2 ∈ neighborSet sub p.1} := by
  rfl

@[simp]
theorem mem_interfaceIndexSet [TopologicalSpace X] {M : ℕ} {sub : Fin M → Set X}
    {p : Fin M × Fin M} :
    p ∈ interfaceIndexSet sub ↔ p.2 ∈ neighborSet sub p.1 := by
  rfl

/-- Zero-extension of a function `f` outside a subset `S`. -/
noncomputable def zeroExtend (S : Set X) (f : X → ℝ) : X → ℝ :=
  S.indicator f

theorem zeroExtend_def (S : Set X) (f : X → ℝ) :
    zeroExtend S f = S.indicator f := by
  rfl

@[simp]
theorem zeroExtend_apply (S : Set X) (f : X → ℝ) (x : X) :
    zeroExtend S f x = S.indicator f x := by
  rfl

theorem zeroExtend_of_mem {S : Set X} {f : X → ℝ} {x : X} (hx : x ∈ S) :
    zeroExtend S f x = f x := by
  rw [zeroExtend_apply]
  exact Set.indicator_of_mem hx f

theorem zeroExtend_of_notMem {S : Set X} {f : X → ℝ} {x : X} (hx : x ∉ S) :
    zeroExtend S f x = 0 := by
  rw [zeroExtend_apply]
  exact Set.indicator_of_notMem hx f

/-- Zero-extension of an `L²(S)` function to `D ⊇ S` belongs to `L²(D)`. -/
theorem memLp_zeroExtend [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) {f : X → ℝ} (hf : MemLp f 2 (μ.restrict S)) :
    MemLp (zeroExtend S f) 2 (μ.restrict D) := by
  rw [zeroExtend_def, memLp_indicator_iff_restrict hS.nullMeasurableSet,
    Measure.restrict_restrict hS, Set.inter_eq_left.mpr hSD]
  exact hf

/-- Zero-extension of an `L²(S)` function as an element of `L²(D)`. -/
noncomputable def zeroExtendLp [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) (f : X → ℝ) (hf : MemLp f 2 (μ.restrict S)) :
    Lp ℝ 2 (μ.restrict D) :=
  (memLp_zeroExtend hS hSD hf).toLp (zeroExtend S f)

theorem zeroExtendLp_def [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) (f : X → ℝ) (hf : MemLp f 2 (μ.restrict S)) :
    zeroExtendLp hS hSD f hf = (memLp_zeroExtend hS hSD hf).toLp (zeroExtend S f) := by
  rfl

/-- Integrating `zeroExtend S f * g` over `D ⊇ S` reduces to integrating `f * g` over `S`. -/
theorem integral_zeroExtend_mul [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) (f g : X → ℝ) :
    ∫ x in D, zeroExtend S f x * g x ∂μ = ∫ x in S, f x * g x ∂μ := by
  have hmul : (fun x ↦ zeroExtend S f x * g x) = S.indicator (fun x ↦ f x * g x) := by
    ext x
    rw [zeroExtend_apply, Set.indicator_mul_left]
  rw [hmul, integral_indicator hS, Measure.restrict_restrict hS, Set.inter_eq_left.mpr hSD]

/-- Integrating `zeroExtend S f * g` over `D ⊇ S` equals integrating it over `S`. -/
theorem integral_zeroExtend_mul_eq_setIntegral [MeasurableSpace X] {μ : Measure X}
    {D S : Set X} (hS : MeasurableSet S) (hSD : S ⊆ D) (f g : X → ℝ) :
    ∫ x in D, zeroExtend S f x * g x ∂μ = ∫ x in S, zeroExtend S f x * g x ∂μ := by
  rw [integral_zeroExtend_mul hS hSD f g]
  refine (setIntegral_congr_fun hS fun x hx ↦ ?_).symm
  rw [zeroExtend_of_mem hx]

/-- `L²(D)` inner product of `zeroExtendLp` with `g ∈ L²(D)` localizes to the integral over `S`.
-/
theorem inner_zeroExtendLp_eq_integral [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) {f g : X → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict D)) :
    ⟪zeroExtendLp hS hSD f hf, hg.toLp g⟫_ℝ = ∫ x in S, zeroExtend S f x * g x ∂μ := by
  rw [zeroExtendLp_def, inner_toLp_eq_integral (memLp_zeroExtend hS hSD hf) hg,
    integral_zeroExtend_mul_eq_setIntegral hS hSD f g]

/-- `L²(D)` inner product of `zeroExtendLp` with `g ∈ L²(D)` equals `∫ x in S, f x * g x ∂μ`. -/
theorem inner_zeroExtendLp_eq_setIntegral [MeasurableSpace X] {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) {f g : X → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict D)) :
    ⟪zeroExtendLp hS hSD f hf, hg.toLp g⟫_ℝ = ∫ x in S, f x * g x ∂μ := by
  rw [zeroExtendLp_def, inner_toLp_eq_integral (memLp_zeroExtend hS hSD hf) hg,
    integral_zeroExtend_mul hS hSD f g]

/-- Zero-extensions supported on subdomains with `μ`-null intersection are orthogonal in
`L²(D)`. -/
theorem inner_zeroExtendLp_disjoint [MeasurableSpace X] {μ : Measure X} {D S₁ S₂ : Set X}
    (hS₁ : MeasurableSet S₁) (hS₁D : S₁ ⊆ D) (hS₂ : MeasurableSet S₂) (hS₂D : S₂ ⊆ D)
    (hdisj : μ (S₁ ∩ S₂) = 0) {f g : X → ℝ}
    (hf : MemLp f 2 (μ.restrict S₁)) (hg : MemLp g 2 (μ.restrict S₂)) :
    ⟪zeroExtendLp hS₁ hS₁D f hf, zeroExtendLp hS₂ hS₂D g hg⟫_ℝ = 0 := by
  rw [zeroExtendLp_def, zeroExtendLp_def,
    inner_toLp_eq_integral (memLp_zeroExtend hS₁ hS₁D hf) (memLp_zeroExtend hS₂ hS₂D hg)]
  refine integral_eq_zero_of_ae ?_
  have hnull : μ.restrict D (S₁ ∩ S₂) = 0 :=
    le_antisymm ((Measure.restrict_apply_le D (S₁ ∩ S₂)).trans hdisj.le) bot_le
  have hmem : ∀ᵐ x ∂(μ.restrict D), x ∉ S₁ ∩ S₂ := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hmem] with x hx
  by_cases hx1 : x ∈ S₁
  · have hx2 : x ∉ S₂ := fun h2 ↦ hx ⟨hx1, h2⟩
    rw [zeroExtend_of_notMem hx2, mul_zero]; rfl
  · rw [zeroExtend_of_notMem hx1, zero_mul]; rfl

/-- Under a non-overlapping domain decomposition, the sum of subdomain zero-extensions of `a₀`
agrees with `a₀` almost everywhere on `D`. -/
theorem sum_zeroExtend_ae_eq [MeasurableSpace X] {M : ℕ} {μ : Measure X} {D : Set X}
    {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub) (a₀ : X → ℝ) :
    (fun x ↦ ∑ i : Fin M, zeroExtend (sub i) a₀ x) =ᵐ[μ.restrict D] a₀ := by
  have hcover : ∀ᵐ x ∂(μ.restrict D), x ∈ ⋃ i, sub i := by
    rw [ae_iff]
    have hmeas : MeasurableSet (⋃ i, sub i)ᶜ :=
      (MeasurableSet.iUnion hdec.measurableSet).compl
    change μ.restrict D (⋃ i, sub i)ᶜ = 0
    rw [Measure.restrict_apply hmeas, Set.inter_comm]
    exact hdec.measure_diff_iUnion_eq_zero
  have hdisj : ∀ᵐ x ∂(μ.restrict D), ∀ i j : Fin M, i ≠ j → x ∉ sub i ∩ sub j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
    · have h0 : μ.restrict D (sub i ∩ sub j) = 0 :=
        le_antisymm
          ((Measure.restrict_apply_le D (sub i ∩ sub j)).trans
            (hdec.pairwise_ae_disjoint hij).le)
          bot_le
      have hnot : ∀ᵐ x ∂(μ.restrict D), x ∉ sub i ∩ sub j := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using h0
      filter_upwards [hnot] with x hx _
      exact hx
  filter_upwards [hcover, hdisj] with x hx_cov hx_disj
  rcases Set.mem_iUnion.mp hx_cov with ⟨i₀, hi₀⟩
  rw [Finset.sum_eq_single i₀]
  · exact zeroExtend_of_mem hi₀
  · intro i _ hi
    have hni : x ∉ sub i := fun hxi ↦ hx_disj i i₀ hi ⟨hxi, hi₀⟩
    exact zeroExtend_of_notMem hni
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

/-- Under a non-overlapping domain decomposition, any `a₀ ∈ L²(D)` decomposes as the sum of the
`L²(D)` zero-extensions of its subdomain restrictions. -/
theorem sum_zeroExtendLp_eq [MeasurableSpace X] {M : ℕ} {μ : Measure X} {D : Set X}
    {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub) {a₀ : X → ℝ}
    (ha₀ : MemLp a₀ 2 (μ.restrict D)) :
    ∑ i : Fin M,
      zeroExtendLp (hdec.measurableSet i) (hdec.subset i) a₀
        (ha₀.mono_measure (Measure.restrict_mono (hdec.subset i) le_rfl)) =
      ha₀.toLp a₀ := by
  apply Lp.ext
  have hterms : ∀ᵐ x ∂(μ.restrict D), ∀ i : Fin M,
      (zeroExtendLp (hdec.measurableSet i) (hdec.subset i) a₀
        (ha₀.mono_measure (Measure.restrict_mono (hdec.subset i) le_rfl))) x =
        zeroExtend (sub i) a₀ x := by
    rw [ae_all_iff]
    intro i
    rw [zeroExtendLp_def]
    exact (memLp_zeroExtend (hdec.measurableSet i) (hdec.subset i)
      (ha₀.mono_measure (Measure.restrict_mono (hdec.subset i) le_rfl))).coeFn_toLp
  filter_upwards [coeFn_finset_sum_lp Finset.univ
      (fun i : Fin M ↦ zeroExtendLp (hdec.measurableSet i) (hdec.subset i) a₀
        (ha₀.mono_measure (Measure.restrict_mono (hdec.subset i) le_rfl))),
    hterms, sum_zeroExtend_ae_eq hdec a₀, ha₀.coeFn_toLp] with x hsum ht hae ha₀x
  rw [hsum, ha₀x, ← hae]
  exact Finset.sum_congr rfl fun i _ ↦ ht i

end DomainDecomposition

end Papers.arxiv_2211_04026
