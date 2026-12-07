module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06518.KrylovProjection

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Complex.RealDeriv

/-!
# Structure-Preserving Hermite Interpolation for Vibro-Acoustic Systems

Structure-preserving Petrov–Galerkin Hermite interpolation for general structured linear systems
and frequency-domain vibro-acoustic systems, the para-Hermitian dual characterization of the left
subspace condition, multi-shift global-basis interpolation, a complete counterexample to the
literal anti-holomorphic left derivative condition on a regular two-degree-of-freedom Case A
system, and collocated complex-symmetric single-sided order doubling with a real basis under
standard Lean axioms.

## Main declarations

* `left_subspace_hermitian_iff_paraHermitian_dual`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_left`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`,
  `analyticAt_vibroDynStiff`,
  `vibroTransfer_iteratedDeriv_eq_of_right`,
  `vibroTransfer_iteratedDeriv_eq_of_left`,
  `vibroTransfer_iteratedDeriv_eq_of_two_sided`,
  `vibroTransfer_iteratedDeriv_eq_of_paraHermitian_left`,
  `vibroTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`,
  `structuredTransfer_satisfiesHermiteInterp_of_multiShift`,
  `vibroTransfer_satisfiesHermiteInterp_of_multiShift`.
* `not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two`,
  `structuredTransfer_iteratedDeriv_eq_of_isSymm_collocated_realBasis`,
  `caseA_collocated_isSymm_realBasis_witness_fin_two`.

## Source correspondence

Formalizes Section 3.2.2 and the collocated single-sided real-basis symmetry analysis of Section 4
of Q. Aumann and S. W. R. Werner, *Structured model order reduction for vibro-acoustic problems
using interpolation and balancing methods* (`arXiv:2201.06518v1`):
* Section 3.2.2, Equations (14)–(15), and Proposition 1 (`sections/mor.tex`, lines 174–240):
  `left_subspace_hermitian_iff_paraHermitian_dual`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_left`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`,
  `analyticAt_vibroDynStiff`,
  `vibroTransfer_iteratedDeriv_eq_of_right`,
  `vibroTransfer_iteratedDeriv_eq_of_left`,
  `vibroTransfer_iteratedDeriv_eq_of_two_sided`,
  `vibroTransfer_iteratedDeriv_eq_of_paraHermitian_left`,
  `vibroTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`,
  `structuredTransfer_satisfiesHermiteInterp_of_multiShift`,
  `vibroTransfer_satisfiesHermiteInterp_of_multiShift`,
  `not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two`.
* Section 4.2 (`sections/numerics.tex`, lines 460–464; single-sided real-basis projections and
  collocated symmetric systems):
  `structuredTransfer_iteratedDeriv_eq_of_isSymm_collocated_realBasis`,
  `caseA_collocated_isSymm_realBasis_witness_fin_two`.

## Formalization Notes

* **Statement discrepancy in Proposition 1(b)–(c) (`sections/mor.tex`, lines 224–239,
  `arXiv:2201.06518v1`)**: In the Hermitian Petrov–Galerkin setting
  ($\widehat{\mathcal{K}}(s) = W^{\mathsf{H}} \mathcal{K}(s) V$), part (b) writes the left
  projection condition as
  $\mathrm{span}\big(\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}
  (\mathcal{K}^{-\mathsf{H}} \mathcal{G}^{\mathsf{H}})(\sigma)\big) \subseteq \mathrm{span}(W)$,
  adapting the bilinear transpose formula
  $\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}
  (\mathcal{K}(s)^{-\mathsf{T}}\mathcal{G}(s)^{\mathsf{T}})$
  of Beattie and Gugercin (2009, Theorem 1) by replacing $(\cdot)^{\mathsf{T}}$ with
  $(\cdot)^{\mathsf{H}}$ inside $\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}$. Because entrywise
  complex conjugation is anti-holomorphic, the map
  $s \mapsto \mathcal{K}(s)^{-\mathsf{H}} \mathcal{G}(s)^{\mathsf{H}}$ is in general not
  complex-differentiable at $\sigma$ even when $\mathcal{G}$, $\mathcal{K}^{-1}$, $\mathcal{F}$,
  and $\widehat{\mathcal{K}}^{-1}$ are complex-analytic at $\sigma$:
  `not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two` demonstrates on a regular
  two-degree-of-freedom Rayleigh-damped Case A system at $\sigma = 0$ with $W =
  \mathcal{K}(0)^{-\mathsf{H}} \mathcal{G}^{\mathsf{H}}$ and $V = [1, 0]^{\mathsf{T}}$ that all
  local analyticity and nonsingularity hypotheses hold and every column of the literal
  `iteratedDeriv` for $i \le 1$ lies in $\mathrm{span}(W)$ (where the $i = 1$ span inclusion
  relies on Lean's `deriv_zero_of_not_differentiableAt` convention, while non-differentiability is
  the core mathematical obstruction), yet first-order transfer-function derivatives disagree
  ($-17/16 \ne -5/4$). Taking the conjugate transpose outside the complex derivative,
  $\big(\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}(\mathcal{G}(s)\mathcal{K}(s)^{-1})|_{s=\sigma}
  \big)^{\mathsf{H}}$, or equivalently differentiating the para-Hermitian dual
  $z \mapsto \mathcal{K}(\bar{z})^{-\mathsf{H}} \mathcal{G}(\bar{z})^{\mathsf{H}}$ at
  $\bar{\sigma}$ (`left_subspace_hermitian_iff_paraHermitian_dual`), restores complex analyticity
  and yields parts (b) and (c) (`structuredTransfer_iteratedDeriv_eq_of_paraHermitian_left` and
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`).
-/

public section

namespace Papers.arxiv_2201_06518

open Filter Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator Topology ComplexConjugate

/-! ### 1. Structured Hermite Interpolation, Para-Hermitian Duals, and Multi-Shift Bases -/

section StructuredInterpolation

/-- **Equivalence between the outer-Hermitian left subspace condition and the para-Hermitian
dual**: when `G` and `s ↦ (K s)⁻¹` are complex-analytic at `σ`, containment of the columns of
`(iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ` in `LinearMap.range W.mulVecLin` is equivalent to
containment of the columns of
`iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ)`. -/
theorem left_subspace_hermitian_iff_paraHermitian_dual {p n r : Type*}
    [Fintype p] [Fintype n] [DecidableEq n] [Fintype r]
    {G : ℂ → Matrix p n ℂ} {K : ℂ → Matrix n n ℂ} {W : Matrix n r ℂ} {σ : ℂ}
    (hG : AnalyticAt ℂ G σ) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ) (θ : ℕ) :
    (∀ i ≤ θ, ∀ c : p,
      (fun idx ↦ ((iteratedDeriv i (fun s ↦ G s * (K s)⁻¹) σ)ᴴ) idx c) ∈
        LinearMap.range W.mulVecLin) ↔
    (∀ i ≤ θ, ∀ c : p,
      (fun idx ↦
        iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ) idx c) ∈
        LinearMap.range W.mulVecLin) := by
  constructor <;> intro h i hi c
  · simpa only [iteratedDeriv_conjTranspose_dual_eq hG hK_inv i] using h i hi c
  · simpa only [← iteratedDeriv_conjTranspose_dual_eq hG hK_inv i] using h i hi c

/-- **Para-Hermitian left subspace structured Hermite interpolation** up to order `θ` at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_paraHermitian_left {p n m r : Type*}
    [Fintype p] [Fintype n] [DecidableEq n] [Fintype m] [Fintype r] [DecidableEq r]
    {G : ℂ → Matrix p n ℂ} {K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦
        iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {i : ℕ} (hi : i ≤ θ) :
    iteratedDeriv i (structuredTransfer G K F) σ =
      iteratedDeriv i (structuredRedTransfer G K F V W) σ :=
  structuredTransfer_iteratedDeriv_eq_of_left hG hF hK_unit hK_inv hred_unit hred_inv
    ((left_subspace_hermitian_iff_paraHermitian_dual hG hK_inv θ).mpr hL) hi

/-- **Para-Hermitian two-sided structured Hermite interpolation** up to order `k + θ + 1` at
`σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided {p n m r : Type*}
    [Fintype p] [Fintype n] [DecidableEq n] [Fintype m] [Fintype r] [DecidableEq r]
    {G : ℂ → Matrix p n ℂ} {K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {k θ : ℕ}
    (hG : AnalyticAt ℂ G σ) (hF : AnalyticAt ℂ F σ)
    (hK_unit : ∀ᶠ s in 𝓝 σ, IsUnit (K s)) (hK_inv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hred_unit : ∀ᶠ s in 𝓝 σ, IsUnit (structuredRedStiff K V W s))
    (hred_inv : AnalyticAt ℂ (fun s ↦ (structuredRedStiff K V W s)⁻¹) σ)
    (hR : ∀ j ≤ k, ∀ c : m,
      (fun idx ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ idx c) ∈
        LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦
        iteratedDeriv i (fun z ↦ ((K (star z))⁻¹)ᴴ * (G (star z))ᴴ) (star σ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d ≤ k + θ + 1) :
    iteratedDeriv d (structuredTransfer G K F) σ =
      iteratedDeriv d (structuredRedTransfer G K F V W) σ :=
  structuredTransfer_iteratedDeriv_eq_of_two_sided hG hF hK_unit hK_inv hred_unit hred_inv hR
    ((left_subspace_hermitian_iff_paraHermitian_dual hG hK_inv θ).mpr hL) hd

/-- Complex analyticity of `vibroDynStiff M C K` at `σ` when `M`, `C`, and `K` are
complex-analytic at `σ`. -/
theorem analyticAt_vibroDynStiff {n : Type*} [Fintype n]
    {M C K : ℂ → Matrix n n ℂ} {σ : ℂ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ) :
    AnalyticAt ℂ (vibroDynStiff M C K) σ := by
  rw [analyticAt_iff_apply] at hM hC hK ⊢
  intro i j
  simp only [vibroDynStiff_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((analyticAt_id.pow 2).fun_mul (hM i j)).add
    (analyticAt_id.fun_mul (hC i j))).add (hK i j)

/-- **Right subspace Hermite interpolation for vibro-acoustic systems**: if `M`, `C`, `K`, and `F`
are complex-analytic at `σ`, both `vibroDynStiff M C K σ` and `Wᴴ * vibroDynStiff M C K σ * V` are
units, and the columns of the first `k` complex derivatives of `(vibroDynStiff M C K s)⁻¹ * F s`
at `σ` lie in `LinearMap.range V.mulVecLin`, then `vibroTransfer` and `vibroRedTransfer` match
derivatives up to order `k` at `σ`. -/
theorem vibroTransfer_iteratedDeriv_eq_of_right {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} (G : Matrix p n ℂ)
    {V W : Matrix n r ℂ} {σ : ℂ} {k : ℕ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ)
    (hF : AnalyticAt ℂ F σ) (hK_unit : IsUnit (vibroDynStiff M C K σ))
    (hred_unit : IsUnit (Wᴴ * vibroDynStiff M C K σ * V))
    (hR : ∀ j ≤ k, ∀ c : m,
      (fun idx ↦ iteratedDeriv j (fun s ↦ (vibroDynStiff M C K s)⁻¹ * F s) σ idx c) ∈
        LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (vibroTransfer M C K F G) σ =
      iteratedDeriv j (vibroRedTransfer M C K F G V W) σ := by
  rw [funext (vibroTransfer_def M C K F G),
    funext (vibroRedTransfer_eq_structuredRedTransfer M C K F G V W)]
  exact structuredTransfer_iteratedDeriv_eq_of_right_analyticAt
    analyticAt_const (analyticAt_vibroDynStiff hM hC hK) hF hK_unit
    (by rwa [structuredRedStiff_def]) hR hj

/-- **Left subspace Hermite interpolation for vibro-acoustic systems**: if `M`, `C`, `K`, and `F`
are complex-analytic at `σ`, both `vibroDynStiff M C K σ` and `Wᴴ * vibroDynStiff M C K σ * V` are
units, and the columns of `((iteratedDeriv i (fun s ↦ G * (vibroDynStiff M C K s)⁻¹) σ)ᴴ)` lie in
`LinearMap.range W.mulVecLin` for all `i ≤ θ`, then `vibroTransfer` and `vibroRedTransfer` match
derivatives up to order `θ` at `σ`. -/
theorem vibroTransfer_iteratedDeriv_eq_of_left {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {θ : ℕ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ)
    (hF : AnalyticAt ℂ F σ) (hK_unit : IsUnit (vibroDynStiff M C K σ))
    (hred_unit : IsUnit (Wᴴ * vibroDynStiff M C K σ * V))
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦ ((iteratedDeriv i (fun s ↦ G * (vibroDynStiff M C K s)⁻¹) σ)ᴴ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {i : ℕ} (hi : i ≤ θ) :
    iteratedDeriv i (vibroTransfer M C K F G) σ =
      iteratedDeriv i (vibroRedTransfer M C K F G V W) σ := by
  rw [funext (vibroTransfer_def M C K F G),
    funext (vibroRedTransfer_eq_structuredRedTransfer M C K F G V W)]
  exact structuredTransfer_iteratedDeriv_eq_of_left_analyticAt
    analyticAt_const (analyticAt_vibroDynStiff hM hC hK) hF hK_unit
    (by rwa [structuredRedStiff_def]) hL hi

/-- **Two-sided structured Hermite interpolation for vibro-acoustic systems**: under both the
right order-`k` and left order-`θ` subspace conditions at `σ`, `vibroTransfer` and
`vibroRedTransfer` match complex derivatives up to order `k + θ + 1` at `σ`. -/
theorem vibroTransfer_iteratedDeriv_eq_of_two_sided {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {k θ : ℕ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ)
    (hF : AnalyticAt ℂ F σ) (hK_unit : IsUnit (vibroDynStiff M C K σ))
    (hred_unit : IsUnit (Wᴴ * vibroDynStiff M C K σ * V))
    (hR : ∀ j ≤ k, ∀ c : m,
      (fun idx ↦ iteratedDeriv j (fun s ↦ (vibroDynStiff M C K s)⁻¹ * F s) σ idx c) ∈
        LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦ ((iteratedDeriv i (fun s ↦ G * (vibroDynStiff M C K s)⁻¹) σ)ᴴ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d ≤ k + θ + 1) :
    iteratedDeriv d (vibroTransfer M C K F G) σ =
      iteratedDeriv d (vibroRedTransfer M C K F G V W) σ := by
  rw [funext (vibroTransfer_def M C K F G),
    funext (vibroRedTransfer_eq_structuredRedTransfer M C K F G V W)]
  exact structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt
    analyticAt_const (analyticAt_vibroDynStiff hM hC hK) hF hK_unit
    (by rwa [structuredRedStiff_def]) hR hL hd

/-- **Para-Hermitian left subspace Hermite interpolation for vibro-acoustic systems** up to order
`θ` at `σ`. -/
theorem vibroTransfer_iteratedDeriv_eq_of_paraHermitian_left {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {θ : ℕ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ)
    (hF : AnalyticAt ℂ F σ) (hK_unit : IsUnit (vibroDynStiff M C K σ))
    (hred_unit : IsUnit (Wᴴ * vibroDynStiff M C K σ * V))
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦
        iteratedDeriv i (fun z ↦ ((vibroDynStiff M C K (star z))⁻¹)ᴴ * Gᴴ) (star σ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {i : ℕ} (hi : i ≤ θ) :
    iteratedDeriv i (vibroTransfer M C K F G) σ =
      iteratedDeriv i (vibroRedTransfer M C K F G V W) σ := by
  have hK_inv := (analyticAt_inv_of_isUnit (analyticAt_vibroDynStiff hM hC hK) hK_unit).2
  exact vibroTransfer_iteratedDeriv_eq_of_left hM hC hK hF hK_unit hred_unit
    ((left_subspace_hermitian_iff_paraHermitian_dual (G := fun _ ↦ G)
      analyticAt_const hK_inv θ).mpr hL) hi

/-- **Para-Hermitian two-sided Hermite interpolation for vibro-acoustic systems** up to order
`k + θ + 1` at `σ`. -/
theorem vibroTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ} {k θ : ℕ}
    (hM : AnalyticAt ℂ M σ) (hC : AnalyticAt ℂ C σ) (hK : AnalyticAt ℂ K σ)
    (hF : AnalyticAt ℂ F σ) (hK_unit : IsUnit (vibroDynStiff M C K σ))
    (hred_unit : IsUnit (Wᴴ * vibroDynStiff M C K σ * V))
    (hR : ∀ j ≤ k, ∀ c : m,
      (fun idx ↦ iteratedDeriv j (fun s ↦ (vibroDynStiff M C K s)⁻¹ * F s) σ idx c) ∈
        LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : p,
      (fun idx ↦
        iteratedDeriv i (fun z ↦ ((vibroDynStiff M C K (star z))⁻¹)ᴴ * Gᴴ) (star σ) idx c) ∈
        LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d ≤ k + θ + 1) :
    iteratedDeriv d (vibroTransfer M C K F G) σ =
      iteratedDeriv d (vibroRedTransfer M C K F G V W) σ := by
  have hK_inv := (analyticAt_inv_of_isUnit (analyticAt_vibroDynStiff hM hC hK) hK_unit).2
  exact vibroTransfer_iteratedDeriv_eq_of_two_sided hM hC hK hF hK_unit hred_unit hR
    ((left_subspace_hermitian_iff_paraHermitian_dual (G := fun _ ↦ G)
      analyticAt_const hK_inv θ).mpr hL) hd

/-- **Multi-shift global-basis structured Hermite interpolation**: given interpolation shifts
`σ : ι → ℂ` and derivative orders `k θ : ι → ℕ`, if global right and left projection bases `V` and
`W` contain the respective right derivative columns up to `k j` and left derivative columns up to
`θ j` at every shift `σ j` (with analyticity and nonsingularity at each `σ j`), then
`Matrix.structuredRedTransfer G K F V W` satisfies `SatisfiesHermiteInterp` up to order
`fun j ↦ k j + θ j + 1`. -/
theorem structuredTransfer_satisfiesHermiteInterp_of_multiShift {p n m r ι : Type*}
    [Fintype p] [Fintype n] [DecidableEq n] [Fintype m] [Fintype r] [DecidableEq r]
    {G : ℂ → Matrix p n ℂ} {K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ}
    {V W : Matrix n r ℂ} {σ : ι → ℂ} {k θ : ι → ℕ}
    (hG : ∀ j, AnalyticAt ℂ G (σ j)) (hK : ∀ j, AnalyticAt ℂ K (σ j))
    (hF : ∀ j, AnalyticAt ℂ F (σ j)) (hK_unit : ∀ j, IsUnit (K (σ j)))
    (hred_unit : ∀ j, IsUnit (structuredRedStiff K V W (σ j)))
    (hR : ∀ j, ∀ a ≤ k j, ∀ c : m,
      (fun idx ↦ iteratedDeriv a (fun s ↦ (K s)⁻¹ * F s) (σ j) idx c) ∈
        LinearMap.range V.mulVecLin)
    (hL : ∀ j, ∀ b ≤ θ j, ∀ c : p,
      (fun idx ↦ ((iteratedDeriv b (fun s ↦ G s * (K s)⁻¹) (σ j))ᴴ) idx c) ∈
        LinearMap.range W.mulVecLin) :
    SatisfiesHermiteInterp (structuredTransfer G K F) (structuredRedTransfer G K F V W)
      σ (fun j ↦ k j + θ j + 1) := by
  rw [satisfiesHermiteInterp_iff]
  intro j d hd
  exact structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt
    (hG j) (hK j) (hF j) (hK_unit j) (hred_unit j) (hR j) (hL j) hd

/-- **Multi-shift global-basis Hermite interpolation for vibro-acoustic systems**: combining local
right (`k j`) and left (`θ j`) derivative subspaces across shifts `σ : ι → ℂ` into global bases
`(V, W)` yields `SatisfiesHermiteInterp (vibroTransfer M C K F G) (vibroRedTransfer M C K F G V W)
σ (fun j ↦ k j + θ j + 1)`. -/
theorem vibroTransfer_satisfiesHermiteInterp_of_multiShift {n m p r ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ι → ℂ} {k θ : ι → ℕ}
    (hM : ∀ j, AnalyticAt ℂ M (σ j)) (hC : ∀ j, AnalyticAt ℂ C (σ j))
    (hK : ∀ j, AnalyticAt ℂ K (σ j)) (hF : ∀ j, AnalyticAt ℂ F (σ j))
    (hK_unit : ∀ j, IsUnit (vibroDynStiff M C K (σ j)))
    (hred_unit : ∀ j, IsUnit (Wᴴ * vibroDynStiff M C K (σ j) * V))
    (hR : ∀ j, ∀ a ≤ k j, ∀ c : m,
      (fun idx ↦ iteratedDeriv a (fun s ↦ (vibroDynStiff M C K s)⁻¹ * F s) (σ j) idx c) ∈
        LinearMap.range V.mulVecLin)
    (hL : ∀ j, ∀ b ≤ θ j, ∀ c : p,
      (fun idx ↦ ((iteratedDeriv b (fun s ↦ G * (vibroDynStiff M C K s)⁻¹) (σ j))ᴴ) idx c) ∈
        LinearMap.range W.mulVecLin) :
    SatisfiesHermiteInterp (vibroTransfer M C K F G) (vibroRedTransfer M C K F G V W)
      σ (fun j ↦ k j + θ j + 1) := by
  rw [satisfiesHermiteInterp_iff]
  intro j d hd
  exact vibroTransfer_iteratedDeriv_eq_of_two_sided
    (hM j) (hC j) (hK j) (hF j) (hK_unit j) (hred_unit j) (hR j) (hL j) hd

end StructuredInterpolation

/-! ### 2. Anti-Holomorphic Discrepancy Counterexample and Collocated Symmetric Doubling -/

section CounterexampleAndCollocated

private lemma differentiableAt_star_sq_zero :
    DifferentiableAt ℂ (fun s : ℂ ↦ star s ^ 2) 0 := by
  have hd : HasDerivAt (fun s : ℂ ↦ star s ^ 2) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ t : ℂ,
        ‖t⁻¹ • (star ((0 : ℂ) + t) ^ 2 - star (0 : ℂ) ^ 2)‖ = ‖t‖ := fun t ↦ by
      simp only [zero_add, star_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul,
        norm_mul, norm_inv, norm_star, sq]
      by_cases ht : ‖t‖ = 0
      · simp [ht]
      · rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    simp_rw [hnorm]
    exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_norm_zero
  exact hd.differentiableAt

/-- **Complete counterexample to the literal anti-holomorphic left derivative condition**: for the
regular two-degree-of-freedom Rayleigh-damped Case A system on `Fin 2` (`M = 1`,
`K = diagonal ![1, 4]`, `d₁ = 1`, `d₂ = 0`, `F = replicateCol (Fin 1) ![1, 1]`,
`G = replicateRow (Fin 1) ![1, 1]`) reduced onto `W = ((caseADynStiff 1 0 M K 0)⁻¹)ᴴ * Gᴴ` and
`V = replicateCol (Fin 1) ![1, 0]` at `σ = 0`, all analyticity and invertibility hypotheses hold
for both the full and reduced pencils, `s ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ` is not
complex-differentiable at `0`, every column of `iteratedDeriv i (...) 0` for `i ≤ 1` lies in
`LinearMap.range W.mulVecLin`, zeroth derivatives match, yet first derivatives disagree. -/
theorem not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) ![1, 1]
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.replicateRow (Fin 1) ![1, 1]
    let W : Matrix (Fin 2) (Fin 1) ℂ := ((caseADynStiff 1 0 M K 0)⁻¹)ᴴ * Gᴴ
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) ![1, 0]
    IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K) (fun _ ↦ K) ∧
      AnalyticAt ℂ (fun _ : ℂ ↦ G) 0 ∧
      AnalyticAt ℂ (fun _ : ℂ ↦ F) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (caseADynStiff 1 0 M K s)) ∧
      AnalyticAt ℂ (fun s ↦ (caseADynStiff 1 0 M K s)⁻¹) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (structuredRedStiff (caseADynStiff 1 0 M K) V W s)) ∧
      AnalyticAt ℂ (fun s ↦ (structuredRedStiff (caseADynStiff 1 0 M K) V W s)⁻¹) 0 ∧
      ¬ DifferentiableAt ℂ (fun s : ℂ ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 ∧
      (∀ i ≤ 1, ∀ c : Fin 1,
        (fun idx ↦
          iteratedDeriv i (fun s ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 idx c) ∈
          LinearMap.range W.mulVecLin) ∧
      iteratedDeriv 0 (caseATransfer 1 0 M K F G) 0 =
        iteratedDeriv 0
          (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
            (fun _ ↦ K) (fun _ ↦ F) G V W) 0 ∧
      iteratedDeriv 1 (caseATransfer 1 0 M K F G) 0 ≠
        iteratedDeriv 1
          (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
            (fun _ ↦ K) (fun _ ↦ F) G V W) 0 := by
  intro M K F G W V
  let p₁ : ℂ → ℂ := fun s ↦ s ^ 2 + s + 1
  let p₂ : ℂ → ℂ := fun s ↦ s ^ 2 + s + 4
  have hstiff_eq : ∀ s : ℂ, caseADynStiff 1 0 M K s = diagonal ![p₁ s, p₂ s] := fun s ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseADynStiff_def, vibroDynStiff_def, rayleighDamping_def, M, K, p₁, p₂]
  have hstiff_an : AnalyticAt ℂ (caseADynStiff 1 0 M K) 0 := by
    rw [funext (caseADynStiff_def 1 0 M K)]
    exact analyticAt_vibroDynStiff analyticAt_const analyticAt_const analyticAt_const
  have hK0_eq : caseADynStiff 1 0 M K 0 = diagonal ![(1 : ℂ), 4] := by
    rw [hstiff_eq 0]; norm_num [p₁, p₂]
  have hstiff_unit0 : IsUnit (caseADynStiff 1 0 M K 0) := by
    rw [hK0_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hreg : IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K) (fun _ ↦ K) :=
    (isRegularVibroSystem_iff _ _ _).mpr ⟨0, by rwa [← caseADynStiff_def]⟩
  obtain ⟨hev_unit, hinv_an⟩ := analyticAt_inv_of_isUnit hstiff_an hstiff_unit0
  have hK0_inv : (caseADynStiff 1 0 M K 0)⁻¹ = diagonal ![(1 : ℂ), 4⁻¹] := by
    rw [hK0_eq]
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hstar4 : (starRingEnd ℂ) 4 = 4 := by apply Complex.ext <;> simp
  have hW_eq : W = Matrix.replicateCol (Fin 1) ![1, (4 : ℂ)⁻¹] := by
    change ((caseADynStiff 1 0 M K 0)⁻¹)ᴴ * Gᴴ = _
    rw [hK0_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hred_eq : ∀ s : ℂ,
      structuredRedStiff (caseADynStiff 1 0 M K) V W s = Matrix.of fun _ _ ↦ p₁ s := fun s ↦ by
    rw [structuredRedStiff_def, hstiff_eq s, hW_eq]
    ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hred_an : AnalyticAt ℂ (structuredRedStiff (caseADynStiff 1 0 M K) V W) 0 := by
    have hfun := funext (structuredRedStiff_def (caseADynStiff 1 0 M K) V W)
    rw [hfun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hstiff_an) analyticAt_const
  have hred_unit0 : IsUnit (structuredRedStiff (caseADynStiff 1 0 M K) V W 0) := by
    rw [hred_eq 0, isUnit_iff_isUnit_det]; norm_num [p₁]
  obtain ⟨hred_ev_unit, hred_inv_an⟩ := analyticAt_inv_of_isUnit hred_an hred_unit0
  have hp1_cont : ContinuousAt p₁ 0 :=
    show ContinuousAt (fun s : ℂ ↦ s ^ 2 + s + 1) 0 by fun_prop
  have hp2_cont : ContinuousAt p₂ 0 :=
    show ContinuousAt (fun s : ℂ ↦ s ^ 2 + s + 4) 0 by fun_prop
  have hp1_ne0 : p₁ 0 ≠ 0 := by norm_num [p₁]
  have hp2_ne0 : p₂ 0 ≠ 0 := by norm_num [p₂]
  have hinv_ev : ∀ᶠ s in 𝓝 (0 : ℂ),
      (caseADynStiff 1 0 M K s)⁻¹ = diagonal ![(p₁ s)⁻¹, (p₂ s)⁻¹] := by
    filter_upwards [hp1_cont.eventually_ne hp1_ne0, hp2_cont.eventually_ne hp2_ne0]
      with s hs1 hs2
    rw [hstiff_eq s]
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs1, hs2]
  have hnot_diff : ¬ DifferentiableAt ℂ
      (fun s : ℂ ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 := fun hdiff ↦ by
    let eval00 : Matrix (Fin 2) (Fin 1) ℂ →L[ℂ] ℂ :=
      { toFun := fun X ↦ X 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 2)) }
    have hf_diff : DifferentiableAt ℂ
        (fun s : ℂ ↦ (((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 0) 0 :=
      eval00.differentiableAt.comp 0 hdiff
    have hf_ev : (fun s : ℂ ↦ (((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 0) =ᶠ[𝓝 0]
        fun s : ℂ ↦ (star (p₁ s))⁻¹ := by
      filter_upwards [hinv_ev] with s hinv
      rw [hinv]
      simp [G, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    have hrec_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (star (p₁ s))⁻¹) 0 :=
      hf_diff.congr_of_eventuallyEq hf_ev.symm
    have hq_diff : DifferentiableAt ℂ (fun s : ℂ ↦ star (p₁ s)) 0 :=
      (hrec_diff.inv (by norm_num [p₁])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (inv_inv _).symm)
    simp only [p₁, star_add, star_pow, star_one] at hq_diff
    have hconj_diff : DifferentiableAt ℂ (fun w : ℂ ↦ conj w) 0 := by
      have hsub := (hq_diff.sub_const 1).sub differentiableAt_star_sq_zero
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [Pi.sub_apply, Complex.star_def]
      ring
    exact Complex.not_differentiableAt_conj 0 hconj_diff
  have hd1_zero : iteratedDeriv 1 (fun s ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 = 0 := by
    rw [iteratedDeriv_one]
    exact deriv_zero_of_not_differentiableAt hnot_diff
  have hspan : ∀ i ≤ 1, ∀ c : Fin 1,
      (fun idx ↦
        iteratedDeriv i (fun s ↦ ((caseADynStiff 1 0 M K s)⁻¹)ᴴ * Gᴴ) 0 idx c) ∈
        LinearMap.range W.mulVecLin := by
    intro i hi c
    fin_cases c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · change (fun idx ↦ W idx 0) ∈ LinearMap.range W.mulVecLin
      refine ⟨![1], ?_⟩
      ext idx
      simp [mulVec, dotProduct]
    · simp only [hd1_zero, Matrix.zero_apply]
      exact Submodule.zero_mem _
  have hH_eq_str : caseATransfer 1 0 M K F G =
      structuredTransfer (fun _ ↦ G) (caseADynStiff 1 0 M K) (fun _ ↦ F) :=
    funext fun s ↦ by
      rw [caseATransfer_def, sotfTransfer_def, vibroTransfer_def,
        ← funext (caseADynStiff_def 1 0 M K)]
  have hHr_eq_str : vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
      (fun _ ↦ K) (fun _ ↦ F) G V W =
      structuredRedTransfer (fun _ ↦ G) (caseADynStiff 1 0 M K) (fun _ ↦ F) V W :=
    funext fun s ↦ by
      rw [vibroRedTransfer_eq_structuredRedTransfer, ← funext (caseADynStiff_def 1 0 M K)]
  have hH_an : AnalyticAt ℂ (caseATransfer 1 0 M K F G) 0 := by
    rw [hH_eq_str, funext (structuredTransfer_def _ _ _)]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hinv_an) analyticAt_const
  have hHr_an : AnalyticAt ℂ (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
      (fun _ ↦ K) (fun _ ↦ F) G V W) 0 := by
    rw [hHr_eq_str, funext (structuredRedTransfer_def _ _ _ V W)]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hred_inv_an) analyticAt_const
  have hH00_ev : (fun s ↦ caseATransfer 1 0 M K F G s 0 0) =ᶠ[𝓝 0]
      fun s ↦ (p₁ s)⁻¹ + (p₂ s)⁻¹ := by
    filter_upwards [hinv_ev] with s hinv
    rw [hH_eq_str, structuredTransfer_def, hinv]
    simp [G, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hHr00_ev : (fun s ↦ vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
      (fun _ ↦ K) (fun _ ↦ F) G V W s 0 0) =ᶠ[𝓝 0]
      fun s ↦ (5 / 4 : ℂ) * (p₁ s)⁻¹ := by
    filter_upwards [hp1_cont.eventually_ne hp1_ne0] with s hs1
    have hred_inv : (structuredRedStiff (caseADynStiff 1 0 M K) V W s)⁻¹ =
        Matrix.of fun _ _ ↦ (p₁ s)⁻¹ := by
      rw [hred_eq s]
      refine inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hs1]
    rw [hHr_eq_str, structuredRedTransfer_def, hred_inv, hW_eq]
    simp [G, F, V, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hstar4]
    ring
  have hord0 : iteratedDeriv 0 (caseATransfer 1 0 M K F G) 0 =
      iteratedDeriv 0
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
          (fun _ ↦ K) (fun _ ↦ F) G V W) 0 := by
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    ext i j; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue]
    have h1 : caseATransfer 1 0 M K F G 0 0 0 = (p₁ 0)⁻¹ + (p₂ 0)⁻¹ := hH00_ev.self_of_nhds
    have h2 : vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
        (fun _ ↦ K) (fun _ ↦ F) G V W 0 0 0 = (5 / 4 : ℂ) * (p₁ 0)⁻¹ := hHr00_ev.self_of_nhds
    exact (h1.trans (by norm_num [p₁, p₂])).trans h2.symm
  have hp1_deriv : HasDerivAt p₁ 1 0 := by
    simpa [p₁] using ((hasDerivAt_pow 2 (0 : ℂ)).add (hasDerivAt_id (0 : ℂ))).add_const (1 : ℂ)
  have hp2_deriv : HasDerivAt p₂ 1 0 := by
    simpa [p₂] using ((hasDerivAt_pow 2 (0 : ℂ)).add (hasDerivAt_id (0 : ℂ))).add_const (4 : ℂ)
  have hp1_inv_deriv : HasDerivAt (fun s ↦ (p₁ s)⁻¹) (-1) 0 := by
    convert hp1_deriv.inv hp1_ne0 using 1
    norm_num [p₁]
  have hp2_inv_deriv : HasDerivAt (fun s ↦ (p₂ s)⁻¹) (-1 / 16) 0 := by
    convert hp2_deriv.inv hp2_ne0 using 1
    norm_num [p₂]
  have hsum_deriv : HasDerivAt (fun s ↦ (p₁ s)⁻¹ + (p₂ s)⁻¹) (-1 + -1 / 16) 0 :=
    hp1_inv_deriv.add hp2_inv_deriv
  have hmul_deriv : HasDerivAt (fun s ↦ (5 / 4 : ℂ) * (p₁ s)⁻¹) ((5 / 4 : ℂ) * (-1)) 0 :=
    hp1_inv_deriv.const_mul (5 / 4 : ℂ)
  have hH_deriv_val : deriv (fun s ↦ caseATransfer 1 0 M K F G s 0 0) 0 = -17 / 16 := by
    rw [hH00_ev.deriv_eq, hsum_deriv.deriv]
    norm_num
  have hHr_deriv_val : deriv (fun s ↦ vibroRedTransfer (fun _ ↦ M)
      (fun _ ↦ rayleighDamping 1 0 M K) (fun _ ↦ K) (fun _ ↦ F) G V W s 0 0) 0 = -5 / 4 := by
    rw [hHr00_ev.deriv_eq, hmul_deriv.deriv]
    norm_num
  have hneq1 : iteratedDeriv 1 (caseATransfer 1 0 M K F G) 0 ≠
      iteratedDeriv 1
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 0 M K)
          (fun _ ↦ K) (fun _ ↦ F) G V W) 0 := by
    intro heq
    have heq00 := congrArg (fun X ↦ X 0 0) heq
    rw [iteratedDeriv_apply hH_an.contDiffAt 0 0,
      iteratedDeriv_apply hHr_an.contDiffAt 0 0,
      iteratedDeriv_one, iteratedDeriv_one, hH_deriv_val, hHr_deriv_val] at heq00
    norm_num at heq00
  exact ⟨hreg, analyticAt_const, analyticAt_const, hev_unit, hinv_an, hred_ev_unit, hred_inv_an,
    hnot_diff, hspan, hord0, hneq1⟩

/-- **Collocated complex-symmetric single-sided order doubling with a real projection basis**: if
`K s` is complex-symmetric (`(K s).IsSymm`) for every `s`, the output family is collocated
(`G = fun s ↦ (F s)ᵀ`), and the complexified real basis `V := V_real.map Complex.ofReal` satisfies
the right order-`k` derivative subspace condition at `σ` (with `F` and `K` complex-analytic at `σ`
and `K σ`, `Vᴴ * K σ * V` nonsingular), then single-sided projection
`Matrix.structuredRedTransfer G K F V V` matches `Matrix.structuredTransfer G K F` up to order
`2 * k + 1` at `σ`. -/
theorem structuredTransfer_iteratedDeriv_eq_of_isSymm_collocated_realBasis {n m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype r] [DecidableEq r]
    {G : ℂ → Matrix m n ℂ} {K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ}
    {V_real : Matrix n r ℝ} {σ : ℂ} {k : ℕ}
    (hK_symm : ∀ s, (K s).IsSymm) (hG_eq : G = fun s ↦ (F s)ᵀ)
    (hF : AnalyticAt ℂ F σ) (hK : AnalyticAt ℂ K σ)
    (hK_unit : IsUnit (K σ))
    (hred_unit : IsUnit ((V_real.map Complex.ofReal)ᴴ * K σ * (V_real.map Complex.ofReal)))
    (hR : ∀ j ≤ k, ∀ c : m,
      (fun idx ↦ iteratedDeriv j (fun s ↦ (K s)⁻¹ * F s) σ idx c) ∈
        LinearMap.range (V_real.map Complex.ofReal).mulVecLin)
    {d : ℕ} (hd : d ≤ 2 * k + 1) :
    iteratedDeriv d (structuredTransfer G K F) σ =
      iteratedDeriv d
        (structuredRedTransfer G K F (V_real.map Complex.ofReal)
          (V_real.map Complex.ofReal)) σ := by
  let V : Matrix n r ℂ := V_real.map Complex.ofReal
  have hV_star : V.map star = V := by
    ext i j
    simp [V]
  have hG_an : AnalyticAt ℂ G σ := by
    rw [hG_eq, analyticAt_iff_apply]
    intro i j
    exact (analyticAt_iff_apply.mp hF) j i
  have hstiff_bil : structuredRedStiffBil K V V σ = Vᴴ * K σ * V := by
    rw [structuredRedStiffBil_eq_structuredRedStiff_map_star, hV_star, structuredRedStiff_def]
  have htf_bil : structuredRedTransferBil G K F V V = structuredRedTransfer G K F V V :=
    funext fun s ↦ by
      rw [structuredRedTransferBil_eq_structuredRedTransfer_map_star, hV_star]
  have hdual_eq : (fun s ↦ ((K s)⁻¹)ᵀ * (G s)ᵀ) = fun s ↦ (K s)⁻¹ * F s :=
    funext fun s ↦ by
      rw [hG_eq, transpose_transpose, transpose_nonsing_inv, (hK_symm s).eq]
  rw [← htf_bil]
  exact structuredTransferBil_iteratedDeriv_eq_of_two_sided_analyticAt hG_an hK hF hK_unit
    (hstiff_bil ▸ hred_unit) hR
    (fun i hi c ↦ by simpa only [hdual_eq] using hR i hi c)
    (show d ≤ k + k + 1 by omega)

/-- **Concrete `Fin 2` collocated Case A witness**: on the same two-degree-of-freedom Rayleigh
Case A system as `not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two`, single-sided
Galerkin projection onto the real basis `V_real = ![1, 4⁻¹]` (`k = 0`) preserves complex symmetry
of the reduced dynamic stiffness and achieves order-doubled Hermite interpolation (`ℓ = 1`) at
`σ = 0`. -/
theorem caseA_collocated_isSymm_realBasis_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) ![1, 1]
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.replicateRow (Fin 1) ![1, 1]
    let V_real : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 4⁻¹
    let V : Matrix (Fin 2) (Fin 1) ℂ := V_real.map Complex.ofReal
    (∀ s, (caseADynStiff 1 0 M K s).IsSymm) ∧
      (∀ s, (projBilin (caseADynStiff 1 0 M K) V V s).IsSymm) ∧
      SatisfiesHermiteInterp (caseATransfer 1 0 M K F G)
        (caseATransfer 1 0 (Vᴴ * M * V) (Vᴴ * K * V) (Vᴴ * F) (G * V))
        (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) := by
  intro M K F G V_real V
  have hstiff_eq : ∀ s : ℂ, caseADynStiff 1 0 M K s =
      diagonal ![s ^ 2 + s + 1, s ^ 2 + s + 4] := fun s ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseADynStiff_def, vibroDynStiff_def, rayleighDamping_def, M, K]
  have hK_symm : ∀ s, (caseADynStiff 1 0 M K s).IsSymm := fun s ↦ by
    rw [hstiff_eq s]
    exact isSymm_diagonal _
  have hred_symm : ∀ s, (projBilin (caseADynStiff 1 0 M K) V V s).IsSymm := fun s ↦
    isSymm_projBilin_map_ofReal_self V_real (hK_symm s)
  have hstiff_an : AnalyticAt ℂ (caseADynStiff 1 0 M K) 0 := by
    rw [funext (caseADynStiff_def 1 0 M K)]
    exact analyticAt_vibroDynStiff analyticAt_const analyticAt_const analyticAt_const
  have hK0_eq : caseADynStiff 1 0 M K 0 = diagonal ![(1 : ℂ), 4] := by
    rw [hstiff_eq 0]; norm_num
  have hK0_unit : IsUnit (caseADynStiff 1 0 M K 0) := by
    rw [hK0_eq, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hred0_eq : Vᴴ * caseADynStiff 1 0 M K 0 * V =
      Matrix.of fun _ _ : Fin 1 ↦ (5 / 4 : ℂ) := by
    rw [hK0_eq]
    ext i j; fin_cases i; fin_cases j
    simp [V, V_real, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    norm_num
  have hred0_unit : IsUnit (Vᴴ * caseADynStiff 1 0 M K 0 * V) := by
    rw [hred0_eq, isUnit_iff_isUnit_det]; norm_num
  have hK0_inv : (caseADynStiff 1 0 M K 0)⁻¹ = diagonal ![(1 : ℂ), 4⁻¹] := by
    rw [hK0_eq]
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR : ∀ j ≤ 0, ∀ c : Fin 1,
      (fun idx ↦
        iteratedDeriv j (fun s ↦ (caseADynStiff 1 0 M K s)⁻¹ * F) 0 idx c) ∈
        LinearMap.range V.mulVecLin := by
    intro j hj c
    obtain rfl := Nat.eq_zero_of_le_zero hj
    fin_cases c
    refine ⟨![1], ?_⟩
    ext idx
    fin_cases idx <;>
      simp [iteratedDeriv_zero, hK0_inv, F, V, V_real, mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hG_eq : (fun _ : ℂ ↦ G) = fun _ : ℂ ↦ Fᵀ :=
    funext fun _ ↦ by ext i j; fin_cases i; fin_cases j <;> simp [G, F]
  have htf_full : caseATransfer 1 0 M K F G =
      structuredTransfer (fun _ ↦ G) (caseADynStiff 1 0 M K) (fun _ ↦ F) :=
    funext fun s ↦ by
      rw [caseATransfer_def, sotfTransfer_def, vibroTransfer_def,
        ← funext (caseADynStiff_def 1 0 M K)]
  have htf_red : caseATransfer 1 0 (Vᴴ * M * V) (Vᴴ * K * V) (Vᴴ * F) (G * V) =
      structuredRedTransfer (fun _ ↦ G) (caseADynStiff 1 0 M K) (fun _ ↦ F) V V :=
    funext fun s ↦ by
      rw [← vibroRedTransfer_caseA_eq, vibroRedTransfer_eq_structuredRedTransfer,
        ← funext (caseADynStiff_def 1 0 M K)]
  refine ⟨hK_symm, hred_symm, (satisfiesHermiteInterp_iff _ _ _ _).mpr fun _ d hd ↦ ?_⟩
  rw [htf_full, htf_red]
  exact structuredTransfer_iteratedDeriv_eq_of_isSymm_collocated_realBasis
    hK_symm hG_eq analyticAt_const hstiff_an hK0_unit hred0_unit hR (k := 0) (by omega)

end CounterexampleAndCollocated

end Papers.arxiv_2201_06518
