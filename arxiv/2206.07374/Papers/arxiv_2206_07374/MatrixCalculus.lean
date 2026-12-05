module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Calculus, Radial ODE Operators, and Adiabatic Perturbation Definitions

Matrix Frobenius-norm asymptotic characterizations, real differentiation rules for `Matrix ι ι ℂ`,
radial Schrödinger residual operators, and Stage-2 Rayleigh–Schrödinger perturbation definitions
for Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `matrix_isBigO_iff_entry`, `matrix_isLittleO_iff_entry`, `hasDerivAt_matrix_iff`,
  `deriv_matrix_apply`, `hasDerivAt_conjTranspose`, `hasDerivAt_matrix_mul`.
* `coulombMatrixResidual`, `coulombLeadingResidual`, `sommerfeldParam`,
  `firstOrderEigenvalue`, `firstOrderDiagMatrix`, `adiabaticConnection`, `firstOrderUnitary`,
  `IsAdiabaticDiagonalization`, `transformedExactResidual`, `transformedTruncatedResidual`,
  `effectiveOrbitalL`, `firstOrderAmplitude`, `firstOrderAmplitudePlus`,
  `firstOrderAmplitudeMinus`, `coupledAmplitudePlus`, `coupledAmplitudeMinus`.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. Frobenius-norm calculus and asymptotic bridges for finite matrices -/

/-- Entrywise characterization of `=O` on finite-dimensional complex matrices under the Frobenius
norm. -/
theorem matrix_isBigO_iff_entry {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ}
    {l : Filter ℝ} :
    (F =O[l] g) ↔ ∀ K N : ι, (fun R ↦ F R K N) =O[l] g := by
  refine ⟨fun h K N ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBigO_iff.mp h
    exact isBigO_iff.mpr ⟨C, hC.mono fun R hR ↦
      (Matrix.norm_apply_le_frobenius_norm (F R) K N).trans hR⟩
  · choose C hC using fun K N ↦ isBigO_iff.mp (h K N)
    let M : ℝ := ∑ K : ι, ∑ N : ι, max (C K N) 0
    refine isBigO_iff.mpr ⟨M, ?_⟩
    have hall : ∀ᶠ R in l, ∀ K N : ι, ‖F R K N‖ ≤ C K N * ‖g R‖ :=
      eventually_all.mpr fun K ↦ eventually_all.mpr fun N ↦ hC K N
    refine hall.mono fun R hR ↦ ?_
    have hM_nonneg : 0 ≤ M * ‖g R‖ :=
      mul_nonneg (Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun N _ ↦ le_max_right _ _)
        (norm_nonneg _)
    have hsq_le : ∑ K : ι, ∑ N : ι, ‖F R K N‖ ^ (2 : ℝ) ≤ (M * ‖g R‖) ^ 2 := by
      have hsum1 : ∑ K : ι, ∑ N : ι, ‖F R K N‖ ≤ M * ‖g R‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun K _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun N _ ↦
          (hR K N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hsq_sum : ∑ K : ι, ∑ N : ι, ‖F R K N‖ ^ (2 : ℝ) ≤
          (∑ K : ι, ∑ N : ι, ‖F R K N‖) ^ 2 := by
        simp_rw [Real.rpow_two]
        calc ∑ K : ι, ∑ N : ι, ‖F R K N‖ ^ 2
            ≤ ∑ K : ι, (∑ N : ι, ‖F R K N‖) ^ 2 :=
              Finset.sum_le_sum fun K _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun N _ ↦ norm_nonneg _
          _ ≤ (∑ K : ι, ∑ N : ι, ‖F R K N‖) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun K _ ↦
                Finset.sum_nonneg fun N _ ↦ norm_nonneg _
      exact hsq_sum.trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun N _ ↦ norm_nonneg _) hsum1 2)
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hM_nonneg)

/-- Entrywise characterization of `=o` on finite-dimensional complex matrices under the Frobenius
norm. -/
theorem matrix_isLittleO_iff_entry {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ}
    {l : Filter ℝ} :
    (F =o[l] g) ↔ ∀ K N : ι, (fun R ↦ F R K N) =o[l] g := by
  refine ⟨fun h K N ↦ isLittleO_iff.mpr fun c hc ↦
    (h.bound hc).mono fun R hR ↦ (Matrix.norm_apply_le_frobenius_norm (F R) K N).trans hR,
    fun h ↦ isLittleO_iff.mpr fun c hc ↦ ?_⟩
  by_cases hι : Nonempty ι
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hε : 0 < c / (Fintype.card ι : ℝ) := div_pos hc hcard_pos
    have hall : ∀ᶠ R in l, ∀ K N : ι, ‖F R K N‖ ≤ (c / (Fintype.card ι : ℝ)) * ‖g R‖ :=
      eventually_all.mpr fun K ↦ eventually_all.mpr fun N ↦ (h K N).bound hε
    refine hall.mono fun R hR ↦ ?_
    have hsq_le : ∑ K : ι, ∑ N : ι, ‖F R K N‖ ^ (2 : ℝ) ≤ (c * ‖g R‖) ^ 2 := by
      have hterm : ∀ K N : ι,
          ‖F R K N‖ ^ (2 : ℝ) ≤ ((c / (Fintype.card ι : ℝ)) * ‖g R‖) ^ 2 := fun K N ↦ by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (hR K N) 2
      calc ∑ K : ι, ∑ N : ι, ‖F R K N‖ ^ (2 : ℝ)
          ≤ ∑ _K : ι, ∑ _N : ι, ((c / (Fintype.card ι : ℝ)) * ‖g R‖) ^ 2 :=
            Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun N _ ↦ hterm K N
        _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
              ((c / (Fintype.card ι : ℝ)) * ‖g R‖) ^ 2) := by simp
        _ = (c * ‖g R‖) ^ 2 := by field_simp
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg _)))
  · rw [not_nonempty_iff] at hι
    refine Eventually.of_forall fun R ↦ ?_
    rw [Matrix.frobenius_norm_def, Finset.univ_eq_empty, Finset.sum_empty,
      Real.zero_rpow (by norm_num)]
    exact mul_nonneg hc.le (norm_nonneg _)

/-- Entrywise characterization of `HasDerivAt` for curves in `Matrix ι ι ℂ`. -/
theorem hasDerivAt_matrix_iff {ι : Type*} {F : ℝ → Matrix ι ι ℂ}
    {F' : Matrix ι ι ℂ} {r : ℝ} :
    HasDerivAt F F' r ↔ ∀ K N : ι, HasDerivAt (fun t : ℝ ↦ F t K N) (F' K N) r := by
  simp only [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  change (fun x' ↦ fun K N ↦ F x' K N - F r K N - (x' - r) • F' K N) =o[ℝ; 𝓝 r]
      (fun x' ↦ x' - r) ↔
    ∀ K N : ι, (fun x' ↦ F x' K N - F r K N - (x' - r) • F' K N) =o[ℝ; 𝓝 r] (fun x' ↦ x' - r)
  rw [Asymptotics.isLittleOTVS_pi]
  exact forall_congr' fun K ↦ Asymptotics.isLittleOTVS_pi

/-- Entrywise evaluation of `deriv F r` when every entry of `F` is differentiable at `r`. -/
theorem deriv_matrix_apply {ι : Type*} {F : ℝ → Matrix ι ι ℂ} {r : ℝ}
    (hF : ∀ K N : ι, DifferentiableAt ℝ (fun t : ℝ ↦ F t K N) r) (K N : ι) :
    deriv F r K N = deriv (fun t : ℝ ↦ F t K N) r := by
  have hd : HasDerivAt F (Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ F t i j) r) r :=
    hasDerivAt_matrix_iff.mpr fun i j ↦ (hF i j).hasDerivAt
  have hfderiv : fderiv ℝ F r = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ F t i j) r) := by
    change fderiv ℝ F r = ContinuousLinearMap.toSpanSingleton ℝ
      (Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ F t i j) r)
    exact hd.hasFDerivAt.fderiv
  change (fderiv ℝ F r 1) K N = deriv (fun t : ℝ ↦ F t K N) r
  rw [hfderiv]
  simp

/-- Conjugate transposition commutes with real differentiation on `Matrix ι ι ℂ`. -/
theorem hasDerivAt_conjTranspose {ι : Type*} {F : ℝ → Matrix ι ι ℂ}
    {F' : Matrix ι ι ℂ} {r : ℝ} (hF : HasDerivAt F F' r) :
    HasDerivAt (fun t : ℝ ↦ (F t)ᴴ) (F'ᴴ) r :=
  hasDerivAt_matrix_iff.mpr fun K N ↦
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_matrix_iff.mp hF N K)

/-- Product rule for real differentiation of matrix-valued functions `ℝ → Matrix ι ι ℂ`. -/
theorem hasDerivAt_matrix_mul {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ}
    {A' B' : Matrix ι ι ℂ} {r : ℝ} (hA : HasDerivAt A A' r) (hB : HasDerivAt B B' r) :
    HasDerivAt (fun t : ℝ ↦ A t * B t) (A' * B r + A r * B') r := by
  rw [hasDerivAt_matrix_iff]
  intro K N
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun J _ ↦
    (hasDerivAt_matrix_iff.mp hA K J).mul (hasDerivAt_matrix_iff.mp hB J N)

/-! ### 2. Radial Schrödinger residual operators and Sommerfeld parameter -/

/-- Full matrix coupled-channel radial Schrödinger operator residual:
$\left(-\frac{d^2}{dR^2} - P^2 + \frac{1}{R}\mathbb{C} + \frac{1}{R^2}\mathbb{L}\right)
\mathbb{F}(R)$. -/
def coulombMatrixResidual {ι : Type*} [Fintype ι] (C L : Matrix ι ι ℂ) (P : ℝ)
    (F : ℝ → Matrix ι ι ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  -deriv (deriv F) R - ((P : ℂ) ^ 2) • F R +
    ((R : ℂ)⁻¹ • C + (((R : ℂ) ^ 2)⁻¹) • L) * F R

theorem coulombMatrixResidual_def {ι : Type*} [Fintype ι] (C L : Matrix ι ι ℂ) (P : ℝ)
    (F : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    coulombMatrixResidual C L P F R =
      -deriv (deriv F) R - ((P : ℂ) ^ 2) • F R +
        ((R : ℂ)⁻¹ • C + (((R : ℂ) ^ 2)⁻¹) • L) * F R := by rfl

/-- Stage-1 leading-order matrix radial Schrödinger operator residual:
$\left(-\frac{d^2}{dR^2} - P^2 + \frac{1}{R}\mathbb{C}\right)\mathbb{F}_0(R)$. -/
def coulombLeadingResidual {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (P : ℝ)
    (F₀ : ℝ → Matrix ι ι ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  -deriv (deriv F₀) R - ((P : ℂ) ^ 2) • F₀ R + ((R : ℂ)⁻¹ • C) * F₀ R

theorem coulombLeadingResidual_def {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (P : ℝ)
    (F₀ : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    coulombLeadingResidual C P F₀ R =
      -deriv (deriv F₀) R - ((P : ℂ) ^ 2) • F₀ R + ((R : ℂ)⁻¹ • C) * F₀ R := by rfl

/-- Sommerfeld parameter $\eta_K = d_K / (2 P)$. -/
def sommerfeldParam (d P : ℝ) : ℝ := d / (2 * P)

theorem sommerfeldParam_def (d P : ℝ) : sommerfeldParam d P = d / (2 * P) := by rfl

@[simp, grind =]
theorem sommerfeldParam_zero_left (P : ℝ) : sommerfeldParam 0 P = 0 := by
  simp [sommerfeldParam_def]

/-! ### 3. Stage-2 adiabatic perturbation and amplitude definitions -/

/-- First-order eigenvalue perturbation $d^{(1)}_K = \mathrm{Re}\bigl([\mathbb{V}^\dagger
\mathbb{L}\mathbb{V}]_{K, K}\bigr)$. -/
def firstOrderEigenvalue {ι : Type*} [Fintype ι] (V L : Matrix ι ι ℂ) (K : ι) : ℝ :=
  ((Vᴴ * L * V) K K).re

theorem firstOrderEigenvalue_def {ι : Type*} [Fintype ι] (V L : Matrix ι ι ℂ) (K : ι) :
    firstOrderEigenvalue V L K = ((Vᴴ * L * V) K K).re := by rfl

/-- First-order diagonal perturbation matrix $\mathbb{D}^{(1)} =
\mathrm{diag}(d^{(1)}_K)$. -/
def firstOrderDiagMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (V L : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ (firstOrderEigenvalue V L K : ℂ)

theorem firstOrderDiagMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) :
    firstOrderDiagMatrix V L = Matrix.diagonal fun K ↦ (firstOrderEigenvalue V L K : ℂ) := by rfl

/-- Off-diagonal adiabatic connection matrix $\mathbb{A} = \mathbb{V}^\dagger \mathbb{W}^{(1)}$
with entries $A_{N, K'} = -(1 - \delta_{N, K'}) [\mathbb{V}^\dagger \mathbb{L}\mathbb{V}]_{N, K'}
/ (d_N - d_{K'})$. -/
def adiabaticConnection {ι : Type*} [Fintype ι] [DecidableEq ι] (V L : Matrix ι ι ℂ)
    (d : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun N K' ↦
    if N = K' then 0 else -((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ)

theorem adiabaticConnection_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) :
    adiabaticConnection V L d = Matrix.of fun N K' ↦
      if N = K' then 0 else -((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem adiabaticConnection_apply_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) (K : ι) :
    adiabaticConnection V L d K K = 0 := by
  simp [adiabaticConnection_def]

theorem adiabaticConnection_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) {N K' : ι} (h : N ≠ K') :
    adiabaticConnection V L d N K' = -((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ) := by
  simp [adiabaticConnection_def, h]

/-- First-order eigenvector perturbation matrix $\mathbb{W}^{(1)} = \mathbb{V}\mathbb{A}$ with
entries $[\mathbb{W}^{(1)}]_{K, K'} = -\sum_{N \ne K'} V_{K, N}
\frac{[\mathbb{V}^\dagger\mathbb{L}\mathbb{V}]_{N, K'}}{d_N - d_{K'}}$. -/
def firstOrderUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (V L : Matrix ι ι ℂ)
    (d : ι → ℝ) : Matrix ι ι ℂ :=
  V * adiabaticConnection V L d

theorem firstOrderUnitary_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) :
    firstOrderUnitary V L d = V * adiabaticConnection V L d := by rfl

/-- Exact large-$R$ unitary adiabatic diagonalization of $\mathbb{C} + R^{-1}\mathbb{L}$ with
$1/R$ Rayleigh–Schrödinger expansions of $\mathbb{D}(R)$, $\mathbb{W}(R)$,
$\mathbb{W}^\dagger(R)\mathbb{W}'(R)$, and $\mathbb{W}^\dagger(R)\mathbb{W}''(R)$. -/
structure IsAdiabaticDiagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C L V : Matrix ι ι ℂ) (d : ι → ℝ) (W : ℝ → Matrix ι ι ℂ) (D : ℝ → ι → ℝ) : Prop where
  /-- Eventual unitarity of $\mathbb{W}(R)$ for large hyperradius $R$. -/
  eventually_unitary : ∀ᶠ R in atTop, W R ∈ Matrix.unitaryGroup ι ℂ
  /-- Eventual $C^2$ smoothness of every matrix entry of $\mathbb{W}(R)$ for large $R$. -/
  eventually_contDiff : ∀ᶠ R in atTop, ∀ K N : ι, ContDiffAt ℝ 2 (fun r ↦ W r K N) R
  /-- Exact unitary diagonalization $\mathbb{W}^\dagger(R)(\mathbb{C} + R^{-1}\mathbb{L})
  \mathbb{W}(R) = \mathbb{D}(R)$ for large $R$. -/
  eventually_diag : ∀ᶠ R in atTop,
    (W R)ᴴ * (C + (R : ℂ)⁻¹ • L) * W R = Matrix.diagonal fun K ↦ (D R K : ℂ)
  /-- Asymptotic expansion
  $\mathbb{D}(R) = \mathbb{D}^{(0)} + R^{-1}\mathbb{D}^{(1)} + O(R^{-2})$. -/
  diag_expansion :
    (fun R : ℝ ↦ Matrix.diagonal (fun K ↦ (D R K : ℂ)) -
      (Matrix.diagonal (fun K ↦ (d K : ℂ)) + (R : ℂ)⁻¹ • firstOrderDiagMatrix V L))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))
  /-- Asymptotic expansion $\mathbb{W}(R) = \mathbb{V} + R^{-1}\mathbb{W}^{(1)} + O(R^{-2})$. -/
  unitary_expansion :
    (fun R : ℝ ↦ W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))
  /-- First-derivative expansion $\mathbb{W}^\dagger(R)\mathbb{W}'(R) =
  -R^{-2}\mathbb{V}^\dagger\mathbb{W}^{(1)} + O(R^{-3})$. -/
  deriv_expansion :
    (fun R : ℝ ↦ (W R)ᴴ * deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • adiabaticConnection V L d)))
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ))
  /-- Second-derivative expansion $\mathbb{W}^\dagger(R)\mathbb{W}''(R) =
  2 R^{-3}\mathbb{V}^\dagger\mathbb{W}^{(1)} + O(R^{-4})$. -/
  deriv2_expansion :
    (fun R : ℝ ↦ (W R)ᴴ * deriv (deriv W) R - ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d))
      =O[atTop] (fun R : ℝ ↦ R ^ (-4 : ℝ))

/-- Exact adiabatic-frame ODE residual:
$\left(-\frac{d^2}{dR^2} + \frac{1}{R}\mathbb{D}(R) - P^2\right)\hat{\mathbb{F}}(R)
- 2 \mathbb{W}^\dagger(R)\mathbb{W}'(R)\hat{\mathbb{F}}'(R)
- \mathbb{W}^\dagger(R)\mathbb{W}''(R)\hat{\mathbb{F}}(R)$. -/
def transformedExactResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℝ → Matrix ι ι ℂ) (D : ℝ → ι → ℝ) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    Matrix ι ι ℂ :=
  -deriv (deriv F_hat) R - ((P : ℂ) ^ 2) • F_hat R +
    ((R : ℂ)⁻¹ • Matrix.diagonal fun K ↦ (D R K : ℂ)) * F_hat R -
    (2 : ℂ) • ((W R)ᴴ * deriv W R * deriv F_hat R) -
    (W R)ᴴ * deriv (deriv W) R * F_hat R

theorem transformedExactResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℝ → Matrix ι ι ℂ) (D : ℝ → ι → ℝ) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    transformedExactResidual W D P F_hat R =
      -deriv (deriv F_hat) R - ((P : ℂ) ^ 2) • F_hat R +
        ((R : ℂ)⁻¹ • Matrix.diagonal fun K ↦ (D R K : ℂ)) * F_hat R -
        (2 : ℂ) • ((W R)ᴴ * deriv W R * deriv F_hat R) -
        (W R)ᴴ * deriv (deriv W) R * F_hat R := by rfl

/-- Truncated $O(R^{-2})$ adiabatic-frame ODE residual:
$\left(-\frac{d^2}{dR^2} + \frac{1}{R}\mathbb{D}^{(0)} + \frac{1}{R^2}\mathbb{D}^{(1)} - P^2\right)
\hat{\mathbb{F}}(R) + \frac{2}{R^2}\mathbb{A}\hat{\mathbb{F}}'(R)$. -/
def transformedTruncatedResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    Matrix ι ι ℂ :=
  -deriv (deriv F_hat) R - ((P : ℂ) ^ 2) • F_hat R +
    ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
      (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * F_hat R +
    ((2 / (R : ℂ) ^ 2) • adiabaticConnection V L d) * deriv F_hat R

theorem transformedTruncatedResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ) (R : ℝ) :
    transformedTruncatedResidual V L d P F_hat R =
      -deriv (deriv F_hat) R - ((P : ℂ) ^ 2) • F_hat R +
        ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
          (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * F_hat R +
        ((2 / (R : ℂ) ^ 2) • adiabaticConnection V L d) * deriv F_hat R := by rfl

/-- Effective centrifugal orbital parameter $L_K = -\frac{1}{2} + \sqrt{\frac{1}{4} + d^{(1)}_K}$
solving $L_K (L_K + 1) = d^{(1)}_K$ for $d^{(1)}_K \ge 0$. -/
def effectiveOrbitalL (d1 : ℝ) : ℝ := -(1 / 2 : ℝ) + √(1 / 4 + d1)

theorem effectiveOrbitalL_def (d1 : ℝ) :
    effectiveOrbitalL d1 = -(1 / 2 : ℝ) + √(1 / 4 + d1) := by rfl

/-- First-order off-diagonal amplitude matrix $\mathbb{Z}^{(1),\mathrm{sgn}}$ with entries
$-(1 - \delta_{K, N}) \frac{(2\,\mathrm{sgn}\,P) A_{K, N}}{d_K - d_N + 2\,\mathrm{sgn}\,P}
z^{(0)}_N$ for $\mathrm{sgn} \in \{i, -i\}$. -/
def firstOrderAmplitude {ι : Type*} [DecidableEq ι] (sgn : ℂ) (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun K N ↦
    if K = N then 0
    else -((2 : ℂ) * sgn * (P : ℂ) * A K N) /
      (((d K - d N : ℝ) : ℂ) + (2 : ℂ) * sgn * (P : ℂ)) * z0 N

theorem firstOrderAmplitude_def {ι : Type*} [DecidableEq ι] (sgn : ℂ) (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) :
    firstOrderAmplitude sgn A d P z0 = Matrix.of fun K N ↦
      if K = N then 0
      else -((2 : ℂ) * sgn * (P : ℂ) * A K N) /
        (((d K - d N : ℝ) : ℂ) + (2 : ℂ) * sgn * (P : ℂ)) * z0 N := by rfl

/-- Outgoing first-order amplitude matrix $\mathbb{Z}^{(1)+}$. -/
def firstOrderAmplitudePlus {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (P : ℝ) (z0 : ι → ℂ) : Matrix ι ι ℂ :=
  firstOrderAmplitude Complex.I A d P z0

theorem firstOrderAmplitudePlus_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) :
    firstOrderAmplitudePlus A d P z0 = firstOrderAmplitude Complex.I A d P z0 := by rfl

/-- Incoming first-order amplitude matrix $\mathbb{Z}^{(1)-}$. -/
def firstOrderAmplitudeMinus {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (P : ℝ) (z0 : ι → ℂ) : Matrix ι ι ℂ :=
  firstOrderAmplitude (-Complex.I) A d P z0

theorem firstOrderAmplitudeMinus_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) :
    firstOrderAmplitudeMinus A d P z0 = firstOrderAmplitude (-Complex.I) A d P z0 := by rfl

/-- Outgoing amplitude expansion $\mathbb{Z}^+(R, P) = \mathbb{Z}^{(0)+} + R^{-1}
\mathbb{Z}^{(1)+}$. -/
def coupledAmplitudePlus {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (P : ℝ) (z0 : ι → ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal z0 + (R : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0

theorem coupledAmplitudePlus_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) :
    coupledAmplitudePlus A d P z0 R =
      Matrix.diagonal z0 + (R : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0 := by rfl

/-- Incoming amplitude expansion $\mathbb{Z}^-(R, P) = \mathbb{Z}^{(0)-} + R^{-1}
\mathbb{Z}^{(1)-}$. -/
def coupledAmplitudeMinus {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (P : ℝ) (z0 : ι → ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal z0 + (R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0

theorem coupledAmplitudeMinus_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) :
    coupledAmplitudeMinus A d P z0 R =
      Matrix.diagonal z0 + (R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0 := by rfl

end Papers.arxiv_2206_07374
