module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, Pinaki Roy, "Zero energy
   states of Dirac equation in $(2+1)$-dimensional curved spacetime", arXiv:2206.14005 (v1),
   https://arxiv.org/abs/2206.14005, DOI: https://doi.org/10.1142/S0217732322502340. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14005.CurvedDirac
public import Papers.arxiv_2206_14005.Integrals
public import Papers.arxiv_2206_14005.ZeroEnergy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Zero-Energy Dirac Solutions, Case Studies, and Joint Non-Vacuity

This module wires the covariant curved-spacetime Dirac operator (`CurvedDirac`) to the
zero-energy eigensystem and Cauchy-hypersurface normalization (`ZeroEnergy`) and evaluates the
explicit normalization constants, scaled probability densities, figure peak orderings, and
multi-mode non-degenerate witnesses for the polynomial and hyperbolic-cosine conformal factor
families (`Integrals`).

## Main declarations

* `Papers.arxiv_2206_14005.diracOp_zeroEnergyState_eq_zero`,
  `Papers.arxiv_2206_14005.diracOpEM_zeroEnergyState_eq_zero`,
  `Papers.arxiv_2206_14005.diracOp_zeroEnergyStateAlt_eq_zero`: full `(2+1)`-dimensional
  curved Dirac equation solution theorems for `zeroEnergyState`, its electromagnetic
  pure-scalar coupling `diracOpEM`, and the nonsingular `zeroEnergySpinorAlt` branch.
* `Papers.arxiv_2206_14005.zeroEnergyState_periodic_y_iff`: exact equivalence between
  `L`-periodicity in `y` and momentum quantization `k_y L = 2 π m`.
* `Papers.arxiv_2206_14005.zeroEnergyState_full_solution`,
  `Papers.arxiv_2206_14005.zeroEnergyState_poly_solution`,
  `Papers.arxiv_2206_14005.zeroEnergyState_cosh_solution`: unified normalized Dirac solution
  theorems for general positive differentiable conformal factors and both paper families.
* `Papers.arxiv_2206_14005.normalizationConst_poly_one`,
  `Papers.arxiv_2206_14005.normalizationConst_poly_two`,
  `Papers.arxiv_2206_14005.normalizationConst_poly_three`,
  `Papers.arxiv_2206_14005.normalizationConst_poly_general_one`,
  `Papers.arxiv_2206_14005.normalizationConst_poly_general_two`,
  `Papers.arxiv_2206_14005.normalizationConst_poly_general_three`: exact normalization
  constants `N_1, N_2, N_3` for `Ω(x) = x^(2n) + 1` and general `Ω(x) = ω x^(2n) + c`
  (`ω, c > 0`, `n = 1, 2, 3`).
* `Papers.arxiv_2206_14005.scaledProbDensity_poly_one`,
  `Papers.arxiv_2206_14005.scaledProbDensity_poly_two`,
  `Papers.arxiv_2206_14005.scaledProbDensity_poly_three`,
  `Papers.arxiv_2206_14005.fig1_scaledProbDensity_properties`: explicit scaled probability
  densities `P(x)` and peak properties for `Ω(x) = x^(2n) + 1`.
* `Papers.arxiv_2206_14005.normalizationConst_cosh_one`,
  `Papers.arxiv_2206_14005.normalizationConst_cosh_two`,
  `Papers.arxiv_2206_14005.normalizationConst_cosh_three`,
  `Papers.arxiv_2206_14005.normalizationConst_cosh_general_one`,
  `Papers.arxiv_2206_14005.normalizationConst_cosh_general_two`,
  `Papers.arxiv_2206_14005.normalizationConst_cosh_general_three`: exact normalization
  constants `N_1, N_2, N_3` for `Ω(x) = cosh(x)^n` and general `Ω(x) = cosh(α x)^n`
  (`α ≠ 0`, `n = 1, 2, 3`).
* `Papers.arxiv_2206_14005.scaledProbDensity_cosh_one`,
  `Papers.arxiv_2206_14005.scaledProbDensity_cosh_two`,
  `Papers.arxiv_2206_14005.scaledProbDensity_cosh_three`,
  `Papers.arxiv_2206_14005.fig2_scaledProbDensity_properties`: explicit scaled probability
  densities `P(x)` and peak properties for `Ω(x) = cosh(x)^n`.
* `Papers.arxiv_2206_14005.joint_nonvacuity_massive_witness`: concrete non-degenerate massive
  six-state witness satisfying every standing and local hypothesis simultaneously.

## Source correspondence

* `HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`), Section 3:
  - End-to-end curved Dirac solutions and `y`-periodic boundary condition `k_y L = 2 π m`.
  - Case 1 (`Ω(x) = ω x^(2n) + c`, `c = ω = 1`, `n = 1, 2, 3`): Eq. (26) and Fig. 1.
  - Case 2 (`Ω(x) = cosh^n(α x)`, `α = 1`, `n = 1, 2, 3`): Eq. (27) and Fig. 2.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2206_14005

/-! ### 1. End-to-End Curved Dirac Solution Wiring and `y`-Periodicity -/

/-- Any constructed zero-energy state `Ψ_σ` satisfies the full `(2+1)`-dimensional curved-space
Dirac equation `[i γ^μ (∂_μ + Γ_μ) - γ^0 V(x) - M] Ψ_σ = 0` with `V(x) = k_v Ω(x)` whenever
`Ω` is strictly positive and differentiable, `M ≠ k_v`, and `σ² = 1`. -/
theorem diracOp_zeroEnergyState_eq_zero {Ω : ℝ → ℝ} (hΩ_pos : ∀ x : ℝ, 0 < Ω x)
    (hΩ_diff : Differentiable ℝ Ω) {ky M kv σ N : ℝ} (hM : M ≠ kv) (hσ : σ ^ 2 = 1)
    (p : Fin 3 → ℝ) :
    diracOp Ω (fun u ↦ kv * Ω u) M (zeroEnergyState Ω ky M kv σ N) p = 0 := by
  let ψ₀ : ℝ → Fin 2 → ℂ :=
    fun x ↦ zeroEnergySpatialFactor Ω ky M kv σ x • zeroEnergySpinor ky M kv σ
  let ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ (N : ℂ) • ψ₀ x
  have hstate : zeroEnergyState Ω ky M kv σ N = separationAnsatz Ω 0 ky ψ₁ := by
    ext q i
    simp only [zeroEnergyState_def, separationAnsatz_apply, Pi.smul_apply, smul_eq_mul,
      ψ₁, ψ₀]
    ring
  have hψ₀_deriv : ∀ x : ℝ,
      HasDerivAt ψ₀
        ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
          zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinor ky M kv σ) x :=
    fun x ↦ (hasDerivAt_zeroEnergySpatialFactor hΩ_diff.continuous ky M kv σ x).smul_const _
  have hψ₁_deriv : ∀ x : ℝ,
      HasDerivAt ψ₁
        ((N : ℂ) • ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
          zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinor ky M kv σ)) x :=
    fun x ↦ (hψ₀_deriv x).const_smul (N : ℂ)
  have hderiv_eq : deriv ψ₁ (p 1) = (N : ℂ) • deriv ψ₀ (p 1) := by
    rw [(hψ₁_deriv (p 1)).deriv, (hψ₀_deriv (p 1)).deriv]
  have hred1 : reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₁ (p 1) = 0 := by
    have h0 := reduced1DOp_zeroEnergyState_eq_zero hΩ_diff.continuous (ky := ky) hM hσ (p 1)
    change reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₀ (p 1) = 0 at h0
    have hscale : reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₁ (p 1) =
        (N : ℂ) • reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₀ (p 1) := by
      rw [reduced1DOp_def, reduced1DOp_def, hderiv_eq]
      dsimp only [ψ₁]
      simp only [Matrix.mulVec_smul, smul_add, smul_sub, smul_smul]
      congr 1
      · congr 1
        · congr 1
          · rw [mul_comm (-Complex.I) (N : ℂ)]
          · rw [mul_comm ((ky * Ω (p 1) : ℝ) : ℂ) (N : ℂ)]
        · rw [mul_comm ((M * Ω (p 1) : ℝ) : ℂ) (N : ℂ)]
      · rw [mul_comm ((kv * Ω (p 1) - 0 : ℝ) : ℂ) (N : ℂ)]
    rw [hscale, h0, smul_zero]
  rw [hstate]
  exact (diracOp_separationAnsatz_eq_zero_iff (hΩ_pos (p 1)) (hΩ_diff (p 1))
    (hψ₁_deriv (p 1)).differentiableAt).mpr hred1

/-- Any constructed zero-energy state `Ψ_σ` satisfies the electromagnetic curved-space Dirac
equation `diracOpEM Ω e A M Ψ_σ = 0` for the pure-scalar coupling
`e A_μ(p) = (k_v Ω(p 1), 0, 0)`. -/
theorem diracOpEM_zeroEnergyState_eq_zero {Ω : ℝ → ℝ} (hΩ_pos : ∀ x : ℝ, 0 < Ω x)
    (hΩ_diff : Differentiable ℝ Ω) {e M kv ky σ N : ℝ} {A : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hA0 : ∀ p, e * A p 0 = kv * Ω (p 1)) (hA1 : ∀ p, e * A p 1 = 0)
    (hA2 : ∀ p, e * A p 2 = 0) (hM : M ≠ kv) (hσ : σ ^ 2 = 1) (p : Fin 3 → ℝ) :
    diracOpEM Ω e A M (zeroEnergyState Ω ky M kv σ N) p = 0 := by
  rw [diracOpEM_pureScalar_eq_diracOp (V := fun u ↦ kv * Ω u) (hA0 p) (hA1 p) (hA2 p)]
  exact diracOp_zeroEnergyState_eq_zero hΩ_pos hΩ_diff hM hσ p

/-- Using the nonsingular spinor `zeroEnergySpinorAlt`, the rescaled separation ansatz solves the
full `(2+1)`-dimensional curved-space Dirac equation whenever `Ω` is strictly positive and
differentiable and `σ² = 1`, without requiring `M ≠ k_v`. -/
theorem diracOp_zeroEnergyStateAlt_eq_zero {Ω : ℝ → ℝ} (hΩ_pos : ∀ x : ℝ, 0 < Ω x)
    (hΩ_diff : Differentiable ℝ Ω) {ky M kv σ N : ℝ} (hσ : σ ^ 2 = 1) (p : Fin 3 → ℝ) :
    diracOp Ω (fun u ↦ kv * Ω u) M
      ((N : ℂ) • separationAnsatz Ω 0 ky
        (fun x ↦ zeroEnergySpatialFactor Ω ky M kv σ x • zeroEnergySpinorAlt ky M kv σ))
      p = 0 := by
  let ψ₀ : ℝ → Fin 2 → ℂ :=
    fun x ↦ zeroEnergySpatialFactor Ω ky M kv σ x • zeroEnergySpinorAlt ky M kv σ
  let ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ (N : ℂ) • ψ₀ x
  have hstate : (N : ℂ) • separationAnsatz Ω 0 ky ψ₀ = separationAnsatz Ω 0 ky ψ₁ := by
    ext q i
    simp only [separationAnsatz_apply, Pi.smul_apply, smul_eq_mul, ψ₁, ψ₀]
    ring
  have hψ₀_deriv : ∀ x : ℝ,
      HasDerivAt ψ₀
        ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
          zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinorAlt ky M kv σ) x :=
    fun x ↦ (hasDerivAt_zeroEnergySpatialFactor hΩ_diff.continuous ky M kv σ x).smul_const _
  have hψ₁_deriv : ∀ x : ℝ,
      HasDerivAt ψ₁
        ((N : ℂ) • ((-zeroEnergyEigval ky M kv σ * (Ω x : ℂ) *
          zeroEnergySpatialFactor Ω ky M kv σ x) • zeroEnergySpinorAlt ky M kv σ)) x :=
    fun x ↦ (hψ₀_deriv x).const_smul (N : ℂ)
  have hderiv_eq : deriv ψ₁ (p 1) = (N : ℂ) • deriv ψ₀ (p 1) := by
    rw [(hψ₁_deriv (p 1)).deriv, (hψ₀_deriv (p 1)).deriv]
  have hred1 : reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₁ (p 1) = 0 := by
    have h0 := reduced1DOp_zeroEnergyStateAlt_eq_zero hΩ_diff.continuous (ky := ky) (M := M)
      (kv := kv) hσ (p 1)
    change reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₀ (p 1) = 0 at h0
    have hscale : reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₁ (p 1) =
        (N : ℂ) • reduced1DOp Ω (fun u ↦ kv * Ω u) M 0 ky ψ₀ (p 1) := by
      rw [reduced1DOp_def, reduced1DOp_def, hderiv_eq]
      dsimp only [ψ₁]
      simp only [Matrix.mulVec_smul, smul_add, smul_sub, smul_smul]
      congr 1
      · congr 1
        · congr 1
          · rw [mul_comm (-Complex.I) (N : ℂ)]
          · rw [mul_comm ((ky * Ω (p 1) : ℝ) : ℂ) (N : ℂ)]
        · rw [mul_comm ((M * Ω (p 1) : ℝ) : ℂ) (N : ℂ)]
      · rw [mul_comm ((kv * Ω (p 1) - 0 : ℝ) : ℂ) (N : ℂ)]
    rw [hscale, h0, smul_zero]
  rw [hstate]
  exact (diracOp_separationAnsatz_eq_zero_iff (hΩ_pos (p 1)) (hΩ_diff (p 1))
    (hψ₁_deriv (p 1)).differentiableAt).mpr hred1

/-- A nonzero zero-energy state `Ψ_σ(t, x, y)` satisfies the periodic boundary condition
`Ψ_σ(t, x, y + L) = Ψ_σ(t, x, y)` if and only if `k_y L = 2 π m` for some `m : ℤ`. -/
theorem zeroEnergyState_periodic_y_iff {Ω : ℝ → ℝ} {x : ℝ} (hΩ : 0 < Ω x)
    {ky M kv σ N L t y : ℝ} (hN : N ≠ 0) :
    zeroEnergyState Ω ky M kv σ N ![t, x, y + L] =
        zeroEnergyState Ω ky M kv σ N ![t, x, y] ↔
      ∃ m : ℤ, ky * L = 2 * Real.pi * (m : ℝ) := by
  have hp0 : (![t, x, y + L] : Fin 3 → ℝ) 0 = t := rfl
  have hp1 : (![t, x, y + L] : Fin 3 → ℝ) 1 = x := rfl
  have hp2 : (![t, x, y + L] : Fin 3 → ℝ) 2 = y + L := rfl
  have hq0 : (![t, x, y] : Fin 3 → ℝ) 0 = t := rfl
  have hq1 : (![t, x, y] : Fin 3 → ℝ) 1 = x := rfl
  have hq2 : (![t, x, y] : Fin 3 → ℝ) 2 = y := rfl
  have hshift :
      Complex.exp (Complex.I * ((-0 * t + ky * (y + L) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · intro hper
    have hcomp := congrFun hper 0
    simp only [zeroEnergyState_def, separationAnsatz_apply, Pi.smul_apply, smul_eq_mul,
      hp0, hp1, hp2, hq0, hq1, hq2, zeroEnergySpinor_zero, mul_one, hshift] at hcomp
    have hfac :
        ((N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
          zeroEnergySpatialFactor Ω ky M kv σ x) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hN)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hΩ).ne')))
        (Complex.exp_ne_zero _)) ?_
      rw [zeroEnergySpatialFactor_apply]
      exact Complex.exp_ne_zero _
    have hexp_eq :
        Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) *
            ((N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
              zeroEnergySpatialFactor Ω ky M kv σ x) =
          1 * ((N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
            zeroEnergySpatialFactor Ω ky M kv σ x) := by
      calc Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) *
            ((N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
              zeroEnergySpatialFactor Ω ky M kv σ x)
          = (N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
                zeroEnergySpatialFactor Ω ky M kv σ x) := by ring
        _ = (N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
                zeroEnergySpatialFactor Ω ky M kv σ x) := by
              simpa [mul_assoc] using hcomp
        _ = 1 * ((N : ℂ) * (((Real.sqrt (Ω x))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-0 * t + ky * y : ℝ) : ℂ)) *
              zeroEnergySpatialFactor Ω ky M kv σ x) := by ring
    have hexp1 : Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) = 1 :=
      mul_right_cancel₀ hfac hexp_eq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    simp at him
    linarith
  · rintro ⟨m, hm⟩
    have hexp1 : Complex.exp (Complex.I * ((ky * L : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((ky * L : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hm]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    ext i
    simp only [zeroEnergyState_def, separationAnsatz_apply, Pi.smul_apply, smul_eq_mul,
      hp0, hp1, hp2, hq0, hq1, hq2, hshift, hexp1, one_mul]

/-- Unified normalized zero-energy solution theorem for any strictly positive differentiable
conformal factor `Ω` with `0 < ∫ Ω⁻¹`. -/
theorem zeroEnergyState_full_solution {Ω : ℝ → ℝ} (hΩ_pos : ∀ x : ℝ, 0 < Ω x)
    (hΩ_diff : Differentiable ℝ Ω) (hI : 0 < ∫ u : ℝ, (Ω u)⁻¹)
    {L M kv ky σ : ℝ} (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2)
    (hσ : σ ^ 2 = 1) :
    let N := normalizationConst Ω M kv L
    let Ψ := zeroEnergyState Ω ky M kv σ N
    0 < N ∧
      (∀ p : Fin 3 → ℝ, diracOp Ω (fun u ↦ kv * Ω u) M Ψ p = 0) ∧
      (∀ t : ℝ, cauchyNormSq Ω L Ψ t = 1) ∧
      (∀ t y : ℝ, ∫ x : ℝ, scaledProbDensity Ω L Ψ t x y = 1) := by
  have hMne : M ≠ kv := fun h ↦ by rw [h] at hM; exact lt_irrefl _ hM
  refine ⟨normalizationConst_pos hL hI hM, ?_, ?_, ?_⟩
  · intro p
    exact diracOp_zeroEnergyState_eq_zero hΩ_pos hΩ_diff hMne hσ p
  · intro t
    exact cauchyNormSq_zeroEnergyState hΩ_pos hI hL hM hκ hσ
  · intro t y
    exact integral_scaledProbDensity_eq_one hΩ_pos hL hI hM hκ hσ

/-- Unified normalized zero-energy solution theorem for Case 1 (`Ω(x) = ω x^(2n) + c`) with
`ω, c > 0` and `n ≥ 1`. -/
theorem zeroEnergyState_poly_solution {ω c L M kv ky σ : ℝ} {n : ℕ}
    (hω : 0 < ω) (hc : 0 < c) (hn : 1 ≤ n) (hL : 0 < L) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    let Ω := polyConformalFactor ω c n
    let N := normalizationConst Ω M kv L
    let Ψ := zeroEnergyState Ω ky M kv σ N
    0 < N ∧
      (∀ p : Fin 3 → ℝ, diracOp Ω (fun u ↦ kv * Ω u) M Ψ p = 0) ∧
      (∀ t : ℝ, cauchyNormSq Ω L Ψ t = 1) ∧
      (∀ t y : ℝ, ∫ x : ℝ, scaledProbDensity Ω L Ψ t x y = 1) :=
  zeroEnergyState_full_solution (polyConformalFactor_pos hω hc n)
    (differentiable_polyConformalFactor ω c n) (integral_inv_polyConformalFactor_pos hω hc hn)
    hL hM hκ hσ

/-- Unified normalized zero-energy solution theorem for Case 2 (`Ω(x) = cosh(α x)^n`) with
`α ≠ 0` and `n ≥ 1`. -/
theorem zeroEnergyState_cosh_solution {α L M kv ky σ : ℝ} {n : ℕ}
    (hα : α ≠ 0) (hn : 1 ≤ n) (hL : 0 < L) (hM : M ^ 2 < kv ^ 2)
    (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    let Ω := coshConformalFactor α n
    let N := normalizationConst Ω M kv L
    let Ψ := zeroEnergyState Ω ky M kv σ N
    0 < N ∧
      (∀ p : Fin 3 → ℝ, diracOp Ω (fun u ↦ kv * Ω u) M Ψ p = 0) ∧
      (∀ t : ℝ, cauchyNormSq Ω L Ψ t = 1) ∧
      (∀ t y : ℝ, ∫ x : ℝ, scaledProbDensity Ω L Ψ t x y = 1) :=
  zeroEnergyState_full_solution (coshConformalFactor_pos α n)
    (differentiable_coshConformalFactor α n) (integral_inv_coshConformalFactor_pos hα hn)
    hL hM hκ hσ

/-! ### 2. Case 1: Polynomial Conformal Factors `Ω(x) = x^(2n) + 1` (`n = 1, 2, 3`) -/

/-- Exact Case 1 normalization constant for `n = 1`: `N₁ = √((k_v - M) / (2 π L k_v))`. -/
theorem normalizationConst_poly_one (M kv L : ℝ) :
    normalizationConst (polyConformalFactor 1 1 1) M kv L =
      Real.sqrt ((kv - M) / (2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_one]
  congr 1
  ring

/-- Exact Case 1 normalization constant for `n = 2`: `N₂ = √((k_v - M) / (√2 π L k_v))`. -/
theorem normalizationConst_poly_two (M kv L : ℝ) :
    normalizationConst (polyConformalFactor 1 1 2) M kv L =
      Real.sqrt ((kv - M) / (Real.sqrt 2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_two]
  congr 1
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- Exact Case 1 normalization constant for `n = 3`: `N₃ = √(3 (k_v - M) / (4 π L k_v))`. -/
theorem normalizationConst_poly_three (M kv L : ℝ) :
    normalizationConst (polyConformalFactor 1 1 3) M kv L =
      Real.sqrt (3 * (kv - M) / (4 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_three]
  congr 1
  ring

/-- General Case 1 normalization constant for `n = 1` (`Ω(x) = ω x² + c`, `ω, c > 0`):
`N₁ = √((k_v - M) √(ω c) / (2 π L k_v))`. -/
theorem normalizationConst_poly_general_one {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) (M kv L : ℝ) :
    normalizationConst (polyConformalFactor ω c 1) M kv L =
      Real.sqrt ((kv - M) * Real.sqrt (ω * c) / (2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_general_one hω hc]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  congr 1
  ring

/-- General Case 1 normalization constant for `n = 2` (`Ω(x) = ω x⁴ + c`, `ω, c > 0`):
`N₂ = √((k_v - M) √2 c (ω / c)^(1/4) / (2 π L k_v))`. -/
theorem normalizationConst_poly_general_two {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) (M kv L : ℝ) :
    normalizationConst (polyConformalFactor ω c 2) M kv L =
      Real.sqrt ((kv - M) * (Real.sqrt 2 * c * (ω / c) ^ ((1 : ℝ) / 4)) /
        (2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_general_two hω hc]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  congr 1
  ring

/-- General Case 1 normalization constant for `n = 3` (`Ω(x) = ω x⁶ + c`, `ω, c > 0`):
`N₃ = √(3 (k_v - M) c (ω / c)^(1/6) / (4 π L k_v))`. -/
theorem normalizationConst_poly_general_three {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) (M kv L : ℝ) :
    normalizationConst (polyConformalFactor ω c 3) M kv L =
      Real.sqrt (3 * (kv - M) * (c * (ω / c) ^ ((1 : ℝ) / 6)) /
        (4 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_polyConformalFactor_general_three hω hc]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  congr 1 <;> ring

/-- Normalized scaled probability density for Case 1 at `n = 1`:
`P₁(x) = (π (x² + 1))⁻¹`. -/
theorem scaledProbDensity_poly_one {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (polyConformalFactor 1 1 1) L
        (zeroEnergyState (polyConformalFactor 1 1 1) ky M kv σ
          (normalizationConst (polyConformalFactor 1 1 1) M kv L)) t x y =
      (Real.pi * (x ^ 2 + 1))⁻¹ := by
  have hI : 0 < ∫ u : ℝ, (polyConformalFactor 1 1 1 u)⁻¹ := by
    rw [integral_inv_polyConformalFactor_one]
    exact Real.pi_pos
  rw [scaledProbDensity_normalized_eq (polyConformalFactor_pos one_pos one_pos 1 x)
    hL hI hM hκ hσ, integral_inv_polyConformalFactor_one]
  simp [polyConformalFactor_apply, mul_comm]

/-- Normalized scaled probability density for Case 1 at `n = 2`:
`P₂(x) = √2 / (π (x⁴ + 1))`. -/
theorem scaledProbDensity_poly_two {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (polyConformalFactor 1 1 2) L
        (zeroEnergyState (polyConformalFactor 1 1 2) ky M kv σ
          (normalizationConst (polyConformalFactor 1 1 2) M kv L)) t x y =
      Real.sqrt 2 / (Real.pi * (x ^ 4 + 1)) := by
  have hI : 0 < ∫ u : ℝ, (polyConformalFactor 1 1 2 u)⁻¹ :=
    integral_inv_polyConformalFactor_pos one_pos one_pos (by omega)
  rw [scaledProbDensity_normalized_eq (polyConformalFactor_pos one_pos one_pos 2 x)
    hL hI hM hκ hσ, integral_inv_polyConformalFactor_two]
  simp only [polyConformalFactor_apply, one_mul, show (2 * 2 : ℕ) = 4 by norm_num]
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpoly : x ^ 4 + 1 ≠ 0 := by positivity
  field_simp

/-- Normalized scaled probability density for Case 1 at `n = 3`:
`P₃(x) = 3 / (2 π (x⁶ + 1))`. -/
theorem scaledProbDensity_poly_three {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (polyConformalFactor 1 1 3) L
        (zeroEnergyState (polyConformalFactor 1 1 3) ky M kv σ
          (normalizationConst (polyConformalFactor 1 1 3) M kv L)) t x y =
      3 / (2 * Real.pi * (x ^ 6 + 1)) := by
  have hI : 0 < ∫ u : ℝ, (polyConformalFactor 1 1 3 u)⁻¹ :=
    integral_inv_polyConformalFactor_pos one_pos one_pos (by omega)
  rw [scaledProbDensity_normalized_eq (polyConformalFactor_pos one_pos one_pos 3 x)
    hL hI hM hκ hσ, integral_inv_polyConformalFactor_three]
  simp only [polyConformalFactor_apply, one_mul, show (2 * 3 : ℕ) = 6 by norm_num]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpoly : x ^ 6 + 1 ≠ 0 := by positivity
  field_simp

/-- Qualitative and peak properties of the Case 1 scaled densities `P_1, P_2, P_3` shown in
Figure 1: positivity, evenness (`P(-x) = P(x)`), maximum at `x = 0`, and strict ordering
`P_1(0) < P_2(0) < P_3(0)`. -/
theorem fig1_scaledProbDensity_properties {L M kv ky σ t y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    let P1 := fun x ↦ scaledProbDensity (polyConformalFactor 1 1 1) L
      (zeroEnergyState (polyConformalFactor 1 1 1) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 1) M kv L)) t x y
    let P2 := fun x ↦ scaledProbDensity (polyConformalFactor 1 1 2) L
      (zeroEnergyState (polyConformalFactor 1 1 2) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 2) M kv L)) t x y
    let P3 := fun x ↦ scaledProbDensity (polyConformalFactor 1 1 3) L
      (zeroEnergyState (polyConformalFactor 1 1 3) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 3) M kv L)) t x y
    (∀ x : ℝ, 0 < P1 x ∧ 0 < P2 x ∧ 0 < P3 x) ∧
      (∀ x : ℝ, P1 (-x) = P1 x ∧ P2 (-x) = P2 x ∧ P3 (-x) = P3 x) ∧
      (∀ x : ℝ, P1 x ≤ P1 0 ∧ P2 x ≤ P2 0 ∧ P3 x ≤ P3 0) ∧
      (P1 0 < P2 0 ∧ P2 0 < P3 0) := by
  have h1 : ∀ x : ℝ, scaledProbDensity (polyConformalFactor 1 1 1) L
      (zeroEnergyState (polyConformalFactor 1 1 1) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 1) M kv L)) t x y =
      (Real.pi * (x ^ 2 + 1))⁻¹ := fun x ↦ scaledProbDensity_poly_one hL hM hκ hσ
  have h2 : ∀ x : ℝ, scaledProbDensity (polyConformalFactor 1 1 2) L
      (zeroEnergyState (polyConformalFactor 1 1 2) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 2) M kv L)) t x y =
      Real.sqrt 2 / (Real.pi * (x ^ 4 + 1)) := fun x ↦ scaledProbDensity_poly_two hL hM hκ hσ
  have h3 : ∀ x : ℝ, scaledProbDensity (polyConformalFactor 1 1 3) L
      (zeroEnergyState (polyConformalFactor 1 1 3) ky M kv σ
        (normalizationConst (polyConformalFactor 1 1 3) M kv L)) t x y =
      3 / (2 * Real.pi * (x ^ 6 + 1)) := fun x ↦ scaledProbDensity_poly_three hL hM hκ hσ
  simp_rw [h1, h2, h3]
  refine ⟨fun x ↦ ⟨?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact inv_pos.mpr (mul_pos Real.pi_pos (by positivity))
  · exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos Real.pi_pos (by positivity))
  · exact div_pos (by norm_num) (mul_pos (mul_pos two_pos Real.pi_pos) (by positivity))
  · ring
  · ring
  · ring
  · rw [zero_pow (by norm_num), zero_add, mul_one]
    exact inv_anti₀ Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le (by linarith [sq_nonneg x]))
  · rw [zero_pow (by norm_num), zero_add, mul_one]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) Real.pi_pos
      (le_mul_of_one_le_right Real.pi_pos.le (by linarith [pow_nonneg (sq_nonneg x) 2]))
  · rw [zero_pow (by norm_num), zero_add, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos two_pos Real.pi_pos)
      (le_mul_of_one_le_right (mul_pos two_pos Real.pi_pos).le
        (by linarith [show 0 ≤ x ^ 6 from Even.pow_nonneg (by decide) x]))
  · have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    rw [zero_pow (by norm_num), zero_add, mul_one, zero_pow (by norm_num), zero_add, mul_one,
      ← one_div]
    exact div_lt_div_of_pos_right hlt Real.pi_pos
  · have hlt : Real.sqrt 2 < (3 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [zero_pow (by norm_num), zero_add, mul_one, zero_pow (by norm_num), zero_add, mul_one,
      show 3 / (2 * Real.pi) = (3 / 2) / Real.pi by ring]
    exact div_lt_div_of_pos_right hlt Real.pi_pos

/-! ### 3. Case 2: Hyperbolic-Cosine Conformal Factors `Ω(x) = cosh(x)^n` (`n = 1, 2, 3`) -/

/-- Exact Case 2 normalization constant for `n = 1`: `N₁ = √((k_v - M) / (2 π L k_v))`. -/
theorem normalizationConst_cosh_one (M kv L : ℝ) :
    normalizationConst (coshConformalFactor 1 1) M kv L =
      Real.sqrt ((kv - M) / (2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_one]
  congr 1
  ring

/-- Exact Case 2 normalization constant for `n = 2`: `N₂ = √((k_v - M) / (4 L k_v))`. -/
theorem normalizationConst_cosh_two (M kv L : ℝ) :
    normalizationConst (coshConformalFactor 1 2) M kv L =
      Real.sqrt ((kv - M) / (4 * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_two]
  congr 1
  ring

/-- Exact Case 2 normalization constant for `n = 3`: `N₃ = √((k_v - M) / (π L k_v))`. -/
theorem normalizationConst_cosh_three (M kv L : ℝ) :
    normalizationConst (coshConformalFactor 1 3) M kv L =
      Real.sqrt ((kv - M) / (Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_three]
  congr 1
  ring

/-- General Case 2 normalization constant for `n = 1` (`Ω(x) = cosh(α x)`, `α ≠ 0`):
`N₁ = √((k_v - M) |α| / (2 π L k_v))`. -/
theorem normalizationConst_cosh_general_one {α : ℝ} (hα : α ≠ 0) (M kv L : ℝ) :
    normalizationConst (coshConformalFactor α 1) M kv L =
      Real.sqrt ((kv - M) * |α| / (2 * Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_general_one hα]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  congr 1
  ring

/-- General Case 2 normalization constant for `n = 2` (`Ω(x) = cosh(α x)²`, `α ≠ 0`):
`N₂ = √((k_v - M) |α| / (4 L k_v))`. -/
theorem normalizationConst_cosh_general_two {α : ℝ} (hα : α ≠ 0) (M kv L : ℝ) :
    normalizationConst (coshConformalFactor α 2) M kv L =
      Real.sqrt ((kv - M) * |α| / (4 * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_general_two hα]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  congr 1
  ring

/-- General Case 2 normalization constant for `n = 3` (`Ω(x) = cosh(α x)³`, `α ≠ 0`):
`N₃ = √((k_v - M) |α| / (π L k_v))`. -/
theorem normalizationConst_cosh_general_three {α : ℝ} (hα : α ≠ 0) (M kv L : ℝ) :
    normalizationConst (coshConformalFactor α 3) M kv L =
      Real.sqrt ((kv - M) * |α| / (Real.pi * L * kv)) := by
  rw [normalizationConst_def, integral_inv_coshConformalFactor_general_three hα]
  congr 1
  rw [mul_div_assoc', div_div_eq_mul_div]
  have h2 : (kv - M) * (2 * |α|) / (2 * kv * L * Real.pi) =
      (2 * ((kv - M) * |α|)) / (2 * (Real.pi * L * kv)) := by
    congr 1 <;> ring
  rw [h2, mul_div_mul_left _ _ two_ne_zero]

/-- Normalized scaled probability density for Case 2 at `n = 1`:
`P₁(x) = (π cosh x)⁻¹`. -/
theorem scaledProbDensity_cosh_one {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (coshConformalFactor 1 1) L
        (zeroEnergyState (coshConformalFactor 1 1) ky M kv σ
          (normalizationConst (coshConformalFactor 1 1) M kv L)) t x y =
      (Real.pi * Real.cosh x)⁻¹ := by
  have hI : 0 < ∫ u : ℝ, (coshConformalFactor 1 1 u)⁻¹ :=
    integral_inv_coshConformalFactor_pos one_ne_zero (by omega)
  rw [scaledProbDensity_normalized_eq (coshConformalFactor_pos 1 1 x)
    hL hI hM hκ hσ, integral_inv_coshConformalFactor_one]
  simp [coshConformalFactor_apply, mul_comm]

/-- Normalized scaled probability density for Case 2 at `n = 2`:
`P₂(x) = (2 cosh(x)²)⁻¹`. -/
theorem scaledProbDensity_cosh_two {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (coshConformalFactor 1 2) L
        (zeroEnergyState (coshConformalFactor 1 2) ky M kv σ
          (normalizationConst (coshConformalFactor 1 2) M kv L)) t x y =
      (2 * Real.cosh x ^ 2)⁻¹ := by
  have hI : 0 < ∫ u : ℝ, (coshConformalFactor 1 2 u)⁻¹ :=
    integral_inv_coshConformalFactor_pos one_ne_zero (by omega)
  rw [scaledProbDensity_normalized_eq (coshConformalFactor_pos 1 2 x)
    hL hI hM hκ hσ, integral_inv_coshConformalFactor_two]
  simp [coshConformalFactor_apply, mul_comm]

/-- Normalized scaled probability density for Case 2 at `n = 3`:
`P₃(x) = 2 / (π cosh(x)³)`. -/
theorem scaledProbDensity_cosh_three {L M kv ky σ t x y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    scaledProbDensity (coshConformalFactor 1 3) L
        (zeroEnergyState (coshConformalFactor 1 3) ky M kv σ
          (normalizationConst (coshConformalFactor 1 3) M kv L)) t x y =
      2 / (Real.pi * Real.cosh x ^ 3) := by
  have hI : 0 < ∫ u : ℝ, (coshConformalFactor 1 3 u)⁻¹ :=
    integral_inv_coshConformalFactor_pos one_ne_zero (by omega)
  rw [scaledProbDensity_normalized_eq (coshConformalFactor_pos 1 3 x)
    hL hI hM hκ hσ, integral_inv_coshConformalFactor_three]
  simp only [coshConformalFactor_apply, one_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hc : Real.cosh x ^ 3 ≠ 0 := pow_ne_zero 3 (Real.cosh_pos x).ne'
  field_simp

/-- Qualitative and peak properties of the Case 2 scaled densities `P_1, P_2, P_3` shown in
Figure 2: positivity, evenness (`P(-x) = P(x)`), maximum at `x = 0`, and strict ordering
`P_1(0) < P_2(0) < P_3(0)`. -/
theorem fig2_scaledProbDensity_properties {L M kv ky σ t y : ℝ}
    (hL : 0 < L) (hM : M ^ 2 < kv ^ 2) (hκ : ky ^ 2 + M ^ 2 ≤ kv ^ 2) (hσ : σ ^ 2 = 1) :
    let P1 := fun x ↦ scaledProbDensity (coshConformalFactor 1 1) L
      (zeroEnergyState (coshConformalFactor 1 1) ky M kv σ
        (normalizationConst (coshConformalFactor 1 1) M kv L)) t x y
    let P2 := fun x ↦ scaledProbDensity (coshConformalFactor 1 2) L
      (zeroEnergyState (coshConformalFactor 1 2) ky M kv σ
        (normalizationConst (coshConformalFactor 1 2) M kv L)) t x y
    let P3 := fun x ↦ scaledProbDensity (coshConformalFactor 1 3) L
      (zeroEnergyState (coshConformalFactor 1 3) ky M kv σ
        (normalizationConst (coshConformalFactor 1 3) M kv L)) t x y
    (∀ x : ℝ, 0 < P1 x ∧ 0 < P2 x ∧ 0 < P3 x) ∧
      (∀ x : ℝ, P1 (-x) = P1 x ∧ P2 (-x) = P2 x ∧ P3 (-x) = P3 x) ∧
      (∀ x : ℝ, P1 x ≤ P1 0 ∧ P2 x ≤ P2 0 ∧ P3 x ≤ P3 0) ∧
      (P1 0 < P2 0 ∧ P2 0 < P3 0) := by
  have h1 : ∀ x : ℝ, scaledProbDensity (coshConformalFactor 1 1) L
      (zeroEnergyState (coshConformalFactor 1 1) ky M kv σ
        (normalizationConst (coshConformalFactor 1 1) M kv L)) t x y =
      (Real.pi * Real.cosh x)⁻¹ := fun x ↦ scaledProbDensity_cosh_one hL hM hκ hσ
  have h2 : ∀ x : ℝ, scaledProbDensity (coshConformalFactor 1 2) L
      (zeroEnergyState (coshConformalFactor 1 2) ky M kv σ
        (normalizationConst (coshConformalFactor 1 2) M kv L)) t x y =
      (2 * Real.cosh x ^ 2)⁻¹ := fun x ↦ scaledProbDensity_cosh_two hL hM hκ hσ
  have h3 : ∀ x : ℝ, scaledProbDensity (coshConformalFactor 1 3) L
      (zeroEnergyState (coshConformalFactor 1 3) ky M kv σ
        (normalizationConst (coshConformalFactor 1 3) M kv L)) t x y =
      2 / (Real.pi * Real.cosh x ^ 3) := fun x ↦ scaledProbDensity_cosh_three hL hM hκ hσ
  simp_rw [h1, h2, h3]
  refine ⟨fun x ↦ ⟨?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact inv_pos.mpr (mul_pos Real.pi_pos (Real.cosh_pos x))
  · exact inv_pos.mpr (mul_pos two_pos (pow_pos (Real.cosh_pos x) 2))
  · exact div_pos two_pos (mul_pos Real.pi_pos (pow_pos (Real.cosh_pos x) 3))
  · simp [Real.cosh_neg]
  · simp [Real.cosh_neg]
  · simp [Real.cosh_neg]
  · have h1c : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u ↦ by
      nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
    rw [Real.cosh_zero, mul_one]
    exact inv_anti₀ Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le (h1c x))
  · have h1c : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u ↦ by
      nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
    rw [Real.cosh_zero, one_pow, mul_one]
    exact inv_anti₀ two_pos (le_mul_of_one_le_right two_pos.le (one_le_pow₀ (h1c x)))
  · have h1c : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u ↦ by
      nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
    rw [Real.cosh_zero, one_pow, mul_one]
    exact div_le_div_of_nonneg_left two_pos.le Real.pi_pos
      (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (h1c x)))
  · simp only [Real.cosh_zero, one_pow, mul_one]
    exact inv_strictAnti₀ two_pos (by linarith [Real.pi_gt_three])
  · simp only [Real.cosh_zero, one_pow, mul_one, ← one_div]
    rw [div_lt_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_lt_four]

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on non-degenerate massive curved backgrounds (`M = 1`, `k_v = 2`,
`L = 2 π`, `Ω₁(x) = x⁴ + 1`, `Ω₂(x) = cosh(x)³`): all geometric, differential-operator,
admissibility, periodicity, spinor-degeneracy (`6` linearly independent zero-energy states), and
Cauchy-hypersurface normalization hypotheses hold simultaneously. -/
theorem joint_nonvacuity_massive_witness :
    let L : ℝ := 2 * Real.pi
    let M : ℝ := 1
    let kv : ℝ := 2
    let Ω1 := polyConformalFactor 1 1 2
    let Ω2 := coshConformalFactor 1 3
    let N1 := normalizationConst Ω1 M kv L
    let N2 := normalizationConst Ω2 M kv L
    (∀ x : ℝ, 0 < Ω1 x ∧ 0 < Ω2 x) ∧
      0 < N1 ∧ 0 < N2 ∧
      (Finite {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)}) ∧
      (∀ [Fintype {p : ℤ × Bool //
        (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
        ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)}],
        Fintype.card {p : ℤ × Bool //
          (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
          ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} = 6) ∧
      LinearIndependent ℂ
        (fun p : {p : ℤ × Bool // (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
            ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)} ↦
          zeroEnergyState Ω1 (2 * Real.pi * (p.1.1 : ℝ) / L) M kv
            (if p.1.2 then 1 else -1) N1) ∧
      (∀ (m : ℤ), |m| ≤ 1 → ∀ (b : Bool),
        let ky := 2 * Real.pi * (m : ℝ) / L
        let σ : ℝ := if b then 1 else -1
        (∀ p : Fin 3 → ℝ, diracOp Ω1 (fun u ↦ kv * Ω1 u) M
            (zeroEnergyState Ω1 ky M kv σ N1) p = 0) ∧
          (∀ p : Fin 3 → ℝ, diracOp Ω2 (fun u ↦ kv * Ω2 u) M
            (zeroEnergyState Ω2 ky M kv σ N2) p = 0) ∧
          (∀ t : ℝ, cauchyNormSq Ω1 L (zeroEnergyState Ω1 ky M kv σ N1) t = 1) ∧
          (∀ t : ℝ, cauchyNormSq Ω2 L (zeroEnergyState Ω2 ky M kv σ N2) t = 1) ∧
          (∀ t x y : ℝ,
            zeroEnergyState Ω1 ky M kv σ N1 ![t, x, y + L] =
              zeroEnergyState Ω1 ky M kv σ N1 ![t, x, y])) := by
  have hL : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hM : (1 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by norm_num
  have hMne : (1 : ℝ) ≠ 2 := by norm_num
  have hI1 : 0 < ∫ u : ℝ, (polyConformalFactor 1 1 2 u)⁻¹ :=
    integral_inv_polyConformalFactor_pos one_pos one_pos (by omega)
  have hI2 : 0 < ∫ u : ℝ, (coshConformalFactor 1 3 u)⁻¹ :=
    integral_inv_coshConformalFactor_pos one_ne_zero (by omega)
  have hN1 : 0 < normalizationConst (polyConformalFactor 1 1 2) 1 2 (2 * Real.pi) :=
    normalizationConst_pos hL hI1 hM
  have hN2 : 0 < normalizationConst (coshConformalFactor 1 3) 1 2 (2 * Real.pi) :=
    normalizationConst_pos hL hI2 hM
  have hR : 2 * Real.pi * Real.sqrt ((2 : ℝ) ^ 2 - 1 ^ 2) / (2 * Real.pi) = Real.sqrt 3 := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := hL.ne'
    rw [show (2 : ℝ) ^ 2 - 1 ^ 2 = 3 by norm_num]
    field_simp [hpi]
  have hfl : ⌊2 * Real.pi * Real.sqrt ((2 : ℝ) ^ 2 - 1 ^ 2) / (2 * Real.pi)⌋ = 1 := by
    rw [hR, Int.floor_eq_iff]
    norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_int : ¬ ∃ k : ℤ, (k : ℝ) =
      2 * Real.pi * Real.sqrt ((2 : ℝ) ^ 2 - 1 ^ 2) / (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    rw [hR] at hk
    have hsq : ((k : ℝ) ^ 2) = 3 := by
      rw [hk, Real.sq_sqrt (by norm_num)]
    have hk2 : k ^ 2 = 3 := by exact_mod_cast hsq
    have h1 : k ≤ 1 := by nlinarith
    have h2 : -1 ≤ k := by nlinarith
    interval_cases k <;> norm_num at hk2
  refine ⟨fun x ↦ ⟨polyConformalFactor_pos one_pos one_pos 2 x, coshConformalFactor_pos 1 3 x⟩,
    hN1, hN2, finite_zeroEnergyModeSet hL, ?_, ?_, ?_⟩
  · intro _
    have hdeg := (total_spinor_degeneracy_eq hL hM.le).2.1 hM hnot_int
    rw [hfl] at hdeg
    norm_num at hdeg
    exact hdeg
  · exact zeroEnergyState_family_linearIndependent (polyConformalFactor_pos one_pos one_pos 2)
      hL hMne hN1.ne'
  · intro m hm b
    have hm_abs := abs_le.mp hm
    have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    have hκ : (2 * Real.pi * (m : ℝ) / (2 * Real.pi)) ^ 2 + (1 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := hL.ne'
      rw [show 2 * Real.pi * (m : ℝ) / (2 * Real.pi) = (m : ℝ) by field_simp [hpi]]
      rcases hm' with rfl | rfl | rfl <;> norm_num
    have hσ : (if b then (1 : ℝ) else -1) ^ 2 = 1 := by cases b <;> norm_num
    have hsol1 := zeroEnergyState_poly_solution one_pos one_pos (n := 2) (by omega) hL hM hκ hσ
    have hsol2 := zeroEnergyState_cosh_solution one_ne_zero (n := 3) (by omega) hL hM hκ hσ
    refine ⟨hsol1.2.1, hsol2.2.1, hsol1.2.2.1, hsol2.2.2.1, ?_⟩
    intro t x y
    refine (zeroEnergyState_periodic_y_iff (polyConformalFactor_pos one_pos one_pos 2 x)
      hN1.ne').mpr ⟨m, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := hL.ne'
    field_simp [hpi]

end Papers.arxiv_2206_14005

end
