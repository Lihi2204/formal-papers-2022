module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.WarpedPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian-Smoothed Continuous Schrödingerisation Kernel and Poisson Summation

This module defines the Gaussian-smoothed continuous Schrödingerisation kernel `W_σ(t, p)` for
general non-commuting `A = H + i H̄` (`H ⪰ 0`), proves its exponential recovery error and spatial
decay tails, and establishes the exact Poisson summation formula connecting the infinite discrete
frequency sum to spatial translates `∑_{m ∈ ℤ} W_σ(t, p + 2 m L)`.

## Main definitions

* `Papers.arxiv_2212_13969.gaussianPDF`: normalized Gaussian smoothing kernel `φ_σ(y)`.
* `Papers.arxiv_2212_13969.smoothedKernel`: Gaussian-regularized continuous Schrödingerisation
  operator `W_σ(t, p) = (1/π) ∫ e^{-σ² η² / 2} e^{-i η p} / (1 + η²) exp(-i t (η H + H̄)) dη`.

## Main results

* `Papers.arxiv_2212_13969.smoothedKernel_eq_conv`: convolution representation
  `W_σ(t, p) = ∫ φ_σ(y) W_0(t, p - y) dy`.
* `Papers.arxiv_2212_13969.smoothedKernel_recovery_error`: for `p ≥ 1`, `σ ∈ (0, 1]`,
  `‖W_σ(t, p) - e^{σ²/2 - p} exp(-t A)‖_op ≤ 2 e^{-p² / (2 σ²)}`.
* `Papers.arxiv_2212_13969.smoothedKernel_right_decay` and
  `Papers.arxiv_2212_13969.smoothedKernel_left_decay`: two-sided exponential spatial decay tails.
* `Papers.arxiv_2212_13969.poisson_smoothedKernel`: exact Poisson summation identity relating
  the discrete frequency sum to `∑_{m ∈ ℤ} W_σ(t, p + 2 m L)`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset MeasureTheory Complex Set Filter Topology
open scoped Real FourierTransform ComplexOrder

/-! ### Gaussian smoothing kernel `φ_σ` and elementary integral identities -/

/-- Normalized Gaussian probability density `φ_σ(y) = (√(2π) σ)⁻¹ exp(-y² / (2 σ²))`. -/
noncomputable def gaussianPDF (σ y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2))

theorem gaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 < gaussianPDF σ y := by
  unfold gaussianPDF
  have := Real.pi_pos
  positivity

theorem gaussianPDF_nonneg {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 ≤ gaussianPDF σ y :=
  (gaussianPDF_pos hσ y).le

theorem continuous_gaussianPDF (σ : ℝ) : Continuous (gaussianPDF σ) := by
  unfold gaussianPDF
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))

theorem integrable_gaussianPDF {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussianPDF σ) := by
  unfold gaussianPDF
  simp_rw [show ∀ y : ℝ, -(y ^ 2) / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * y ^ 2 by intro y; ring]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (2 * σ ^ 2)⁻¹)).const_mul _

theorem integral_gaussianPDF {σ : ℝ} (hσ : 0 < σ) : ∫ y : ℝ, gaussianPDF σ y = 1 := by
  unfold gaussianPDF
  rw [integral_const_mul]
  have heq : (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * σ ^ 2))) =
      fun y : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2) := by
    ext y; congr 1; ring
  rw [heq, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = Real.sqrt (2 * Real.pi) * σ := by
    rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt, inv_mul_cancel₀ (by positivity)]

theorem integral_gaussianPDF_Ioi_le {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) :
    ∫ y in Set.Ioi a, gaussianPDF σ y ≤ Real.exp (-(a ^ 2) / (2 * σ ^ 2)) := by
  have hdom : ∀ y ∈ Set.Ioi a,
      gaussianPDF σ y ≤ Real.exp (-(a ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - a) := by
    intro y hy
    have hya : 0 < y - a := sub_pos.mpr hy
    unfold gaussianPDF
    have hcoeff : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
      have := Real.pi_pos; positivity
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff
    have hsq : a ^ 2 + (y - a) ^ 2 ≤ y ^ 2 := by nlinarith
    have hden : 0 < 2 * σ ^ 2 := by positivity
    rw [← add_div, div_le_div_iff_of_pos_right hden]
    linarith
  have hint_rhs : IntegrableOn (fun y : ℝ ↦ Real.exp (-(a ^ 2) / (2 * σ ^ 2)) *
      gaussianPDF σ (y - a)) (Set.Ioi a) :=
    ((integrable_gaussianPDF hσ).comp_sub_right a).const_mul _ |>.integrableOn
  calc
    ∫ y in Set.Ioi a, gaussianPDF σ y
        ≤ ∫ y in Set.Ioi a, Real.exp (-(a ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - a) := by
          refine setIntegral_mono_on (integrable_gaussianPDF hσ).integrableOn hint_rhs
            measurableSet_Ioi hdom
    _ = Real.exp (-(a ^ 2) / (2 * σ ^ 2)) * ∫ y in Set.Ioi a, gaussianPDF σ (y - a) :=
          integral_const_mul _ _
    _ ≤ Real.exp (-(a ^ 2) / (2 * σ ^ 2)) * ∫ y : ℝ, gaussianPDF σ (y - a) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact setIntegral_le_integral ((integrable_gaussianPDF hσ).comp_sub_right a)
            (ae_of_all _ fun y ↦ gaussianPDF_nonneg hσ (y - a))
    _ = Real.exp (-(a ^ 2) / (2 * σ ^ 2)) := by
          rw [integral_sub_right_eq_self (gaussianPDF σ) a, integral_gaussianPDF hσ, mul_one]

theorem integral_gaussianPDF_mul_exp {σ c : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, gaussianPDF σ y * Real.exp (c * y) = Real.exp (c ^ 2 * σ ^ 2 / 2) := by
  have heq : (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (c * y)) =
      fun y : ℝ ↦ Real.exp (c ^ 2 * σ ^ 2 / 2) * gaussianPDF σ (y - c * σ ^ 2) := by
    ext y
    unfold gaussianPDF
    rw [mul_assoc, mul_left_comm (Real.exp (c ^ 2 * σ ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hσ.ne']
    ring
  rw [heq, integral_const_mul, integral_sub_right_eq_self (gaussianPDF σ) (c * σ ^ 2),
    integral_gaussianPDF hσ, mul_one]

theorem integrable_gaussianPDF_mul_exp {σ c : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (c * y)) := by
  have heq : (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (c * y)) =
      fun y : ℝ ↦ Real.exp (c ^ 2 * σ ^ 2 / 2) * gaussianPDF σ (y - c * σ ^ 2) := by
    ext y
    unfold gaussianPDF
    rw [mul_assoc, mul_left_comm (Real.exp (c ^ 2 * σ ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hσ.ne']
    ring
  rw [heq]
  exact ((integrable_gaussianPDF hσ).comp_sub_right (c * σ ^ 2)).const_mul _

/-- Exact Fourier transform of `gaussianPDF σ`:
`∫ exp(-i η y) φ_σ(y) dy = exp(-σ² η² / 2)`. -/
theorem fourier_gaussianPDF {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    ∫ y : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (y : ℂ)) * (gaussianPDF σ y : ℂ) =
      (Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℂ) := by
  set b : ℂ := (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp [b]; positivity
  have heq : (fun y : ℝ ↦ Complex.exp (-Complex.I * (η : ℂ) * (y : ℂ)) * (gaussianPDF σ y : ℂ)) =
      fun y : ℝ ↦ (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((-η : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-b * (y : ℂ) ^ 2)) := by
    ext y
    unfold gaussianPDF
    push_cast
    have h1 : Complex.exp (-Complex.I * (η : ℂ) * (y : ℂ)) =
        Complex.exp (Complex.I * (-(η : ℂ)) * (y : ℂ)) := by congr 1; ring
    have h2 : (-(y ^ 2) / (2 * σ ^ 2) : ℂ) = -b * (y : ℂ) ^ 2 := by
      dsimp [b]; push_cast; ring
    rw [h1, h2]
    ring
  rw [heq, integral_const_mul, fourierIntegral_gaussian hb ((-η : ℝ) : ℂ)]
  have hpi_b : (Real.pi : ℂ) / b = (((2 * Real.pi * σ ^ 2 : ℝ) : ℂ)) := by
    dsimp [b]; push_cast; field_simp [hσ.ne']
  have hpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hpi_b, hhalf, ← Complex.ofReal_cpow (by have := Real.pi_pos; positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by have := Real.pi_pos; positivity),
      Real.sqrt_sq hσ.le]
  have hexp_eq : Complex.exp (-(((-η : ℝ) : ℂ) ^ 2) / (4 * b)) =
      (Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp [b]
    push_cast
    field_simp [hσ.ne']
    ring
  rw [hpow, hexp_eq, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by have := Real.pi_pos; positivity), Complex.ofReal_one, one_mul]

/-! ### Gaussian-smoothed continuous Schrödingerisation kernel `W_σ(t, p)` -/

/-- Gaussian-smoothed continuous Schrödingerisation operator:
`W_σ(t, p) = (1 / π) ∫ e^{-σ² η² / 2} e^{-i η p} / (1 + η²) exp(-i t (η H + H̄)) dη`. -/
noncomputable def smoothedKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Hbar : Matrix ι ι ℂ) (t σ p : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  ((Real.pi : ℂ)⁻¹) •
    ∫ η : ℝ, (Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℂ) •
      schrodingerisationIntegrand H Hbar t p (η : ℂ)

/-- **Convolution identity (`W_σ = φ_σ * K`)** via Fubini's theorem. -/
theorem smoothedKernel_eq_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Hbar : Matrix ι ι ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (p : ℝ) :
    smoothedKernel H Hbar t σ p =
      ∫ y : ℝ, (gaussianPDF σ y : ℂ) •
        (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ)) := by
  let F : ℝ × ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun q ↦
    (gaussianPDF σ q.1 : ℂ) • schrodingerisationIntegrand H Hbar t (p - q.1) (q.2 : ℂ)
  have hshift : ∀ y η : ℝ,
      schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ) =
        Complex.exp (Complex.I * (η : ℂ) * (y : ℂ)) •
          schrodingerisationIntegrand H Hbar t p (η : ℂ) := by
    intro y η
    rw [schrodingerisationIntegrand_apply, schrodingerisationIntegrand_apply, smul_smul]
    congr 1
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ (gaussianPDF σ q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_gaussianPDF σ).comp continuous_fst)
    have h2 : Continuous (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (q.2 : ℂ) * (q.1 : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))
    have h3 : Continuous (fun η : ℝ ↦ schrodingerisationIntegrand H Hbar t p (η : ℂ)) :=
      continuous_schrodingerisationIntegrand_real H Hbar t p
    have heq : F = fun q : ℝ × ℝ ↦
        ((gaussianPDF σ q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ) * (q.1 : ℂ))) •
          schrodingerisationIntegrand H Hbar t p (q.2 : ℂ) := by
      ext ⟨y, η⟩ v i; dsimp only [F]; rw [hshift y η, smul_smul]
    rw [heq]
    exact (h1.mul h2).smul (h3.comp continuous_snd)
  have hF_int : Integrable F (volume.prod volume) := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦ gaussianPDF σ q.1 * (1 + q.2 ^ 2)⁻¹)
        (volume.prod volume) :=
      (integrable_gaussianPDF hσ).mul_prod integrable_inv_one_add_sq
    refine hdom.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun ⟨y, η⟩ ↦ ?_)
    dsimp only [F]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianPDF_nonneg hσ y)]
    exact mul_le_mul_of_nonneg_left (norm_schrodingerisationIntegrand_real_le hH hHbar ht (p - y) η)
      (gaussianPDF_nonneg hσ y)
  have hF_int' : Integrable (Function.uncurry fun y η : ℝ ↦ F (y, η)) (volume.prod volume) := hF_int
  have hswap := integral_integral_swap hF_int'
  have hrhs : (∫ y : ℝ, (gaussianPDF σ y : ℂ) •
        (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))) =
      ((Real.pi : ℂ)⁻¹) • ∫ y : ℝ, ∫ η : ℝ, F (y, η) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_comm, ← integral_smul]
  rw [hrhs, hswap]
  unfold smoothedKernel
  congr 1
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  have hinner : (∫ y : ℝ, F (y, η)) =
      (∫ y : ℝ, Complex.exp (-Complex.I * ((-η : ℝ) : ℂ) * (y : ℂ)) * (gaussianPDF σ y : ℂ)) •
        schrodingerisationIntegrand H Hbar t p (η : ℂ) := by
    rw [← integral_smul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]
    rw [hshift y η, smul_smul]
    congr 1
    rw [mul_comm]
    congr 2
    push_cast; ring
  rw [hinner, fourier_gaussianPDF hσ (-η)]
  simp

/-- **Gaussian-smoothed recovery error on `p ≥ 1`** (all non-commuting `A = H + i H̄` with `H ⪰ 0`,
`t ≥ 0`, `σ ∈ (0, 1]`):
`‖W_σ(t, p) - e^{σ² / 2 - p} exp(-t A)‖_op ≤ 2 e^{-p² / (2 σ²)}`. -/
theorem smoothedKernel_recovery_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : (hermitianPart A).PosSemidef)
    {t σ p : ℝ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hp : 1 ≤ p) :
    ‖smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ p -
      (Real.exp (σ ^ 2 / 2 - p) : ℂ) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))‖ ≤
      2 * Real.exp (-(p ^ 2) / (2 * σ ^ 2)) := by
  set H := hermitianPart A
  set Hbar := skewHermitianPart A
  have hHbar : Hbar.IsHermitian := skewHermitianPart_isHermitian A
  set E := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))
  let K : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun q ↦
    ((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t q (η : ℂ)
  have hK_norm : ∀ q : ℝ, ‖K q‖ ≤ 1 := by
    intro q
    dsimp only [K]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc
      Real.pi⁻¹ * ‖∫ η : ℝ, schrodingerisationIntegrand H Hbar t q (η : ℂ)‖
          ≤ Real.pi⁻¹ * ∫ η : ℝ, ‖schrodingerisationIntegrand H Hbar t q (η : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ Real.pi⁻¹ * ∫ η : ℝ, (1 + η ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (integral_mono (integrable_schrodingerisationIntegrand hH hHbar ht q).norm
                integrable_inv_one_add_sq (norm_schrodingerisationIntegrand_real_le hH hHbar ht q))
              (inv_nonneg.mpr Real.pi_pos.le)
      _ = 1 := by rw [integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
  have hE_norm : ‖E‖ ≤ 1 := by
    have h0 := schrodingerisation_exact_recovery_matrix hH ht (le_refl (0 : ℝ))
    have h1 : E = K 0 := by simpa [K, E, H, Hbar] using h0.symm
    rw [h1]; exact hK_norm 0
  have hE_repr : (Real.exp (σ ^ 2 / 2 - p) : ℂ) • E =
      ∫ y : ℝ, (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E) := by
    have hsc : ∫ y : ℝ, (gaussianPDF σ y * Real.exp (y - p) : ℝ) = Real.exp (σ ^ 2 / 2 - p) := by
      have heq : (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (y - p)) =
          fun y : ℝ ↦ Real.exp (-p) * (gaussianPDF σ y * Real.exp (1 * y)) := by
        ext y; rw [sub_eq_add_neg, Real.exp_add, one_mul]; ring
      rw [heq, integral_const_mul, integral_gaussianPDF_mul_exp hσ0, ← Real.exp_add]
      congr 1; ring
    have hscC : (∫ y : ℝ, ((gaussianPDF σ y * Real.exp (y - p) : ℝ) : ℂ)) =
        (Real.exp (σ ^ 2 / 2 - p) : ℂ) := by
      rw [← hsc]
      have hint : Integrable (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (y - p)) := by
        have heq : (fun y : ℝ ↦ gaussianPDF σ y * Real.exp (y - p)) =
            fun y : ℝ ↦ Real.exp (-p) * (gaussianPDF σ y * Real.exp (1 * y)) := by
          ext y; rw [sub_eq_add_neg, Real.exp_add, one_mul]; ring
        rw [heq]; exact (integrable_gaussianPDF_mul_exp hσ0).const_mul _
      exact Complex.ofRealCLM.integral_comp_comm hint
    rw [← hscC, ← integral_smul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [smul_smul, Complex.ofReal_mul]
  have hK_int : Integrable (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) • K (p - y)) := by
    have hcontK : Continuous (fun y : ℝ ↦ K (p - y)) := by
      -- Continuity by dominated convergence
      have hmeas : Continuous (fun q : ℝ ↦ ∫ η : ℝ,
        schrodingerisationIntegrand H Hbar t q (η : ℂ)) :=
        MeasureTheory.continuous_of_dominated
          (fun q ↦ (integrable_schrodingerisationIntegrand hH hHbar ht q).aestronglyMeasurable)
          (fun q ↦ ae_of_all _ fun η ↦ norm_schrodingerisationIntegrand_real_le hH hHbar ht q η)
          integrable_inv_one_add_sq
          (ae_of_all _ fun η ↦ by
            have h1 : Continuous (fun q : ℝ ↦ Complex.exp (-Complex.I * (η : ℂ) * (q : ℂ))) :=
              Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
            have heq : (fun q : ℝ ↦ schrodingerisationIntegrand H Hbar t q (η : ℂ)) =
                fun q : ℝ ↦ (Complex.exp (-Complex.I * (η : ℂ) * (q : ℂ)) * (((η : ℂ) ^ 2 + 1)⁻¹)) •
                  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((η : ℂ) • H + Hbar))) := by
              ext q v i; rw [schrodingerisationIntegrand_apply]
            rw [heq]; exact (h1.mul continuous_const).smul continuous_const)
      exact (continuous_const (y := ((Real.pi : ℂ)⁻¹))).smul
        (hmeas.comp (continuous_const.sub continuous_id))
    refine (integrable_gaussianPDF hσ0).mono'
      ((Complex.continuous_ofReal.comp (continuous_gaussianPDF σ)).smul hcontK).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianPDF_nonneg hσ0 y)]
    exact mul_le_of_le_one_right (gaussianPDF_nonneg hσ0 y) (hK_norm (p - y))
  have hE_int : Integrable (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)) := by
    have heq : (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)) =
        fun y : ℝ ↦ (((Real.exp (-p) * (gaussianPDF σ y * Real.exp (1 * y)) : ℝ) : ℂ)) • E := by
      ext y; rw [smul_smul, ← Complex.ofReal_mul]
      have hreal : gaussianPDF σ y * Real.exp (y - p) =
          Real.exp (-p) * (gaussianPDF σ y * Real.exp (1 * y)) := by
        rw [sub_eq_add_neg, Real.exp_add, one_mul]; ring
      rw [hreal]
    rw [heq]
    exact (((integrable_gaussianPDF_mul_exp hσ0).const_mul (Real.exp (-p))).ofReal).smul_const E
  rw [smoothedKernel_eq_conv hH hHbar ht hσ0 p, hE_repr, ← integral_sub hK_int hE_int]
  -- On `y ≤ p`, the integrand vanishes identically by `schrodingerisation_exact_recovery_matrix`!
  have hvanish : ∀ y : ℝ, y ≤ p →
      (gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E) = 0 := by
    intro y hyp
    have hrec := schrodingerisation_exact_recovery_matrix hH ht (sub_nonneg.mpr hyp)
    have hKy : K (p - y) = (Real.exp (y - p) : ℂ) • E := by
      have : -(p - y) = y - p := by ring
      simpa [K, E, H, Hbar, this] using hrec
    rw [hKy, sub_self]
  have hdiff_int : Integrable (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) • K (p - y) -
      (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)) := hK_int.sub hE_int
  have hsplit : (∫ y : ℝ, ((gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E))) =
      ∫ y in Set.Ioi p, ((gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)) := by
    have hunion : (Set.univ : Set ℝ) = Set.Iic p ∪ Set.Ioi p := by
      ext y; simp
    have hdisj : Disjoint (Set.Iic p) (Set.Ioi p) :=
      Set.disjoint_left.mpr fun y h1 h2 ↦ not_lt_of_ge h1 h2
    rw [← setIntegral_univ, hunion, setIntegral_union hdisj measurableSet_Ioi
      hdiff_int.integrableOn hdiff_int.integrableOn]
    have h0 : ∫ y in Set.Iic p, ((gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hvanish y hy
    rw [h0, zero_add]
  rw [hsplit]
  have hdom_tail : ∀ y ∈ Set.Ioi p,
      ‖(gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)‖ ≤
      gaussianPDF σ y + Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - p) := by
    intro y hy
    have hyp : 0 < y - p := sub_pos.mpr hy
    have h1 : ‖(gaussianPDF σ y : ℂ) • K (p - y)‖ ≤ gaussianPDF σ y := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianPDF_nonneg hσ0 y)]
      exact mul_le_of_le_one_right (gaussianPDF_nonneg hσ0 y) (hK_norm (p - y))
    have h2 : ‖(gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)‖ ≤
        Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - p) := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (gaussianPDF_nonneg hσ0 y),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle1 : gaussianPDF σ y * (Real.exp (y - p) * ‖E‖) ≤ gaussianPDF σ y * Real.exp (y - p) :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos _).le hE_norm) (gaussianPDF_nonneg hσ0 y)
      refine le_trans hle1 ?_
      unfold gaussianPDF
      have hcoeff : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by have := Real.pi_pos; positivity
      rw [mul_assoc, mul_left_comm (Real.exp (-(p ^ 2) / (2 * σ ^ 2))), ← Real.exp_add,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff
      have hden : 0 < 2 * σ ^ 2 := by positivity
      rw [← add_div, le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
      have hσsq : σ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  have hint_dom : IntegrableOn
      (fun y : ℝ ↦ gaussianPDF σ y + Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - p))
      (Set.Ioi p) :=
    (integrable_gaussianPDF hσ0).integrableOn.add
      (((integrable_gaussianPDF hσ0).comp_sub_right p).const_mul _).integrableOn
  calc
    ‖∫ y in Set.Ioi p, ((gaussianPDF σ y : ℂ) • K (p - y) -
        (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E))‖
        ≤ ∫ y in Set.Ioi p, ‖(gaussianPDF σ y : ℂ) • K (p - y) -
            (gaussianPDF σ y : ℂ) • ((Real.exp (y - p) : ℂ) • E)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioi p,
          (gaussianPDF σ y + Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * gaussianPDF σ (y - p)) :=
          setIntegral_mono_on hdiff_int.norm.integrableOn hint_dom measurableSet_Ioi hdom_tail
    _ = (∫ y in Set.Ioi p, gaussianPDF σ y) +
          Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * (∫ y in Set.Ioi p, gaussianPDF σ (y - p)) := by
          rw [integral_add (integrable_gaussianPDF hσ0).integrableOn
            (((integrable_gaussianPDF hσ0).comp_sub_right p).const_mul _).integrableOn,
            integral_const_mul]
    _ ≤ Real.exp (-(p ^ 2) / (2 * σ ^ 2)) + Real.exp (-(p ^ 2) / (2 * σ ^ 2)) * 1 := by
          refine add_le_add (integral_gaussianPDF_Ioi_le hσ0 (by linarith)) ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc
            ∫ y in Set.Ioi p, gaussianPDF σ (y - p)
                ≤ ∫ y : ℝ, gaussianPDF σ (y - p) :=
                  setIntegral_le_integral ((integrable_gaussianPDF hσ0).comp_sub_right p)
                    (ae_of_all _ fun y ↦ gaussianPDF_nonneg hσ0 (y - p))
            _ = 1 := by
                  rw [integral_sub_right_eq_self (gaussianPDF σ) p, integral_gaussianPDF hσ0]
    _ = 2 * Real.exp (-(p ^ 2) / (2 * σ ^ 2)) := by ring

/-- **Right-tail exponential decay bound** for `p ≥ 1`, `σ ∈ (0, 1]`:
`‖W_σ(t, p)‖_op ≤ 4 e^{-p / 2}`. -/
theorem smoothedKernel_right_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : (hermitianPart A).PosSemidef)
    {t σ p : ℝ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hp : 1 ≤ p) :
    ‖smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ p‖ ≤ 4 * Real.exp (-p / 2) := by
  set E := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))
  have hE_norm : ‖E‖ ≤ 1 := by
    have h0 := schrodingerisation_exact_recovery_matrix hH ht (le_refl (0 : ℝ))
    have h1 : E = ((Real.pi : ℂ)⁻¹) •
        ∫ η : ℝ, schrodingerisationIntegrand (hermitianPart A) (skewHermitianPart A) t 0 (η : ℂ)
          := by
      simpa [E] using h0.symm
    rw [h1, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc
      Real.pi⁻¹ * ‖∫ η : ℝ, schrodingerisationIntegrand (hermitianPart A)
            (skewHermitianPart A) t 0 (η : ℂ)‖
          ≤ Real.pi⁻¹ * ∫ η : ℝ, ‖schrodingerisationIntegrand (hermitianPart A)
              (skewHermitianPart A) t 0 (η : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ Real.pi⁻¹ * ∫ η : ℝ, (1 + η ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (integral_mono
                (integrable_schrodingerisationIntegrand hH
                  (skewHermitianPart_isHermitian A) ht 0).norm
                integrable_inv_one_add_sq
                (norm_schrodingerisationIntegrand_real_le hH
                  (skewHermitianPart_isHermitian A) ht 0))
              (inv_nonneg.mpr Real.pi_pos.le)
      _ = 1 := by rw [integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
  have herr := smoothedKernel_recovery_error hH ht hσ0 hσ1 hp
  have htri : ‖smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ p‖ ≤
      ‖smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ p -
        (Real.exp (σ ^ 2 / 2 - p) : ℂ) • E‖ +
      ‖(Real.exp (σ ^ 2 / 2 - p) : ℂ) • E‖ := by
    have := norm_add_le
      (smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ p -
        (Real.exp (σ ^ 2 / 2 - p) : ℂ) • E)
      ((Real.exp (σ ^ 2 / 2 - p) : ℂ) • E)
    simpa [sub_add_cancel] using this
  have h1 : ‖(Real.exp (σ ^ 2 / 2 - p) : ℂ) • E‖ ≤ 2 * Real.exp (-p / 2) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le hE_norm) ?_
    have hexp_le : Real.exp (σ ^ 2 / 2 - p) ≤ Real.exp (-p / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : σ ^ 2 ≤ 1 := by nlinarith
      linarith
    linarith [Real.exp_pos (-p / 2)]
  have h2 : 2 * Real.exp (-(p ^ 2) / (2 * σ ^ 2)) ≤ 2 * Real.exp (-p / 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden : 0 < 2 * σ ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    have : σ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

/-- **Left-tail exponential decay bound** for all `p : ℝ`, `σ ∈ (0, 1]`:
`‖W_σ(t, p)‖_op ≤ 4 e^{(p + t ‖H‖_op) / 2}`. -/
theorem smoothedKernel_left_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Hbar : Matrix ι ι ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t σ : ℝ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (p : ℝ) :
    ‖smoothedKernel H Hbar t σ p‖ ≤
      4 * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) / 2) := by
  rw [smoothedKernel_eq_conv hH hHbar ht hσ0 p]
  set M := (p + t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) / 2
  have hdom_int : Integrable (fun y : ℝ ↦
      (2 * Real.exp M) * (gaussianPDF σ y * Real.exp (-(1 / 2 : ℝ) * y))) :=
    (integrable_gaussianPDF_mul_exp hσ0).const_mul _
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) •
      (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p -
        y) (η : ℂ))) volume := by
    have hcont : Continuous (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) •
        (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))) := by
      have hK : Continuous (fun q : ℝ ↦ ∫ η : ℝ, schrodingerisationIntegrand H Hbar t q (η : ℂ)) :=
        MeasureTheory.continuous_of_dominated
          (fun q ↦ (integrable_schrodingerisationIntegrand hH hHbar ht q).aestronglyMeasurable)
          (fun q ↦ ae_of_all _ fun η ↦ norm_schrodingerisationIntegrand_real_le hH hHbar ht q η)
          integrable_inv_one_add_sq
          (ae_of_all _ fun η ↦ by
            have h1 : Continuous (fun q : ℝ ↦ Complex.exp (-Complex.I * (η : ℂ) * (q : ℂ))) :=
              Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
            have heq : (fun q : ℝ ↦ schrodingerisationIntegrand H Hbar t q (η : ℂ)) =
                fun q : ℝ ↦ (Complex.exp (-Complex.I * (η : ℂ) * (q : ℂ)) * (((η : ℂ) ^ 2 + 1)⁻¹)) •
                  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((η : ℂ) • H + Hbar))) := by
              ext q v i; rw [schrodingerisationIntegrand_apply]
            rw [heq]; exact (h1.mul continuous_const).smul continuous_const)
      exact (Complex.continuous_ofReal.comp (continuous_gaussianPDF σ)).smul
        ((continuous_const (y := ((Real.pi : ℂ)⁻¹))).smul
          (hK.comp (continuous_const.sub continuous_id)))
    exact hcont.aestronglyMeasurable
  have hpt : ∀ y : ℝ,
      ‖(gaussianPDF σ y : ℂ) •
        (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))‖ ≤
      (2 * Real.exp M) * (gaussianPDF σ y * Real.exp (-(1 / 2 : ℝ) * y)) := by
    intro y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianPDF_nonneg hσ0 y)]
    have hleft := schrodingerisation_left_decay_bound hH hHbar ht (p := p - y)
    have hexp_eq : Real.exp ((p - y + t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) / 2) =
        Real.exp M * Real.exp (-(1 / 2 : ℝ) * y) := by
      rw [← Real.exp_add]; congr 1; dsimp only [M]; ring
    rw [hexp_eq] at hleft
    have hmul := mul_le_mul_of_nonneg_left hleft (gaussianPDF_nonneg hσ0 y)
    linarith
  have hint_lhs : Integrable (fun y : ℝ ↦ (gaussianPDF σ y : ℂ) •
      (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))) :=
    hdom_int.mono' hmeas (ae_of_all _ hpt)
  calc
    ‖∫ y : ℝ, (gaussianPDF σ y : ℂ) •
        (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))‖
        ≤ ∫ y : ℝ, ‖(gaussianPDF σ y : ℂ) •
            (((Real.pi : ℂ)⁻¹) • ∫ η : ℝ, schrodingerisationIntegrand H Hbar t (p - y) (η : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (2 * Real.exp M) * (gaussianPDF σ y * Real.exp (-(1 / 2 : ℝ) * y)) :=
          integral_mono hint_lhs.norm hdom_int hpt
    _ = 2 * Real.exp M * Real.exp ((-(1 / 2 : ℝ)) ^ 2 * σ ^ 2 / 2) := by
          rw [integral_const_mul, integral_gaussianPDF_mul_exp hσ0]
    _ ≤ 4 * Real.exp M := by
          have hexp2 : Real.exp ((-(1 / 2 : ℝ)) ^ 2 * σ ^ 2 / 2) ≤ 2 := by
            have h1 : (-(1 / 2 : ℝ)) ^ 2 * σ ^ 2 / 2 ≤ 1 / 2 := by
              have : σ ^ 2 ≤ 1 := by nlinarith
              nlinarith
            have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              have he : Real.exp 1 < 4 := by
                have := Real.exp_one_lt_d9; linarith
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            exact le_trans (Real.exp_le_exp.mpr h1) h2
          nlinarith [Real.exp_pos M]

/-! ### Poisson summation for the discrete smoothed frequency sum -/

/-- Helper: operator norm of a matrix CLM is bounded by `∑ r, ∑ c, ‖M r c‖` (and each entry norm
is bounded by `‖M‖_op`). -/
private theorem entry_norm_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (r c : ι) :
    ‖(T (EuclideanSpace.single c 1)).ofLp r‖ ≤ ‖T‖ := by
  calc
    ‖(T (EuclideanSpace.single c 1)).ofLp r‖
        ≤ ‖T (EuclideanSpace.single c 1)‖ := PiLp.norm_apply_le _ r
    _ ≤ ‖T‖ * ‖(EuclideanSpace.single c (1 : ℂ) : EuclideanSpace ℂ ι)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖T‖ := by simp

/-- Helper: `∑'_{n : ℤ} (1 + (n π / L)²)⁻¹ ≤ 6 L` for `L ≥ 1`, proved by telescoping
`1 / k² ≤ 1 / (k - 1) - 1 / k`. -/
theorem summable_inv_one_add_freq_sq {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℤ ↦ (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) := by
  have hnat : ∀ s : ℝ, 0 < s → Summable (fun k : ℕ ↦ (1 + ((k : ℝ) * s) ^ 2)⁻¹) := by
    intro s hs
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
      simp [Real.summable_nat_pow_inv]
    have hshift : Summable (fun k : ℕ ↦ (1 + (((k + 1 : ℕ) : ℝ) * s) ^ 2)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hp.comp_injective Nat.succ_injective).mul_left (s ^ 2)⁻¹)
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsq : (((k + 1 : ℕ) : ℝ) * s) ^ 2 ≤ 1 + (((k + 1 : ℕ) : ℝ) * s) ^ 2 := by linarith
      calc
        (1 + (((k + 1 : ℕ) : ℝ) * s) ^ 2)⁻¹
            ≤ ((((k + 1 : ℕ) : ℝ) * s) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
        _ = (s ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_pow, mul_inv, mul_comm]
    exact (summable_nat_add_iff 1).mp hshift
  rw [summable_int_iff_summable_nat_and_neg]
  have hs : 0 < Real.pi / L := div_pos Real.pi_pos hL
  constructor
  · simpa [mul_div_assoc] using hnat (Real.pi / L) hs
  · have heq : (fun k : ℕ ↦ (1 + (((-(k : ℤ) : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) =
        fun k : ℕ ↦ (1 + ((k : ℝ) * (Real.pi / L)) ^ 2)⁻¹ := by
      ext k; simp [mul_div_assoc, neg_div]
    rw [heq]; exact hnat (Real.pi / L) hs

theorem tsum_inv_one_add_freq_sq_le {L : ℝ} (hL : 1 ≤ L) :
    (∑' n : ℤ, (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) ≤ 6 * L := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpi2 : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  set f : ℕ → ℝ := fun k ↦ (1 + ((k : ℝ) * Real.pi / L) ^ 2)⁻¹
  have hf_sum : Summable f := by
    have := (summable_int_iff_summable_nat_and_neg.mp (summable_inv_one_add_freq_sq hLpos)).1
    exact this
  have hint_eq : (∑' n : ℤ, (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) ≤ 2 * (∑' k : ℕ, f k) := by
    have hneg_eq : (fun k : ℕ ↦ (1 + (((-(k + 1 : ℕ) : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) =
        fun k : ℕ ↦ f (k + 1) := by
      ext k; dsimp only [f]; push_cast; rw [neg_mul, neg_div, neg_sq]
    have hneg_sum : Summable (fun k : ℕ ↦ (1 + (((-(k +
      1 : ℕ) : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) := by
      rw [hneg_eq]; exact hf_sum.comp_injective Nat.succ_injective
    have hsplit := tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹)
      (by simpa [f] using hf_sum) (by simpa using hneg_sum)
    rw [hsplit]
    have hneg_le : (∑' k : ℕ, (1 + (((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) ≤
        ∑' k : ℕ, f k := by
      have heq : (fun k : ℕ ↦ (1 + (((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) =
          fun k : ℕ ↦ f (k + 1) := by
        ext k; dsimp only [f]
        have h1 : ((-(k : ℤ) - 1 : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, neg_mul, neg_div, neg_sq]
      rw [heq, hf_sum.tsum_eq_zero_add]
      have hf0 : 0 ≤ f 0 := by dsimp [f]; positivity
      linarith
    have hpos_eq : (∑' k : ℕ, (1 + (((k : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) = ∑' k : ℕ, f k := by
      congr 1
    have hneg_eq' : (∑' k : ℕ, (1 + (((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹) =
        ∑' k : ℕ, (1 + (↑(-(k : ℤ) - 1) * Real.pi / L) ^ 2)⁻¹ := rfl
    have hneg_match : (∑' n : ℕ, (1 + (↑(-((n : ℤ) + 1)) * Real.pi / L) ^ 2)⁻¹) =
        ∑' k : ℕ, (1 + (((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
      congr 1; ext n; congr 3; push_cast; ring
    rw [hpos_eq, hneg_match]
    linarith
  set K : ℕ := Nat.ceil L
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have h1 : L ≤ (K : ℝ) := Nat.le_ceil L; rw [h0] at h1; norm_num at h1; linarith)
  have hKL : L ≤ (K : ℝ) := Nat.le_ceil L
  have hK_lt : (K : ℝ) < L + 1 := Nat.ceil_lt_add_one hLpos.le
  have hnat_bound : ∑' k : ℕ, f k ≤ 3 * L := by
    have htail_sum : Summable (fun j : ℕ ↦ f (j + (K + 1))) :=
      (summable_nat_add_iff (K + 1)).mpr hf_sum
    have hdecomp := hf_sum.sum_add_tsum_nat_add (K + 1)
    rw [← hdecomp]
    have hhead : ∑ k ∈ Finset.range (K + 1), f k ≤ (K : ℝ) + 1 / 5 := by
      rw [Finset.sum_range_succ]
      have h1 : ∑ k ∈ Finset.range K, f k ≤ (K : ℝ) := by
        calc
          ∑ k ∈ Finset.range K, f k ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            dsimp only [f]
            exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((k : ℝ) * Real.pi / L)])
          _ = (K : ℝ) := by simp
      have hK_term : f K ≤ 1 / 5 := by
        dsimp only [f]
        have hratio : 2 ≤ (K : ℝ) * Real.pi / L := by
          rw [le_div_iff₀ hLpos]
          nlinarith
        have hsq : 5 ≤ 1 + ((K : ℝ) * Real.pi / L) ^ 2 := by nlinarith
        rw [one_div]
        exact inv_anti₀ (by norm_num) hsq
      linarith
    have htail : ∑' j : ℕ, f (j + (K + 1)) ≤ L / 4 := by
      have htend := htail_sum.hasSum.tendsto_sum_nat
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun M ↦ ?_)
      have htele : ∀ j : ℕ, f (j + (K + 1)) ≤
          (L ^ 2 / 4) * ((1 / ((j + K : ℕ) : ℝ)) - (1 / ((j + K + 1 : ℕ) : ℝ))) := by
        intro j
        have hjk : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by positivity
        have hjk1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := by positivity
        have hsub : 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ) =
            1 / (((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ)) := by
          have : ((j + K + 1 : ℕ) : ℝ) - ((j + K : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [div_sub_div _ _ hjk.ne' hjk1.ne', one_mul, mul_one, this]
        rw [hsub]
        dsimp only [f]
        have h1 : (((j + (K + 1) : ℕ) : ℝ) * Real.pi / L) ^ 2 ≤
            1 + (((j + (K + 1) : ℕ) : ℝ) * Real.pi / L) ^ 2 := by linarith
        have hpos1 : 0 < (((j + (K + 1) : ℕ) : ℝ) * Real.pi / L) ^ 2 := by
          have := Real.pi_pos; positivity
        calc
          (1 + (((j + (K + 1) : ℕ) : ℝ) * Real.pi / L) ^ 2)⁻¹
              ≤ ((((j + (K + 1) : ℕ) : ℝ) * Real.pi / L) ^ 2)⁻¹ := inv_anti₀ hpos1 h1
          _ = L ^ 2 / (Real.pi ^ 2 * ((j + K + 1 : ℕ) : ℝ) ^ 2) := by
                have heq : ((j + (K + 1) : ℕ) : ℝ) = ((j + K + 1 : ℕ) : ℝ) := by
                  push_cast; ring
                rw [heq]; field_simp [hLpos.ne', Real.pi_ne_zero, hjk1.ne']
          _ ≤ L ^ 2 / (4 * (((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ))) := by
                refine div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) ?_
                have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
                have hle : ((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ) ≤
                    ((j + K + 1 : ℕ) : ℝ) ^ 2 := by
                  have : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by
                    exact_mod_cast Nat.le_succ (j + K)
                  nlinarith
                nlinarith
          _ = (L ^ 2 / 4) * (1 / (((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ))) := by ring
      have htele_sum : ∑ j ∈ Finset.range M,
          ((1 / ((j + K : ℕ) : ℝ)) - (1 / ((j + K + 1 : ℕ) : ℝ))) =
          1 / (K : ℝ) - 1 / ((M + K : ℕ) : ℝ) := by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          have : ((M + 1 + K : ℕ) : ℝ) = ((M + K + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
      calc
        ∑ j ∈ Finset.range M, f (j + (K + 1))
            ≤ ∑ j ∈ Finset.range M,
                (L ^ 2 / 4) * ((1 / ((j + K : ℕ) : ℝ)) - (1 / ((j + K + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ htele j
        _ = (L ^ 2 / 4) * (1 / (K : ℝ) - 1 / ((M + K : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum, htele_sum]
        _ ≤ (L ^ 2 / 4) * (1 / (K : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : (0 : ℝ) ≤ 1 / ((M + K : ℕ) : ℝ) := by positivity
              linarith
        _ ≤ (L ^ 2 / 4) * (1 / L) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hLpos hKL) (by positivity)
        _ = L / 4 := by field_simp [hLpos.ne']
    linarith
  linarith

/-- **Poisson summation for the Gaussian-smoothed Schrödingerisation kernel**:
For any `A` with `(hermitianPart A).PosSemidef`, `t ≥ 0`, `σ ∈ (0, 1]`, `L > 0`, and `p : ℝ`,
the infinite discrete frequency sum with step `Δη = π / L` equals the sum of spatial translates
`∑'_{m : ℤ} W_σ(t, p + 2 m L)`. -/
theorem poisson_smoothedKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : (hermitianPart A).PosSemidef)
    {t σ L : ℝ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hL : 0 < L) (p : ℝ) :
    ((L : ℂ)⁻¹) •
      (∑' n : ℤ,
        (Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) : ℂ) •
          schrodingerisationIntegrand (hermitianPart A) (skewHermitianPart A) t p
            (((n : ℝ) * Real.pi / L : ℝ) : ℂ)) =
      ∑' m : ℤ, smoothedKernel (hermitianPart A) (skewHermitianPart A) t σ
        (p + 2 * (m : ℝ) * L) := by
  set H := hermitianPart A
  set Hbar := skewHermitianPart A
  have hHbar : Hbar.IsHermitian := skewHermitianPart_isHermitian A
  have hsumm_n : Summable (fun n : ℤ ↦
      (Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) : ℂ) •
        schrodingerisationIntegrand H Hbar t p (((n : ℝ) * Real.pi / L : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℤ ↦ (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹)
      (summable_inv_one_add_freq_sq hL) fun n ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (by norm_num))
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hexp1)
      (norm_schrodingerisationIntegrand_real_le hH hHbar ht p _)
  have hsumm_m : Summable (fun m : ℤ ↦ smoothedKernel H Hbar t σ (p + 2 * (m : ℝ) * L)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (-L) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    constructor
    · -- `m = k ≥ 0`: eventually `p + 2 k L ≥ 1`, so `‖W_σ‖ ≤ 4 e^{-p/2} (e^{-L})^k`
      set K₀ : ℕ := Nat.ceil (max 0 ((1 - p) / (2 * L)))
      rw [← summable_nat_add_iff K₀]
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ (4 * Real.exp (-(p + 2 * (K₀ : ℝ) * L) / 2)) * (Real.exp (-L)) ^ k)
        (hgeom.mul_left _) fun k ↦ ?_
      have hp1 : 1 ≤ p + 2 * (((k + K₀ : ℕ) : ℝ)) * L := by
        have hK₀ : (1 - p) / (2 * L) ≤ (K₀ : ℝ) :=
          le_trans (le_max_right _ _) (Nat.le_ceil _)
        have h1 : 1 - p ≤ (K₀ : ℝ) * (2 * L) := (div_le_iff₀ (by positivity)).mp hK₀
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hdec := smoothedKernel_right_decay hH ht hσ0 hσ1 hp1
      refine le_trans hdec (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    · -- `m = -k ≤ 0`: `‖W_σ(p - 2 k L)‖ ≤ 4 e^{(p - 2 k L + t ‖H‖)/2} = C * (e^{-L})^k`
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦
          (4 * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) / 2)) *
            (Real.exp (-L)) ^ k)
        (hgeom.mul_left _) fun k ↦ ?_
      have hdec := smoothedKernel_left_decay hH hHbar ht hσ0 hσ1 (p + 2 * ((-(k : ℤ) : ℤ) : ℝ) * L)
      refine le_trans hdec (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
  -- Check operator equality on every matrix entry `(r, c)` via scalar Poisson summation!
  ext v r
  have hv_sum : v = ∑ c : ι, v.ofLp c • EuclideanSpace.single c 1 := by
    ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro c _ hc; simp [EuclideanSpace.single, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hv_sum, map_sum, map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  -- Coordinate evaluation CLM `evalRC : (E →L[ℂ] E) →L[ℂ] ℂ`
  let evalRC : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℂ] ℂ :=
    (EuclideanSpace.proj r).comp (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single c 1))
  have hlhs_eval : evalRC (((L : ℂ)⁻¹) • ∑' n : ℤ,
        (Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) : ℂ) •
          schrodingerisationIntegrand H Hbar t p (((n : ℝ) * Real.pi / L : ℝ) : ℂ)) =
      ∑' n : ℤ, ((L : ℂ)⁻¹) * (Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) : ℂ) *
        evalRC (schrodingerisationIntegrand H Hbar t p (((n : ℝ) * Real.pi / L : ℝ) : ℂ)) := by
    rw [map_smul, ← (hsumm_n.hasSum.map evalRC evalRC.continuous).tsum_eq, smul_eq_mul,
      ← tsum_mul_left]
    congr 1; ext n; dsimp only [Function.comp_def]; rw [map_smul, smul_eq_mul, mul_assoc]
  have hrhs_eval : evalRC (∑' m : ℤ, smoothedKernel H Hbar t σ (p + 2 * (m : ℝ) * L)) =
      ∑' m : ℤ, evalRC (smoothedKernel H Hbar t σ (p + 2 * (m : ℝ) * L)) :=
    (hsumm_m.hasSum.map evalRC evalRC.continuous).tsum_eq.symm
  have heval_eq : ∀ T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
      (T (EuclideanSpace.single c 1)).ofLp r = evalRC T := fun T ↦ by simp [evalRC]
  rw [heval_eq, heval_eq, hlhs_eval, hrhs_eval]
  -- Define scalar `f : ℝ → ℂ` and apply `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`!
  let f : ℝ → ℂ := fun x ↦
    ((L : ℂ)⁻¹) * (Real.exp (-(σ ^ 2 * (x * Real.pi / L) ^ 2) / 2) : ℂ) *
      evalRC (schrodingerisationIntegrand H Hbar t p ((x * Real.pi / L : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    have hlin : Continuous (fun x : ℝ ↦ x * Real.pi / L) :=
      (continuous_id.mul continuous_const).div_const L
    have h1 : Continuous (fun x : ℝ ↦
        (Real.exp (-(σ ^ 2 * (x * Real.pi / L) ^ 2) / 2) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (((continuous_const.mul (hlin.pow 2)).neg).div_const 2))
    have h2 : Continuous (fun x : ℝ ↦
        evalRC (schrodingerisationIntegrand H Hbar t p ((x * Real.pi / L : ℝ) : ℂ))) :=
      evalRC.continuous.comp ((continuous_schrodingerisationIntegrand_real H Hbar t p).comp hlin)
    exact (continuous_const.mul h1).mul h2
  have hf_bigO : Asymptotics.IsBigO (cocompact ℝ) f (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨L / Real.pi ^ 2, ?_⟩
    have hmem : {x : ℝ | 1 ≤ |x|} ∈ cocompact ℝ := by
      have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ {x : ℝ | 1 ≤ |x|} := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        simp only [Set.mem_ofPred_eq]
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact Filter.mem_of_superset (isCompact_Icc.compl_mem_cocompact) hsub
    filter_upwards [hmem] with x hx
    have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hnorm_rhs : ‖|x| ^ (-(2 : ℝ))‖ = (x ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.rpow_neg (abs_nonneg x),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hnorm_rhs]
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : Real.exp (-(σ ^ 2 * (x * Real.pi / L) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (by norm_num))
    have hrc : ‖evalRC (schrodingerisationIntegrand H Hbar t p ((x * Real.pi / L : ℝ) : ℂ))‖ ≤
        (1 + (x * Real.pi / L) ^ 2)⁻¹ :=
      le_trans (entry_norm_le_opNorm _ r c)
        (norm_schrodingerisationIntegrand_real_le hH hHbar ht p _)
    have hinv_le : (1 + (x * Real.pi / L) ^ 2)⁻¹ ≤ (L ^ 2 / Real.pi ^ 2) * (x ^ 2)⁻¹ := by
      have hx2 : 0 < x ^ 2 := by nlinarith [sq_abs x]
      have hxne : x ≠ 0 := abs_pos.mp hx_pos
      have hsq : (x * Real.pi / L) ^ 2 ≤ 1 + (x * Real.pi / L) ^ 2 := by linarith
      calc
        (1 + (x * Real.pi / L) ^ 2)⁻¹ ≤ ((x * Real.pi / L) ^ 2)⁻¹ :=
          inv_anti₀ (by have := Real.pi_pos; positivity) hsq
        _ = (L ^ 2 / Real.pi ^ 2) * (x ^ 2)⁻¹ := by
          field_simp [hL.ne', Real.pi_ne_zero, hx2.ne']
    calc
      L⁻¹ * Real.exp (-(σ ^ 2 * (x * Real.pi / L) ^ 2) / 2) *
          ‖evalRC (schrodingerisationIntegrand H Hbar t p ((x * Real.pi / L : ℝ) : ℂ))‖
          ≤ L⁻¹ * 1 * ((L ^ 2 / Real.pi ^ 2) * (x ^ 2)⁻¹) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr hL.le))
              (le_trans hrc hinv_le) (norm_nonneg _) (by positivity)
            exact h1
      _ = L / Real.pi ^ 2 * (x ^ 2)⁻¹ := by field_simp [hL.ne']
  have hFf_eq : ∀ m : ℤ,
      𝓕 f (m : ℝ) = evalRC (smoothedKernel H Hbar t σ (p + 2 * (m : ℝ) * L)) := by
    intro m
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hchg := MeasureTheory.Measure.integral_comp_mul_right
      (fun η : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((L / Real.pi * η : ℝ) : ℂ) * (m : ℂ)) *
          ((L : ℂ)⁻¹) * (Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℂ) *
          evalRC (schrodingerisationIntegrand H Hbar t p (η : ℂ)))
      (Real.pi / L)
    have hpre : (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * (m : ℝ)) * Complex.I) • f x) =
      fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((L / Real.pi * (x * (Real.pi / L)) : ℝ) : ℂ) *
            (m : ℂ)) *
          ((L : ℂ)⁻¹) * (Real.exp (-(σ ^ 2 * (x * (Real.pi / L)) ^ 2) / 2) : ℂ) *
          evalRC (schrodingerisationIntegrand H Hbar t p ((x * (Real.pi / L) : ℝ) : ℂ)) := by
      ext x
      have hcancel : L / Real.pi * (x * (Real.pi / L)) = x := by
        field_simp [hL.ne', Real.pi_ne_zero]
      have hmul : x * (Real.pi / L) = x * Real.pi / L := by ring
      have hexp : Complex.exp (↑(-2 * Real.pi * x * (m : ℝ)) * Complex.I) =
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (m : ℂ)) := by
        congr 1; push_cast; ring
      rw [hcancel, hmul, smul_eq_mul, hexp]
      dsimp only [f]; ring
    rw [hpre, hchg, abs_of_pos (inv_pos.mpr (div_pos Real.pi_pos hL)), inv_div]
    rw [Complex.real_smul, ← integral_const_mul]
    unfold smoothedKernel
    have hint_sm : Integrable (fun η : ℝ ↦
        (Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℂ) •
          schrodingerisationIntegrand H Hbar t (p + 2 * (m : ℝ) * L) (η : ℂ)) := by
      refine (integrable_schrodingerisationIntegrand hH hHbar ht (p + 2 * (m : ℝ) * L)).norm.mono'
        ?_ (ae_of_all _ fun η ↦ ?_)
      · exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2))).smul
          (continuous_schrodingerisationIntegrand_real H Hbar t _)).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg η]))
    rw [map_smul, ← evalRC.integral_comp_comm hint_sm, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hshift : schrodingerisationIntegrand H Hbar t (p + 2 * (m : ℝ) * L) (η : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((L / Real.pi * η : ℝ) : ℂ) * (m : ℂ)) •
          schrodingerisationIntegrand H Hbar t p (η : ℂ) := by
      rw [schrodingerisationIntegrand_apply, schrodingerisationIntegrand_apply, smul_smul]
      congr 1
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpiC]; ring
    dsimp only
    rw [hshift, smul_smul, map_smul, smul_eq_mul]
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hLC]
  have hFf_sum : Summable (fun m : ℤ ↦ 𝓕 f (m : ℝ)) := by
    simp_rw [hFf_eq]
    exact (hsumm_m.hasSum.map evalRC evalRC.continuous).summable
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont
    (by norm_num : (1 : ℝ) < 2) hf_bigO hFf_sum 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  simpa only [hFf_eq] using hpois

end Papers.arxiv_2212_13969
