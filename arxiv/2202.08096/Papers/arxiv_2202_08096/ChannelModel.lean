module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Xie, Yongpeng Wu, Jianping An,
   Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao, "Massive Unsourced
   Random Access: Exploiting Angular Domain Sparsity", arXiv:2202.08096 (v1),
   https://arxiv.org/abs/2202.08096. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Channel Model, Angular Transformation, and Main-Lobe Analysis

This module formalizes the 3D-MIMO uniform planar array (UPA) spatial and angular-domain channel
model, the unsourced random access (URA) signal model, unitary Gaussian noise invariance,
inactive-codeword row-sparsity probability, realification equivalence, and the Appendix A
Dirichlet-kernel main-lobe analysis from Xie, Wu, An, Gao, Zhang, Xing, Wong, and Xiao,
*Massive Unsourced Random Access: Exploiting Angular Domain Sparsity* (`arXiv:2202.08096v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `steeringVec`, `dftMatrix`, `upaUnitary`: normalized ULA steering vectors, unitary DFT
  matrices (`dftMatrix_mem_unitaryGroup`), and the Kronecker UPA transform
  (`upaUnitary_mem_unitaryGroup`).
* `elevFreq`, `horizFreq`, `spatialChannelMatrix`, `angularChannelMatrix`,
  `spatialChannelVec`, `angularChannelVec`: 3D-MIMO spatial and angular-domain channels, the
  bilinear DFT expansion (`angularChannelMatrix_spatialChannelMatrix`), and exact Kronecker
  vectorization equivalence (`angularChannelVec_vectorizeMatrix`,
  `angularChannelVec_spatialChannelVec`).
* `IsCodewordSelection`, `codewordSelectionMatrix`, `spatialReceivedSignal`,
  `angularReceivedSignal`: URA system model and active-user sum representation.
* `unitary_noise_invariance`, `upa_noise_invariance`: invariance of circularly symmetric
  proper complex AWGN under right multiplication by `U.map star` for unitary `U`.
* `inactiveRow_prob`, `inactiveRow_card_ratio`: exact inactive-row probability `(1 - C⁻¹)^K_a`.
* `realifyCols`, `realify_signal_col_equiv`, `realify_signal_equiv`: complex-to-real
  system-model equivalence.
* `dirichletKernel_norm_eq`, `dirichletKernel_eq_one_of_sin_eq_zero`,
  `exists_wrapped_grid_dist`, `mainLobe_lower_bound`, `dirichletKernel_norm_eq_one_iff`:
  Dirichlet-kernel magnitudes and periodic main-lobe lower bounds.
* `appendixA_magnitude_formula_false`, `appendixA_v2_empty_counterexample`: counterexamples for
  the two source discrepancies in Appendix A, alongside repaired statements.
* `intended_domain_witness_valid`: explicit non-degenerate witness with `M_v = 4`, `M_h = 4`,
  `L = 2`, `C = 4`, `K_a = 2`.

## Source correspondence

* §II.A (eqs. (1)-(7)): `steeringVec`, `dftMatrix`, `upaUnitary`, `elevFreq`, `horizFreq`,
  `spatialChannelMatrix`, `angularChannelMatrix`, `spatialChannelVec`, `angularChannelVec`.
* §II.B (eqs. (8)-(9)): `IsCodewordSelection`, `spatialReceivedSignal`, `angularReceivedSignal`,
  `unitary_noise_invariance`, `upa_noise_invariance`.
* §IV.A (line 160, eqs. (10)-(11)): `inactiveRow_prob`, `realify_signal_equiv`.
* Appendix A (eqs. (50)-(52)): `dirichletKernel_norm_eq`,
  `appendixA_magnitude_formula_false`, `appendixA_v2_empty_counterexample`,
  `exists_wrapped_grid_dist`, `mainLobe_lower_bound`.

## Formalization Notes

* **Appendix A Dirichlet prefactor** (`arXiv:2202.08096v1`, Appendix A, eq. (50)): the paper
  states the magnitude of `u_v(m_v)` with prefactor `1 / √M_v`, whereas both `U_v` and `e_v`
  carry `1 / √M_v` normalization so the true prefactor is `1 / M_v` (`dirichletKernel_norm_eq`).
  For `M = 4, m = 0, ω = 1 / 8`, the `1 / √M` expression strictly exceeds `1` while the true
  norm is strictly less than `1` (`appendixA_magnitude_formula_false`).
* **Appendix A horizontal main-lobe inequality** (`arXiv:2202.08096v1`, Appendix A, eq. (52),
  `\eqref{v2}`): the paper omits periodic wrap modulo `1` on the spatial frequency, stating
  `|sin φ cos θ - (m_h - 1) / (Δ M_h)| < 1 / (Δ M_h)`. For `Δ = 1 / 2`, `M_h = 4`,
  `φ = -π / 2`, `θ = 0` in `[-π / 2, π / 2]`, this fails for all four indices even though
  index `2` achieves norm `1` (`appendixA_v2_empty_counterexample`). The repaired condition uses
  periodic wrap distance modulo `1` (`exists_wrapped_grid_dist`, `mainLobe_lower_bound`).
-/

public section

noncomputable section

open scoped Kronecker ComplexOrder Matrix

namespace Papers.arxiv_2202_08096

/-! ### 1. Steering vectors, DFT matrices, and UPA unitary transform -/

/-- Normalized ULA steering vector of length `M` at spatial frequency `ω`. -/
def steeringVec (M : ℕ) (ω : ℝ) : Fin M → ℂ :=
  fun m => (Real.sqrt M : ℂ)⁻¹ * Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * ω)

theorem steeringVec_def (M : ℕ) (ω : ℝ) :
    steeringVec M ω =
      fun m : Fin M =>
        (Real.sqrt M : ℂ)⁻¹ * Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * ω) :=
  (rfl)

@[simp, grind =]
theorem steeringVec_apply (M : ℕ) (ω : ℝ) (m : Fin M) :
    steeringVec M ω m =
      (Real.sqrt M : ℂ)⁻¹ * Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * ω) :=
  (rfl)

/-- Shifting the spatial frequency by an integer leaves the steering vector unchanged. -/
theorem steeringVec_add_int (M : ℕ) (ω : ℝ) (k : ℤ) :
    steeringVec M (ω + k) = steeringVec M ω := by
  ext m
  simp only [steeringVec_apply, Complex.ofReal_add, Complex.ofReal_intCast]
  have hexp :
      -Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * ((ω : ℂ) + (k : ℂ)) =
        -Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * ω +
          ((-(m : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Subtracting an integer from the spatial frequency leaves the steering vector unchanged. -/
theorem steeringVec_sub_int (M : ℕ) (ω : ℝ) (k : ℤ) :
    steeringVec M (ω - k) = steeringVec M ω := by
  simpa [sub_eq_add_neg, Int.cast_neg] using steeringVec_add_int M ω (-k)

/-- The `M × M` unitary discrete Fourier transform matrix whose `k`-th column is
`steeringVec M (k / M)`. -/
def dftMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m k => steeringVec M (((k : ℕ) : ℝ) / M) m

theorem dftMatrix_def (M : ℕ) :
    dftMatrix M = Matrix.of fun (m k : Fin M) => steeringVec M (((k : ℕ) : ℝ) / M) m := (rfl)

@[simp, grind =]
theorem dftMatrix_apply (M : ℕ) (m k : Fin M) :
    dftMatrix M m k = steeringVec M (((k : ℕ) : ℝ) / M) m := (rfl)

/-- The DFT matrix is symmetric. -/
theorem dftMatrix_transpose (M : ℕ) : (dftMatrix M)ᵀ = dftMatrix M := by
  ext m k
  simp only [Matrix.transpose_apply, dftMatrix_apply, steeringVec_apply, Complex.ofReal_div,
    Complex.ofReal_natCast]
  congr 2; ring

private theorem norm_exp_I_two_pi (r : ℝ) :
    ‖Complex.exp (Complex.I * 2 * Real.pi * (r : ℂ))‖ = 1 := by
  have hre : Complex.I * 2 * Real.pi * (r : ℂ) = (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hre, Complex.norm_exp_ofReal_mul_I]

private theorem star_steeringVec_mul_steeringVec (M : ℕ) (ω₁ ω₂ : ℝ) (n : Fin M) :
    star (steeringVec M ω₁ n) * steeringVec M ω₂ n =
      (M : ℂ)⁻¹ * (Complex.exp (Complex.I * 2 * Real.pi * ((ω₁ : ℂ) - ω₂))) ^ (n : ℕ) := by
  have hsqrt : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = M := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg M)
  have hconj :
      star (Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₁)) =
        Complex.exp (Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₁) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal, map_ofNat]
  have hinv : star ((Real.sqrt M : ℂ)⁻¹) * (Real.sqrt M : ℂ)⁻¹ = (M : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsqrt]
  have hpow :
      (Complex.exp (Complex.I * 2 * Real.pi * ((ω₁ : ℂ) - ω₂))) ^ (n : ℕ) =
        Complex.exp (Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ((ω₁ : ℂ) - ω₂)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [steeringVec_apply, steeringVec_apply, star_mul, hconj, hpow]
  calc
    Complex.exp (Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₁) * star ((Real.sqrt M : ℂ)⁻¹) *
        ((Real.sqrt M : ℂ)⁻¹ * Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₂)) =
      (star ((Real.sqrt M : ℂ)⁻¹) * (Real.sqrt M : ℂ)⁻¹) *
        (Complex.exp (Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₁) *
          Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ω₂)) := by ring
    _ = (M : ℂ)⁻¹ *
          Complex.exp (Complex.I * 2 * Real.pi * ((n : ℕ) : ℂ) * ((ω₁ : ℂ) - ω₂)) := by
      rw [hinv, ← Complex.exp_add]; congr 2; ring

private theorem dft_inner_sum_eq (M : ℕ) (ω : ℝ) (m : Fin M) :
    ((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m =
      (M : ℂ)⁻¹ *
        ∑ n : Fin M,
          (Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω))) ^ (n : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, dftMatrix_apply,
    star_steeringVec_mul_steeringVec, Finset.mul_sum]
  congr 1
  ext n
  simp [Complex.ofReal_div, Complex.ofReal_natCast]

/-- For `M > 0`, the columns of `dftMatrix M` are orthonormal: `Uᴴ * U = 1`. -/
theorem dftMatrix_conjTranspose_mul_self {M : ℕ} (hM : 0 < M) :
    (dftMatrix M)ᴴ * dftMatrix M = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ m : Fin M, (dftMatrix M)ᴴ i m * dftMatrix M m j) =
        (M : ℂ)⁻¹ *
          ∑ m : Fin M,
            (Complex.exp
              (Complex.I * 2 * Real.pi * ((((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) / M))) ^ (m : ℕ) := by
    simp only [Matrix.conjTranspose_apply, dftMatrix_apply, star_steeringVec_mul_steeringVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub :
        ((((i : ℕ) : ℝ) / M : ℝ) : ℂ) - ((((j : ℕ) : ℝ) / M : ℝ) : ℂ) =
          (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) / M := by
      push_cast; ring
    rw [hsub]
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp [Nat.cast_ne_zero.mpr hM.ne']
  · set z : ℂ :=
      Complex.exp (Complex.I * 2 * Real.pi * ((((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) / M))
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hz1 : z ≠ 1 := by
      intro hz
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) / M) = (k : ℂ) :=
        mul_right_cancel₀ h2piI (by linear_combination hk)
      have hIntC : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) = ((k * (M : ℤ) : ℤ) : ℂ) := by
        push_cast; exact (div_eq_iff hM0).mp hdiv
      have hInt : (i : ℤ) - (j : ℤ) = k * (M : ℤ) := Int.cast_inj.mp hIntC
      have hk0 : k = 0 := by nlinarith [i.isLt, j.isLt]
      rw [hk0, zero_mul, sub_eq_zero] at hInt
      exact hij (Fin.ext (Int.ofNat.inj hInt))
    have hzM : z ^ M = 1 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]
      have hexp :
          (M : ℂ) * (Complex.I * 2 * Real.pi * ((((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) / M)) =
            (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM0]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ m : Fin M, z ^ (m : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n), geom_sum_eq hz1, hzM, sub_self, zero_div]
    rw [hgeom, mul_zero, eq_comm, ite_eq_right_iff]
    intro h; exact absurd h hij

/-- For `M > 0`, `dftMatrix M` belongs to `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem dftMatrix_mem_unitaryGroup {M : ℕ} (hM : 0 < M) :
    dftMatrix M ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (dftMatrix_conjTranspose_mul_self hM)

/-- For `M > 0`, `U * Uᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose {M : ℕ} (hM : 0 < M) :
    dftMatrix M * (dftMatrix M)ᴴ = 1 :=
  (dftMatrix_mem_unitaryGroup hM).2

/-- Evaluating `(dftMatrix M)ᴴ` on an on-grid steering vector yields a standard basis vector. -/
theorem dftMatrix_conjTranspose_mulVec_steeringVec_grid {M : ℕ} (hM : 0 < M)
    (m₀ : Fin M) (k : ℤ) :
    (dftMatrix M)ᴴ *ᵥ steeringVec M (((m₀ : ℕ) : ℝ) / M + k) = Pi.single m₀ 1 := by
  rw [steeringVec_add_int]
  ext m
  have hmul :
      ((dftMatrix M)ᴴ *ᵥ steeringVec M (((m₀ : ℕ) : ℝ) / M)) m =
        ((dftMatrix M)ᴴ * dftMatrix M) m m₀ := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hmul, dftMatrix_conjTranspose_mul_self hM, Matrix.one_apply, Pi.single_apply]

/-- The UPA angular transformation matrix `U = U_h ⊗ U_v`. -/
def upaUnitary (M_v M_h : ℕ) : Matrix (Fin M_h × Fin M_v) (Fin M_h × Fin M_v) ℂ :=
  dftMatrix M_h ⊗ₖ dftMatrix M_v

theorem upaUnitary_def (M_v M_h : ℕ) :
    upaUnitary M_v M_h = dftMatrix M_h ⊗ₖ dftMatrix M_v := (rfl)

@[simp, grind =]
theorem upaUnitary_apply (M_v M_h : ℕ) (i j : Fin M_h × Fin M_v) :
    upaUnitary M_v M_h i j = dftMatrix M_h i.1 j.1 * dftMatrix M_v i.2 j.2 := (rfl)

/-- For `M_v, M_h > 0`, `(upaUnitary M_v M_h)ᴴ * upaUnitary M_v M_h = 1`. -/
theorem upaUnitary_conjTranspose_mul_self {M_v M_h : ℕ} (hv : 0 < M_v) (hh : 0 < M_h) :
    (upaUnitary M_v M_h)ᴴ * upaUnitary M_v M_h = 1 := by
  rw [upaUnitary_def, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    dftMatrix_conjTranspose_mul_self hh, dftMatrix_conjTranspose_mul_self hv,
    Matrix.one_kronecker_one]

/-- For `M_v, M_h > 0`, `upaUnitary M_v M_h * (upaUnitary M_v M_h)ᴴ = 1`. -/
theorem upaUnitary_mul_conjTranspose {M_v M_h : ℕ} (hv : 0 < M_v) (hh : 0 < M_h) :
    upaUnitary M_v M_h * (upaUnitary M_v M_h)ᴴ = 1 := by
  rw [upaUnitary_def, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    dftMatrix_mul_conjTranspose hh, dftMatrix_mul_conjTranspose hv, Matrix.one_kronecker_one]

/-- For `M_v, M_h > 0`, `upaUnitary M_v M_h` is unitary. -/
theorem upaUnitary_mem_unitaryGroup {M_v M_h : ℕ} (hv : 0 < M_v) (hh : 0 < M_h) :
    upaUnitary M_v M_h ∈ Matrix.unitaryGroup (Fin M_h × Fin M_v) ℂ :=
  Matrix.kronecker_mem_unitary (dftMatrix_mem_unitaryGroup hh) (dftMatrix_mem_unitaryGroup hv)

/-! ### 2. 3D-MIMO Spatial and Angular-Domain Channels -/

/-- Normalized half-wavelength antenna element spacing ratio `Δ = 1 / 2`. -/
def halfWavelengthSpacing : ℝ := 1 / 2

theorem halfWavelengthSpacing_def : halfWavelengthSpacing = 1 / 2 := (rfl)

/-- Elevation spatial frequency `Ω^v = Δ * cos φ`. -/
def elevFreq (Δ φ : ℝ) : ℝ := Δ * Real.cos φ

theorem elevFreq_def (Δ φ : ℝ) : elevFreq Δ φ = Δ * Real.cos φ := (rfl)

@[simp, grind =]
theorem elevFreq_apply (Δ φ : ℝ) : elevFreq Δ φ = Δ * Real.cos φ := (rfl)

/-- Horizontal spatial frequency `Ω^h = Δ * sin φ * cos θ`. -/
def horizFreq (Δ φ θ : ℝ) : ℝ := Δ * Real.sin φ * Real.cos θ

theorem horizFreq_def (Δ φ θ : ℝ) : horizFreq Δ φ θ = Δ * Real.sin φ * Real.cos θ := (rfl)

@[simp, grind =]
theorem horizFreq_apply (Δ φ θ : ℝ) : horizFreq Δ φ θ = Δ * Real.sin φ * Real.cos θ := (rfl)

/-- Under `Δ = 1 / 2` and `φ ∈ [-π/2, π/2]`, `elevFreq` lies in `[0, 1/2]`. -/
theorem elevFreq_mem_Icc {φ : ℝ} (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    elevFreq halfWavelengthSpacing φ ∈ Set.Icc 0 (1 / 2) := by
  have hcos_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  rw [elevFreq_def, halfWavelengthSpacing_def]
  exact ⟨by positivity, by linarith⟩

/-- Under `Δ = 1 / 2` and `θ ∈ [-π/2, π/2]`, `horizFreq` lies in `[-1/2, 1/2]`. -/
theorem horizFreq_mem_Icc (φ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    horizFreq halfWavelengthSpacing φ θ ∈ Set.Icc (-(1 / 2)) (1 / 2) := by
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hprod : |Real.sin φ * Real.cos θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hcos_nonneg]
    calc
      |Real.sin φ| * Real.cos θ ≤ 1 * Real.cos θ := by gcongr; exact Real.abs_sin_le_one φ
      _ ≤ 1 := by linarith [Real.cos_le_one θ]
  rw [horizFreq_def, halfWavelengthSpacing_def, mul_assoc]
  obtain ⟨h1, h2⟩ := abs_le.mp hprod
  exact ⟨by linarith, by linarith⟩

/-- 3D-MIMO spatial-domain channel matrix `H̃_k ∈ ℂ^{M_v × M_h}`. -/
def spatialChannelMatrix (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ) :
    Matrix (Fin M_v) (Fin M_h) ℂ :=
  ∑ l : Fin L, g l • Matrix.vecMulVec (steeringVec M_v (Ωv l)) (steeringVec M_h (Ωh l))

theorem spatialChannelMatrix_def (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ) :
    spatialChannelMatrix M_v M_h L g Ωv Ωh =
      ∑ l : Fin L, g l • Matrix.vecMulVec (steeringVec M_v (Ωv l)) (steeringVec M_h (Ωh l)) :=
  (rfl)

@[simp, grind =]
theorem spatialChannelMatrix_apply (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ)
    (mv : Fin M_v) (mh : Fin M_h) :
    spatialChannelMatrix M_v M_h L g Ωv Ωh mv mh =
      ∑ l : Fin L, g l * (steeringVec M_v (Ωv l) mv * steeringVec M_h (Ωh l) mh) := by
  simp [spatialChannelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Angular-domain matrix channel `H_k = U_vᴴ * H̃_k * U_h^*`. -/
def angularChannelMatrix {M_v M_h : ℕ} (H_tilde : Matrix (Fin M_v) (Fin M_h) ℂ) :
    Matrix (Fin M_v) (Fin M_h) ℂ :=
  (dftMatrix M_v)ᴴ * H_tilde * (dftMatrix M_h).map star

theorem angularChannelMatrix_def {M_v M_h : ℕ} (H_tilde : Matrix (Fin M_v) (Fin M_h) ℂ) :
    angularChannelMatrix H_tilde = (dftMatrix M_v)ᴴ * H_tilde * (dftMatrix M_h).map star :=
  (rfl)

/-- Bilinear path expansion of the angular-domain channel matrix. -/
theorem angularChannelMatrix_spatialChannelMatrix (M_v M_h L : ℕ) (g : Fin L → ℂ)
    (Ωv Ωh : Fin L → ℝ) :
    angularChannelMatrix (spatialChannelMatrix M_v M_h L g Ωv Ωh) =
      ∑ l : Fin L,
        g l • Matrix.vecMulVec ((dftMatrix M_v)ᴴ *ᵥ steeringVec M_v (Ωv l))
          ((dftMatrix M_h)ᴴ *ᵥ steeringVec M_h (Ωh l)) := by
  ext mv mh
  simp only [angularChannelMatrix_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
    spatialChannelMatrix_apply, smul_eq_mul]
  calc
    ∑ j : Fin M_h,
        (∑ i : Fin M_v,
          (dftMatrix M_v)ᴴ mv i *
            ∑ l : Fin L, g l * (steeringVec M_v (Ωv l) i * steeringVec M_h (Ωh l) j)) *
          star (dftMatrix M_h j mh) =
        ∑ j : Fin M_h, ∑ l : Fin L, ∑ i : Fin M_v,
          (dftMatrix M_v)ᴴ mv i * (g l * (steeringVec M_v (Ωv l) i * steeringVec M_h (Ωh l) j)) *
            star (dftMatrix M_h j mh) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi :
          (∑ i : Fin M_v,
            (dftMatrix M_v)ᴴ mv i *
              ∑ l : Fin L, g l * (steeringVec M_v (Ωv l) i * steeringVec M_h (Ωh l) j)) =
            ∑ l : Fin L, ∑ i : Fin M_v,
              (dftMatrix M_v)ᴴ mv i *
                (g l * (steeringVec M_v (Ωv l) i * steeringVec M_h (Ωh l) j)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hi, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
    _ = ∑ l : Fin L, ∑ j : Fin M_h, ∑ i : Fin M_v,
          (dftMatrix M_v)ᴴ mv i * (g l * (steeringVec M_v (Ωv l) i * steeringVec M_h (Ωh l) j)) *
            star (dftMatrix M_h j mh) := Finset.sum_comm
    _ = ∑ l : Fin L,
          g l * ((∑ i : Fin M_v, (dftMatrix M_v)ᴴ mv i * steeringVec M_v (Ωv l) i) *
            ∑ j : Fin M_h, (dftMatrix M_h)ᴴ mh j * steeringVec M_h (Ωh l) j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply]; ring

/-- Kronecker product of two vectors `u : α → R` and `v : β → R`. -/
def vecKron {α β R : Type*} [Mul R] (u : α → R) (v : β → R) : α × β → R :=
  fun p => u p.1 * v p.2

theorem vecKron_def {α β R : Type*} [Mul R] (u : α → R) (v : β → R) :
    vecKron u v = fun p => u p.1 * v p.2 := (rfl)

@[simp, grind =]
theorem vecKron_apply {α β R : Type*} [Mul R] (u : α → R) (v : β → R) (p : α × β) :
    vecKron u v p = u p.1 * v p.2 := (rfl)

/-- Vectorized spatial-domain channel `h̃_k = ∑_l g_{k,l} e_h(Ω^h) ⊗ e_v(Ω^v)`. -/
def spatialChannelVec (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ) :
    Fin M_h × Fin M_v → ℂ :=
  ∑ l : Fin L, g l • vecKron (steeringVec M_h (Ωh l)) (steeringVec M_v (Ωv l))

theorem spatialChannelVec_def (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ) :
    spatialChannelVec M_v M_h L g Ωv Ωh =
      ∑ l : Fin L, g l • vecKron (steeringVec M_h (Ωh l)) (steeringVec M_v (Ωv l)) := (rfl)

@[simp, grind =]
theorem spatialChannelVec_apply (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ)
    (p : Fin M_h × Fin M_v) :
    spatialChannelVec M_v M_h L g Ωv Ωh p =
      ∑ l : Fin L, g l * (steeringVec M_h (Ωh l) p.1 * steeringVec M_v (Ωv l) p.2) := by
  simp [spatialChannelVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Vectorized angular-domain channel `h_k = Uᴴ *ᵥ h̃_k`. -/
def angularChannelVec {M_v M_h : ℕ} (h_tilde : Fin M_h × Fin M_v → ℂ) :
    Fin M_h × Fin M_v → ℂ :=
  (upaUnitary M_v M_h)ᴴ *ᵥ h_tilde

theorem angularChannelVec_def {M_v M_h : ℕ} (h_tilde : Fin M_h × Fin M_v → ℂ) :
    angularChannelVec h_tilde = (upaUnitary M_v M_h)ᴴ *ᵥ h_tilde := (rfl)

@[simp, grind =]
theorem angularChannelVec_apply {M_v M_h : ℕ} (h_tilde : Fin M_h × Fin M_v → ℂ)
    (p : Fin M_h × Fin M_v) :
    angularChannelVec h_tilde p = ((upaUnitary M_v M_h)ᴴ *ᵥ h_tilde) p := (rfl)

/-- Column-major vectorization of an `M_v × M_h` matrix into `Fin M_h × Fin M_v → ℂ`. -/
def vectorizeMatrix {M_v M_h : ℕ} (H : Matrix (Fin M_v) (Fin M_h) ℂ) :
    Fin M_h × Fin M_v → ℂ :=
  fun p => H p.2 p.1

theorem vectorizeMatrix_def {M_v M_h : ℕ} (H : Matrix (Fin M_v) (Fin M_h) ℂ) :
    vectorizeMatrix H = fun p => H p.2 p.1 := (rfl)

@[simp, grind =]
theorem vectorizeMatrix_apply {M_v M_h : ℕ} (H : Matrix (Fin M_v) (Fin M_h) ℂ)
    (p : Fin M_h × Fin M_v) :
    vectorizeMatrix H p = H p.2 p.1 := (rfl)

/-- Vectorizing `spatialChannelMatrix` yields `spatialChannelVec`. -/
theorem vectorizeMatrix_spatialChannelMatrix (M_v M_h L : ℕ) (g : Fin L → ℂ) (Ωv Ωh : Fin L → ℝ) :
    vectorizeMatrix (spatialChannelMatrix M_v M_h L g Ωv Ωh) =
      spatialChannelVec M_v M_h L g Ωv Ωh := by
  ext ⟨mh, mv⟩
  simp only [vectorizeMatrix_apply, spatialChannelMatrix_apply, spatialChannelVec_apply]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Exact Kronecker vectorization equivalence between `angularChannelVec` and
`angularChannelMatrix`. -/
theorem angularChannelVec_vectorizeMatrix {M_v M_h : ℕ}
    (H_tilde : Matrix (Fin M_v) (Fin M_h) ℂ) (mh : Fin M_h) (mv : Fin M_v) :
    angularChannelVec (vectorizeMatrix H_tilde) (mh, mv) =
      angularChannelMatrix H_tilde mv mh := by
  simp only [angularChannelVec_apply, angularChannelMatrix_def, Matrix.mulVec, dotProduct,
    upaUnitary_def, Matrix.kronecker_apply, Fintype.sum_prod_type, vectorizeMatrix_apply,
    Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, star_mul']
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Kronecker product expansion of `angularChannelVec` on `spatialChannelVec`. -/
theorem angularChannelVec_spatialChannelVec (M_v M_h L : ℕ) (g : Fin L → ℂ)
    (Ωv Ωh : Fin L → ℝ) :
    angularChannelVec (spatialChannelVec M_v M_h L g Ωv Ωh) =
      ∑ l : Fin L,
        g l • vecKron ((dftMatrix M_h)ᴴ *ᵥ steeringVec M_h (Ωh l))
          ((dftMatrix M_v)ᴴ *ᵥ steeringVec M_v (Ωv l)) := by
  ext ⟨mh, mv⟩
  rw [← vectorizeMatrix_spatialChannelMatrix, angularChannelVec_vectorizeMatrix,
    angularChannelMatrix_spatialChannelMatrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_apply,
    Pi.smul_apply, vecKron_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Entrywise equivalence between `angularChannelVec` and `angularChannelMatrix` on the path
channel. -/
theorem angularChannelVec_spatialChannelVec_apply (M_v M_h L : ℕ) (g : Fin L → ℂ)
    (Ωv Ωh : Fin L → ℝ) (mh : Fin M_h) (mv : Fin M_v) :
    angularChannelVec (spatialChannelVec M_v M_h L g Ωv Ωh) (mh, mv) =
      angularChannelMatrix (spatialChannelMatrix M_v M_h L g Ωv Ωh) mv mh := by
  rw [← vectorizeMatrix_spatialChannelMatrix, angularChannelVec_vectorizeMatrix]

/-! ### 3. Signal Model, Unitary Noise Invariance, Row Sparsity, and Realification -/

/-- A codeword selection matrix `Ξ ∈ {0, 1}^{C × K_tot}` has binary entries, a unique `1` in
each active column `k ∈ active`, and all zeros in inactive columns. -/
def IsCodewordSelection {C K_tot : ℕ} (active : Finset (Fin K_tot))
    (Xi : Matrix (Fin C) (Fin K_tot) ℝ) : Prop :=
  (∀ i k, Xi i k = 0 ∨ Xi i k = 1) ∧
  (∀ k ∈ active, ∃! i : Fin C, Xi i k = 1) ∧
  (∀ k ∉ active, ∀ i : Fin C, Xi i k = 0)

theorem isCodewordSelection_def {C K_tot : ℕ} (active : Finset (Fin K_tot))
    (Xi : Matrix (Fin C) (Fin K_tot) ℝ) :
    IsCodewordSelection active Xi ↔
      (∀ i k, Xi i k = 0 ∨ Xi i k = 1) ∧
      (∀ k ∈ active, ∃! i : Fin C, Xi i k = 1) ∧
      (∀ k ∉ active, ∀ i : Fin C, Xi i k = 0) :=
  Iff.rfl

/-- Canonical codeword selection matrix induced by active users and codeword choices. -/
def codewordSelectionMatrix {C K_tot : ℕ} (active : Finset (Fin K_tot))
    (choice : Fin K_tot → Fin C) : Matrix (Fin C) (Fin K_tot) ℝ :=
  Matrix.of fun i k => if k ∈ active ∧ i = choice k then 1 else 0

theorem codewordSelectionMatrix_def {C K_tot : ℕ} (active : Finset (Fin K_tot))
    (choice : Fin K_tot → Fin C) :
    codewordSelectionMatrix active choice =
      Matrix.of fun i k => if k ∈ active ∧ i = choice k then 1 else 0 := (rfl)

@[simp, grind =]
theorem codewordSelectionMatrix_apply {C K_tot : ℕ} (active : Finset (Fin K_tot))
    (choice : Fin K_tot → Fin C) (i : Fin C) (k : Fin K_tot) :
    codewordSelectionMatrix active choice i k = if k ∈ active ∧ i = choice k then 1 else 0 := (rfl)

/-- `codewordSelectionMatrix` satisfies `IsCodewordSelection`. -/
theorem isCodewordSelection_codewordSelectionMatrix {C K_tot : ℕ}
    (active : Finset (Fin K_tot)) (choice : Fin K_tot → Fin C) :
    IsCodewordSelection active (codewordSelectionMatrix active choice) := by
  refine ⟨fun i k => ?_, fun k hk => ?_, fun k hk i => by simp [hk]⟩
  · by_cases h : k ∈ active ∧ i = choice k <;> simp [h]
  · refine ⟨choice k, by simp [hk], fun i hi => ?_⟩
    by_cases heq : i = choice k <;> simp_all

/-- Spatial-domain received signal `Ȳ = Ã * Ξ * H̃ + W̄`. -/
def spatialReceivedSignal {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    Matrix (Fin N) (Fin M_h × Fin M_v) ℂ :=
  A_tilde * (Xi.map Complex.ofReal) * H_tilde + W_bar

theorem spatialReceivedSignal_def {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    spatialReceivedSignal A_tilde Xi H_tilde W_bar =
      A_tilde * (Xi.map Complex.ofReal) * H_tilde + W_bar := (rfl)

/-- Stacked angular-domain user channel matrix `H = H̃ * U^*`. -/
def angularChannelStack {K_tot M_v M_h : ℕ}
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) :
    Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ :=
  H_tilde * (upaUnitary M_v M_h).map star

theorem angularChannelStack_def {K_tot M_v M_h : ℕ}
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) :
    angularChannelStack H_tilde = H_tilde * (upaUnitary M_v M_h).map star := (rfl)

/-- Each row of `H̃ * U^*` is the vectorized angular channel `Uᴴ *ᵥ h̃_k`. -/
theorem row_angularChannelStack {K_tot M_v M_h : ℕ}
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) (k : Fin K_tot) :
    (angularChannelStack H_tilde).row k = angularChannelVec (H_tilde.row k) := by
  ext p
  simp only [angularChannelStack_def, Matrix.row_apply, Matrix.mul_apply, Matrix.map_apply,
    angularChannelVec_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Angular-domain codeword signal matrix `X̃ = Ξ * H`. -/
def angularCodewordSignal {C K_tot M_v M_h : ℕ}
    (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_ang : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) :
    Matrix (Fin C) (Fin M_h × Fin M_v) ℂ :=
  (Xi.map Complex.ofReal) * H_ang

theorem angularCodewordSignal_def {C K_tot M_v M_h : ℕ}
    (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_ang : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) :
    angularCodewordSignal Xi H_ang = (Xi.map Complex.ofReal) * H_ang := (rfl)

/-- Transformed angular-domain noise matrix `W̃ = W̄ * U^*`. -/
def angularNoise {N M_v M_h : ℕ}
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    Matrix (Fin N) (Fin M_h × Fin M_v) ℂ :=
  W_bar * (upaUnitary M_v M_h).map star

theorem angularNoise_def {N M_v M_h : ℕ}
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    angularNoise W_bar = W_bar * (upaUnitary M_v M_h).map star := (rfl)

/-- Angular-domain received signal `Ỹ = Ȳ * U^*`. -/
def angularReceivedSignal {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    Matrix (Fin N) (Fin M_h × Fin M_v) ℂ :=
  spatialReceivedSignal A_tilde Xi H_tilde W_bar * (upaUnitary M_v M_h).map star

theorem angularReceivedSignal_def {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    angularReceivedSignal A_tilde Xi H_tilde W_bar =
      spatialReceivedSignal A_tilde Xi H_tilde W_bar * (upaUnitary M_v M_h).map star := (rfl)

/-- Active-user sum form of the spatial received signal. -/
theorem spatialReceivedSignal_eq_sum_active {N C K_tot M_v M_h : ℕ}
    {active : Finset (Fin K_tot)} {Xi : Matrix (Fin C) (Fin K_tot) ℝ}
    (hXi : IsCodewordSelection active Xi) (choice : Fin K_tot → Fin C)
    (hchoice : ∀ k ∈ active, Xi (choice k) k = 1)
    (A_tilde : Matrix (Fin N) (Fin C) ℂ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    spatialReceivedSignal A_tilde Xi H_tilde W_bar =
      (∑ k ∈ active, Matrix.vecMulVec (A_tilde.col (choice k)) (H_tilde.row k)) + W_bar := by
  ext n p
  rw [spatialReceivedSignal_def, Matrix.add_apply, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.col_apply, Matrix.row_apply]
  calc
    ∑ k : Fin K_tot, (∑ i : Fin C, A_tilde n i * (Xi i k : ℂ)) * H_tilde k p =
        ∑ k : Fin K_tot, if k ∈ active then A_tilde n (choice k) * H_tilde k p else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · obtain ⟨_, _, huniq⟩ := hXi.2.1 k hk
        have hcol : ∑ i : Fin C, A_tilde n i * (Xi i k : ℂ) = A_tilde n (choice k) := by
          rw [Finset.sum_eq_single (choice k)]
          · simp [hchoice k hk]
          · intro i _ hne
            rcases hXi.1 i k with h0 | h1
            · simp [h0]
            · exact absurd ((huniq i h1).trans (huniq (choice k) (hchoice k hk)).symm) hne
          · intro hmem; exact absurd (Finset.mem_univ (choice k)) hmem
        rw [hcol]
      · simp [hXi.2.2 k hk]
    _ = ∑ k ∈ active, A_tilde n (choice k) * H_tilde k p := by simp [Finset.sum_ite_mem]

/-- Angular-domain signal factorization `Ỹ = Ã * X̃ + W̃`. -/
theorem angularReceivedSignal_eq {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    angularReceivedSignal A_tilde Xi H_tilde W_bar =
      A_tilde * angularCodewordSignal Xi (angularChannelStack H_tilde) + angularNoise W_bar := by
  simp only [angularReceivedSignal_def, spatialReceivedSignal_def, Matrix.add_mul,
    angularCodewordSignal_def, angularChannelStack_def, angularNoise_def, Matrix.mul_assoc]

/-- If no active user selects codeword `i`, then the `i`-th row of `X̃` vanishes identically. -/
theorem row_angularCodewordSignal_eq_zero_of_not_selected {C K_tot M_v M_h : ℕ}
    {active : Finset (Fin K_tot)} (choice : Fin K_tot → Fin C) (i : Fin C)
    (hi : ∀ k ∈ active, choice k ≠ i)
    (H_ang : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ) :
    (angularCodewordSignal (codewordSelectionMatrix active choice) H_ang).row i = 0 := by
  ext p
  simp only [angularCodewordSignal_def, Matrix.row_apply, Matrix.mul_apply, Matrix.map_apply,
    codewordSelectionMatrix_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ active
  · simp [hk, (hi k hk).symm]
  · simp [hk]

private theorem posSemidef_two_mul_sq_smul_one {ι : Type*} [DecidableEq ι] (σ : ℝ) :
    ((2 * σ ^ 2 : ℝ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

/-- Unitary invariance under `Uᴴ *ᵥ w` for centered isotropic proper complex Gaussian noise. -/
theorem unitary_mulVec_noise_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        ((2 * σ ^ 2 : ℝ) • 1)).map (fun w => Uᴴ *ᵥ w) =
      TauCeti.Probability.properComplexGaussianMeasure 0 ((2 * σ ^ 2 : ℝ) • 1) := by
  have hmul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcov :
      Uᴴ * ((2 * σ ^ 2 : ℝ) • (1 : Matrix ι ι ℂ)) * (Uᴴ)ᴴ =
        (2 * σ ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hmul]
  have hmap :=
    TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
      (posSemidef_two_mul_sq_smul_one (ι := ι) σ) Uᴴ 0
  rw [hcov] at hmap
  simpa using hmap

/-- Right multiplication of a centered isotropic proper complex Gaussian row vector `w` by
`U.map star` preserves `properComplexGaussianMeasure 0 ((2 * σ ^ 2) • 1)`. -/
theorem unitary_noise_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        ((2 * σ ^ 2 : ℝ) • 1)).map (fun w => w ᵥ* U.map star) =
      TauCeti.Probability.properComplexGaussianMeasure 0 ((2 * σ ^ 2 : ℝ) • 1) := by
  have hfun : (fun w : ι → ℂ => w ᵥ* U.map star) = fun w => Uᴴ *ᵥ w := by
    funext w; rw [← Matrix.mulVec_transpose]; rfl
  rw [hfun]
  exact unitary_mulVec_noise_invariance σ hU

/-- Each transformed noise row under `U = upaUnitary M_v M_h` remains
`properComplexGaussianMeasure 0 ((2 * σ ^ 2) • 1)`. -/
theorem upa_noise_invariance {M_v M_h : ℕ} (hv : 0 < M_v) (hh : 0 < M_h) (σ : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M_h × Fin M_v → ℂ)
        ((2 * σ ^ 2 : ℝ) • 1)).map (fun w => w ᵥ* (upaUnitary M_v M_h).map star) =
      TauCeti.Probability.properComplexGaussianMeasure 0 ((2 * σ ^ 2 : ℝ) • 1) :=
  unitary_noise_invariance σ (upaUnitary_mem_unitaryGroup hv hh)

/-- Uniform probability measure on the codebook `Fin C`. -/
def uniformCodewordMeasure (C : ℕ) : MeasureTheory.Measure (Fin C) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

theorem uniformCodewordMeasure_def (C : ℕ) :
    uniformCodewordMeasure C = MeasureTheory.Measure.uniformOfFinset Finset.univ := (rfl)

/-- Product probability measure modeling `K_a` active users choosing codewords independently
and uniformly from `Fin C`. -/
def uniformChoiceMeasure (C K_a : ℕ) : MeasureTheory.Measure (Fin K_a → Fin C) :=
  MeasureTheory.Measure.pi fun _ : Fin K_a => uniformCodewordMeasure C

theorem uniformChoiceMeasure_def (C K_a : ℕ) :
    uniformChoiceMeasure C K_a =
      MeasureTheory.Measure.pi fun _ : Fin K_a => uniformCodewordMeasure C := (rfl)

private theorem isProbabilityMeasure_uniformCodewordMeasure {C : ℕ} (hC : 0 < C) :
    MeasureTheory.IsProbabilityMeasure (uniformCodewordMeasure C) := by
  refine ⟨?_⟩
  rw [uniformCodewordMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hC0 : (C : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  simp [Finset.card_univ, Fintype.card_fin, ENNReal.div_self hC0 (ENNReal.natCast_ne_top C)]

/-- The probability that a fixed codeword `i : Fin C` is selected by none of `K_a` active users
choosing independently and uniformly from `Fin C` equals `(1 - C⁻¹) ^ K_a`. -/
theorem inactiveRow_prob {C K_a : ℕ} (hC : 0 < C) (i : Fin C) :
    (uniformChoiceMeasure C K_a {f : Fin K_a → Fin C | ∀ k : Fin K_a, f k ≠ i}).toReal =
      (1 - (C : ℝ)⁻¹) ^ K_a := by
  classical
  have _ : MeasureTheory.IsProbabilityMeasure (uniformCodewordMeasure C) :=
    isProbabilityMeasure_uniformCodewordMeasure hC
  have hset :
      {f : Fin K_a → Fin C | ∀ k : Fin K_a, f k ≠ i} =
        Set.pi Set.univ (fun _ : Fin K_a => ({i}ᶜ : Set (Fin C))) := by ext f; simp
  have hsingle :
      uniformCodewordMeasure C ({i}ᶜ : Set (Fin C)) = ((C - 1 : ℕ) : ENNReal) / (C : ENNReal) := by
    rw [uniformCodewordMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply,
      Finset.card_univ, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun x : Fin C => x ∈ ({i}ᶜ : Set (Fin C))).card = C - 1 := by
      have hfil : Finset.univ.filter (fun x : Fin C => x ∈ ({i}ᶜ : Set (Fin C))) =
          Finset.univ.erase i := by ext x; simp
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    congr 2
    convert hcard
  rw [uniformChoiceMeasure_def, hset, MeasureTheory.Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hsingle, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub (Nat.one_le_of_lt hC),
    Nat.cast_one]
  congr 1; field_simp [Nat.cast_ne_zero.mpr hC.ne']

/-- Specialization of `inactiveRow_prob` to `C = 2 ^ J`. -/
theorem inactiveRow_prob_pow_two (J K_a : ℕ) (i : Fin (2 ^ J)) :
    (uniformChoiceMeasure (2 ^ J) K_a
        {f : Fin K_a → Fin (2 ^ J) | ∀ k : Fin K_a, f k ≠ i}).toReal =
      (1 - ((2 ^ J : ℕ) : ℝ)⁻¹) ^ K_a :=
  inactiveRow_prob (pow_pos (by decide) J) i

/-- Equivalent finite-counting form of the inactive-row probability. -/
theorem inactiveRow_card_ratio {C K_a : ℕ} (hC : 0 < C) (i : Fin C) :
    ((Finset.univ.filter fun f : Fin K_a → Fin C => ∀ k : Fin K_a, f k ≠ i).card : ℝ) /
        (Fintype.card (Fin K_a → Fin C) : ℝ) =
      (1 - (C : ℝ)⁻¹) ^ K_a := by
  let e : {f : Fin K_a → Fin C // ∀ k, f k ≠ i} ≃ (Fin K_a → {x : Fin C // x ≠ i}) :=
    { toFun := fun f k => ⟨f.1 k, f.2 k⟩
      invFun := fun g => ⟨fun k => (g k).1, fun k => (g k).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hnum :
      (Finset.univ.filter fun f : Fin K_a → Fin C => ∀ k : Fin K_a, f k ≠ i).card =
        (C - 1) ^ K_a := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {x : Fin C // x ≠ i} = C - 1 := by
      rw [Fintype.card_subtype]
      have hfil : Finset.univ.filter (fun x : Fin C => x ≠ i) = Finset.univ.erase i := by
        ext x; simp
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hsub]
  have hden : Fintype.card (Fin K_a → Fin C) = C ^ K_a := by simp
  rw [hnum, hden]
  push_cast [Nat.cast_sub (Nat.one_le_of_lt hC)]
  rw [← div_pow]
  congr 1; field_simp [Nat.cast_ne_zero.mpr hC.ne']

/-- Stack the real and imaginary parts of a complex matrix vertically:
`realifyCols Z = [Re Z; Im Z]`. -/
def realifyCols {m n : Type*} (Z : Matrix m n ℂ) : Matrix (m ⊕ m) n ℝ :=
  Matrix.of (Sum.elim (Z.map Complex.re) (Z.map Complex.im))

theorem realifyCols_def {m n : Type*} (Z : Matrix m n ℂ) :
    realifyCols Z = Matrix.of (Sum.elim (Z.map Complex.re) (Z.map Complex.im)) := (rfl)

@[simp, grind =]
theorem realifyCols_inl {m n : Type*} (Z : Matrix m n ℂ) (i : m) (j : n) :
    realifyCols Z (Sum.inl i) j = (Z i j).re := (rfl)

@[simp, grind =]
theorem realifyCols_inr {m n : Type*} (Z : Matrix m n ℂ) (i : m) (j : n) :
    realifyCols Z (Sum.inr i) j = (Z i j).im := (rfl)

@[simp]
theorem realifyCols_add {m n : Type*} (Z W : Matrix m n ℂ) :
    realifyCols (Z + W) = realifyCols Z + realifyCols W := by
  ext p j; rcases p with i | i <;> simp

theorem realifyCols_col_eq_complexToRealPi {m n : Type*} [Fintype m]
    (Z : Matrix m n ℂ) (j : n) :
    (realifyCols Z).col j = TauCeti.complexToRealPi m (Z.col j) := by
  ext p; rcases p with i | i <;> simp [Matrix.col_apply, TauCeti.complexToRealPi_apply]

theorem realifyCols_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℂ) (X : Matrix n p ℂ) :
    realifyCols (A * X) = A.realify * realifyCols X := by
  ext q j
  rcases q with i | i <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] <;> ring

/-- Column-by-column equivalence between `y = A *ᵥ x + w` and its realified representation. -/
theorem realify_signal_col_equiv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) (y w : m → ℂ) :
    y = A *ᵥ x + w ↔
      TauCeti.complexToRealPi m y =
        A.realify *ᵥ TauCeti.complexToRealPi n x + TauCeti.complexToRealPi m w := by
  rw [← TauCeti.complexToRealPi_mulVec, ← map_add]
  exact (TauCeti.complexToRealPi m).injective.eq_iff.symm

/-- Matrix-level equivalence between `Y = A * X + W` and
`realifyCols Y = A.realify * realifyCols X + realifyCols W`. -/
theorem realify_signal_equiv {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (X : Matrix n p ℂ) (Y W : Matrix m p ℂ) :
    Y = A * X + W ↔ realifyCols Y = A.realify * realifyCols X + realifyCols W := by
  rw [← realifyCols_mul, ← realifyCols_add]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  ext i j
  apply Complex.ext
  · simpa using congrFun (congrFun h (Sum.inl i)) j
  · simpa using congrFun (congrFun h (Sum.inr i)) j

/-- Realified angular-domain system model equivalence. -/
theorem realify_angularSignal_eq {N C K_tot M_v M_h : ℕ}
    (A_tilde : Matrix (Fin N) (Fin C) ℂ) (Xi : Matrix (Fin C) (Fin K_tot) ℝ)
    (H_tilde : Matrix (Fin K_tot) (Fin M_h × Fin M_v) ℂ)
    (W_bar : Matrix (Fin N) (Fin M_h × Fin M_v) ℂ) :
    realifyCols (angularReceivedSignal A_tilde Xi H_tilde W_bar) =
      A_tilde.realify * realifyCols (angularCodewordSignal Xi (angularChannelStack H_tilde)) +
        realifyCols (angularNoise W_bar) :=
  (realify_signal_equiv A_tilde _ _ _).mp (angularReceivedSignal_eq A_tilde Xi H_tilde W_bar)

/-! ### 4. Appendix A Dirichlet Kernel and Source Discrepancies -/

private theorem exp_two_mul_I_sub_one (α : ℝ) :
    Complex.exp (Complex.I * (2 * (α : ℂ))) - 1 =
      Complex.exp (Complex.I * α) * (2 * Complex.I * Complex.sin α) := by
  rw [Complex.sin]
  have h1 : Complex.exp (Complex.I * α) * Complex.exp (-(α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp [mul_comm]
  have h2 : Complex.exp (Complex.I * α) * Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (2 * (α : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    Complex.exp (Complex.I * (2 * (α : ℂ))) - 1 =
        Complex.exp (Complex.I * α) * Complex.exp ((α : ℂ) * Complex.I) -
          Complex.exp (Complex.I * α) * Complex.exp (-(α : ℂ) * Complex.I) := by rw [h1, h2]
    _ = Complex.exp (Complex.I * α) *
          (2 * Complex.I * ((Complex.exp (-(α : ℂ) * Complex.I) -
            Complex.exp ((α : ℂ) * Complex.I)) * Complex.I / 2)) := by
      ring_nf; rw [Complex.I_sq]; ring

/-- When `sin ((π / M) * (m - M * ω)) = 0`, the `m`-th inner product has magnitude `1`. -/
theorem dirichletKernel_eq_one_of_sin_eq_zero {M : ℕ} (hM : 0 < M) (ω : ℝ) (m : Fin M)
    (hsin : Real.sin (Real.pi / M * ((m : ℕ) - M * ω)) = 0) :
    ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ = 1 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg : (((m : ℕ) : ℝ) / M - ω) * 2 * Real.pi = k * (2 * Real.pi) := by
    calc
      (((m : ℕ) : ℝ) / M - ω) * 2 * Real.pi = 2 * (Real.pi / M * ((m : ℕ) - M * ω)) := by
        field_simp [hM0]
      _ = 2 * (k * Real.pi) := by rw [hk]
      _ = k * (2 * Real.pi) := by ring
  have hexp1 :
      Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω)) = 1 := by
    have hC :
        Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have := congrArg (Complex.ofReal : ℝ → ℂ) harg
      push_cast at this; linear_combination this * Complex.I
    rw [hC, Complex.exp_int_mul_two_pi_mul_I]
  rw [dft_inner_sum_eq, hexp1]
  simp [Nat.cast_ne_zero.mpr hM.ne']

/-- Exact Dirichlet-kernel magnitude formula for `((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m`
whenever `sin ((π / M) * (m - M * ω)) ≠ 0`. -/
theorem dirichletKernel_norm_eq {M : ℕ} (hM : 0 < M) (ω : ℝ) (m : Fin M)
    (hsin : Real.sin (Real.pi / M * ((m : ℕ) - M * ω)) ≠ 0) :
    ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ =
      (1 / (M : ℝ)) *
        |Real.sin (Real.pi * ((m : ℕ) - M * ω)) /
          Real.sin (Real.pi / M * ((m : ℕ) - M * ω))| := by
  let θ : ℝ := Real.pi / M * ((m : ℕ) - M * ω)
  let z : ℂ := Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω))
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hz_eq : z = Complex.exp (Complex.I * (2 * (θ : ℂ))) := by
    dsimp only [z, θ]; congr 1; push_cast; field_simp [hM0]
  have hzM_eq : z ^ M = Complex.exp (Complex.I * (2 * (((M : ℝ) * θ : ℝ) : ℂ))) := by
    rw [hz_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz1 : z ≠ 1 := by
    intro hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hz_eq.symm.trans hz)
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hθC : (θ : ℂ) = ((k * Real.pi : ℝ) : ℂ) :=
      mul_right_cancel₀ h2I (by push_cast; linear_combination hk)
    exact hsin (Real.sin_eq_zero_iff.mpr ⟨k, (Complex.ofReal_inj.mp hθC).symm⟩)
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hsum :
      (∑ n : Fin M, z ^ (n : ℕ)) =
        Complex.exp (Complex.I * (((M : ℝ) - 1 : ℝ) : ℂ) * θ) *
          ((Real.sin ((M : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n), geom_sum_eq hz1, hzM_eq, hz_eq,
      exp_two_mul_I_sub_one ((M : ℝ) * θ), exp_two_mul_I_sub_one θ]
    have hexp_diff :
        Complex.exp (Complex.I * ((M : ℝ) * θ : ℝ)) / Complex.exp (Complex.I * θ) =
          Complex.exp (Complex.I * (((M : ℝ) - 1 : ℝ) : ℂ) * θ) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    have hsin_mul :
        (2 * Complex.I * Complex.sin (((M : ℝ) * θ : ℝ) : ℂ)) /
            (2 * Complex.I * Complex.sin (θ : ℂ)) =
          ((Real.sin ((M : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) := by
      rw [mul_div_mul_left _ _ h2I]; simp [Complex.ofReal_div, Complex.ofReal_sin]
    rw [← hsin_mul, ← hexp_diff]
    ring
  rw [dft_inner_sum_eq]
  change ‖(M : ℂ)⁻¹ * ∑ n : Fin M, z ^ (n : ℕ)‖ = _
  rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hunit : ‖Complex.exp (Complex.I * (((M : ℝ) - 1 : ℝ) : ℂ) * θ)‖ = 1 := by
    have hre :
        Complex.I * (((M : ℝ) - 1 : ℝ) : ℂ) * θ =
          (((((M : ℝ) - 1) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]
  have hMθ : (M : ℝ) * θ = Real.pi * ((m : ℕ) - M * ω) := by
    dsimp only [θ]; field_simp [hM0]
  rw [hMθ]

/-- Every entry of `(dftMatrix M)ᴴ *ᵥ steeringVec M ω` has norm at most `1`. -/
theorem dirichletKernel_norm_le_one {M : ℕ} (hM : 0 < M) (ω : ℝ) (m : Fin M) :
    ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ ≤ 1 := by
  rw [dft_inner_sum_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ n : Fin M,
          (Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω))) ^ (n : ℕ)‖ ≤
        (M : ℝ) := by
    calc
      ‖∑ n : Fin M, _‖ ≤ ∑ n : Fin M,
          ‖(Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω))) ^ (n : ℕ)‖ :=
        norm_sum_le _ _
      _ = ∑ _n : Fin M, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_pow, show ((((m : ℕ) : ℝ) / M : ℂ) - ω) = (((((m : ℕ) : ℝ) / M - ω) : ℝ) : ℂ)
          by push_cast; rfl, norm_exp_I_two_pi, one_pow]
      _ = M := by simp
  calc
    (M : ℝ)⁻¹ * ‖∑ n : Fin M, _‖ ≤ (M : ℝ)⁻¹ * M := by gcongr
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')

/-- The erroneous Appendix A magnitude expression with `1 / √M` instead of `1 / M`. -/
def paperAppendixAMagnitude (M : ℕ) (ω : ℝ) (m : Fin M) : ℝ :=
  (1 / Real.sqrt M) *
    |Real.sin (Real.pi * ((m : ℕ) - M * ω)) /
      Real.sin (Real.pi / M * ((m : ℕ) - M * ω))|

theorem paperAppendixAMagnitude_def (M : ℕ) (ω : ℝ) (m : Fin M) :
    paperAppendixAMagnitude M ω m =
      (1 / Real.sqrt M) *
        |Real.sin (Real.pi * ((m : ℕ) - M * ω)) /
          Real.sin (Real.pi / M * ((m : ℕ) - M * ω))| := (rfl)

/-- **Erratum #1 counterexample**: at `M = 4, m = 0, ω = 1 / 8`, the paper's `1 / √M` formula
strictly exceeds `1`, whereas the true norm is strictly less than `1`. -/
theorem appendixA_magnitude_formula_false :
    ‖((dftMatrix 4)ᴴ *ᵥ steeringVec 4 (1 / 8)) 0‖ < 1 ∧
      1 < paperAppendixAMagnitude 4 (1 / 8) 0 ∧
      ‖((dftMatrix 4)ᴴ *ᵥ steeringVec 4 (1 / 8)) 0‖ ≠ paperAppendixAMagnitude 4 (1 / 8) 0 := by
  have hpi8_pos : 0 < Real.pi / 8 := div_pos Real.pi_pos (by norm_num)
  have hsin_gt : (1 / 4 : ℝ) < Real.sin (Real.pi / 8) := by
    have h := Real.mul_lt_sin hpi8_pos (by linarith [Real.pi_pos])
    have hmul : 2 / Real.pi * (Real.pi / 8) = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
    linarith
  have hsin_lt : Real.sin (Real.pi / 8) < 1 / 2 :=
    (Real.sin_lt hpi8_pos).trans (by linarith [Real.pi_lt_four])
  have hnum : Real.sin (Real.pi * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ))) = -1 := by
    rw [show Real.pi * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ)) = -(Real.pi / 2) by
      norm_num [Fin.val_zero]; ring, Real.sin_neg, Real.sin_pi_div_two]
  have hden : Real.sin (Real.pi / (4 : ℕ) * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ))) =
      -Real.sin (Real.pi / 8) := by
    rw [show Real.pi / (4 : ℕ) * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ)) = -(Real.pi / 8) by
      norm_num [Fin.val_zero]; ring, Real.sin_neg]
  have hsin_pos : 0 < Real.sin (Real.pi / 8) := by linarith
  have habs :
      |Real.sin (Real.pi * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ))) /
          Real.sin (Real.pi / (4 : ℕ) * (((0 : Fin 4) : ℕ) - (4 : ℕ) * (1 / 8 : ℝ)))| =
        (Real.sin (Real.pi / 8))⁻¹ := by
    rw [hnum, hden, abs_div, abs_neg, abs_one, abs_neg, abs_of_pos hsin_pos, one_div]
  have hlt1 : ‖((dftMatrix 4)ᴴ *ᵥ steeringVec 4 (1 / 8)) 0‖ < 1 := by
    rw [dirichletKernel_norm_eq (by decide) (1 / 8) 0 (by rw [hden]; linarith), habs]
    have h4 :
        (1 / (4 : ℕ) : ℝ) * (Real.sin (Real.pi / 8))⁻¹ = (1 / 4) / Real.sin (Real.pi / 8) := by
      norm_num [div_eq_mul_inv]
    rw [h4, div_lt_one hsin_pos]; exact hsin_gt
  have hgt1 : 1 < paperAppendixAMagnitude 4 (1 / 8) 0 := by
    rw [paperAppendixAMagnitude_def, show Real.sqrt (4 : ℕ) = 2 by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], habs]
    have h2 : (1 / 2 : ℝ) * (Real.sin (Real.pi / 8))⁻¹ = (1 / 2) / Real.sin (Real.pi / 8) := by
      norm_num [div_eq_mul_inv]
    rw [h2, one_lt_div hsin_pos]; exact hsin_lt
  exact ⟨hlt1, hgt1, (hlt1.trans hgt1).ne⟩

/-- **Erratum #2 counterexample**: for `Δ = 1 / 2`, `M_h = 4`, `φ = -π / 2`, `θ = 0`, the
paper's unwrapped inequality fails for all `m_h : Fin 4`, whereas `m_h = 2` attains norm `1`. -/
theorem appendixA_v2_empty_counterexample :
    let Δ : ℝ := 1 / 2
    let φ : ℝ := -(Real.pi / 2)
    let θ : ℝ := 0
    φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      (∀ m_h : Fin 4, ¬ |Real.sin φ * Real.cos θ - (m_h : ℕ) / (Δ * 4)| < 1 / (Δ * 4)) ∧
      ‖((dftMatrix 4)ᴴ *ᵥ steeringVec 4 (horizFreq Δ φ θ)) 2‖ = 1 := by
  refine ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun m_h => ?_, ?_⟩
  · rw [show Real.sin (-(Real.pi / 2)) * Real.cos 0 = -1 by simp]
    fin_cases m_h <;> norm_num
  · rw [show horizFreq (1 / 2) (-(Real.pi / 2)) 0 = -(1 / 2) by simp]
    apply dirichletKernel_eq_one_of_sin_eq_zero (by decide) (-(1 / 2)) 2
    rw [show Real.pi / (4 : ℕ) * (((2 : Fin 4) : ℕ) - (4 : ℕ) * (-(1 / 2 : ℝ))) = Real.pi by
      norm_num, Real.sin_pi]

/-- **Repaired Appendix A grid proximity**: for every `M ≥ 1` and `ω : ℝ`, there exist
`m : Fin M` and `k : ℤ` with `|ω - m / M - k| ≤ 1 / (2 * M)`. -/
theorem exists_wrapped_grid_dist {M : ℕ} (hM : 0 < M) (ω : ℝ) :
    ∃ (m : Fin M) (k : ℤ), |ω - ((m : ℕ) : ℝ) / M - k| ≤ 1 / (2 * (M : ℝ)) := by
  set n : ℤ := ⌊(M : ℝ) * ω + 1 / 2⌋
  have hle : (n : ℝ) ≤ (M : ℝ) * ω + 1 / 2 := Int.floor_le _
  have hlt : (M : ℝ) * ω + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_n : |(M : ℝ) * ω - (n : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hM_posZ : (0 : ℤ) < M := by exact_mod_cast hM
  have hr_nonneg : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n hM_posZ.ne'
  have hr_lt : n % (M : ℤ) < M := Int.emod_lt_of_pos n hM_posZ
  let m : Fin M := ⟨(n % (M : ℤ)).toNat, by omega⟩
  let k : ℤ := n / (M : ℤ)
  have hn_eq : n = k * (M : ℤ) + (m : ℕ) := by
    rw [show ((m : ℕ) : ℤ) = n % (M : ℤ) from Int.toNat_of_nonneg hr_nonneg]
    linarith [Int.mul_ediv_add_emod n M]
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨m, k, ?_⟩
  have hdiff : ω - ((m : ℕ) : ℝ) / M - k = ((M : ℝ) * ω - (n : ℝ)) / M := by
    have hn_real : (n : ℝ) = (k : ℝ) * M + ((m : ℕ) : ℝ) := by exact_mod_cast hn_eq
    rw [hn_real]; field_simp [hM_posR.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hM_posR]
  calc
    |(M : ℝ) * ω - (n : ℝ)| / (M : ℝ) ≤ (1 / 2) / (M : ℝ) := by gcongr
    _ = 1 / (2 * (M : ℝ)) := by ring

/-- Strict `< 1 / M` wrapped grid proximity corollary. -/
theorem exists_wrapped_grid_dist_lt {M : ℕ} (hM : 0 < M) (ω : ℝ) :
    ∃ (m : Fin M) (k : ℤ), |ω - ((m : ℕ) : ℝ) / M - k| < 1 / (M : ℝ) := by
  obtain ⟨m, k, hk⟩ := exists_wrapped_grid_dist hM ω
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨m, k, hk.trans_lt ?_⟩
  rw [one_div_lt_one_div (by positivity) hM_pos]; linarith

/-- **Repaired Appendix A main-lobe lower bound**: any index `m` within wrapped distance
`1 / (2 * M)` of `ω` achieves magnitude at least `2 / π`. -/
theorem mainLobe_lower_bound {M : ℕ} (hM : 0 < M) (ω : ℝ) (m : Fin M) (k : ℤ)
    (h : |ω - ((m : ℕ) : ℝ) / M - k| ≤ 1 / (2 * (M : ℝ))) :
    2 / Real.pi ≤ ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ := by
  let ω' : ℝ := ω - k
  rw [← steeringVec_sub_int M ω k]
  have hdist : |((m : ℕ) : ℝ) / M - ω'| ≤ 1 / (2 * (M : ℝ)) := by
    dsimp only [ω']; rw [← abs_neg]; convert h using 2; ring
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hgrid : ω' = ((m : ℕ) : ℝ) / M
  · have hsin : Real.sin (Real.pi / M * ((m : ℕ) - M * ω')) = 0 := by
      rw [hgrid, show (m : ℕ) - (M : ℝ) * (((m : ℕ) : ℝ) / M) = 0 by field_simp [hM_pos.ne']; ring,
        mul_zero, Real.sin_zero]
    rw [dirichletKernel_eq_one_of_sin_eq_zero hM ω' m hsin]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) Real.pi_pos.le
  · set θ : ℝ := Real.pi / M * ((m : ℕ) - M * ω')
    have hθ_eq : θ = Real.pi * (((m : ℕ) : ℝ) / M - ω') := by
      dsimp only [θ]; field_simp [hM_pos.ne']
    have hθ_ne : θ ≠ 0 := by
      rw [hθ_eq]; exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (Ne.symm hgrid))
    have hMθ_bound : |(M : ℝ) * θ| ≤ Real.pi / 2 := by
      rw [hθ_eq, abs_mul, abs_mul, abs_of_pos hM_pos, abs_of_pos Real.pi_pos]
      calc
        (M : ℝ) * (Real.pi * |((m : ℕ) : ℝ) / M - ω'|) ≤
            (M : ℝ) * (Real.pi * (1 / (2 * (M : ℝ)))) := by gcongr
        _ = Real.pi / 2 := by field_simp [hM_pos.ne']
    have hθ_lt_pi : |θ| < Real.pi := by
      have h1 : (M : ℝ) * |θ| ≤ Real.pi / 2 := by simpa [abs_mul, abs_of_pos hM_pos] using hMθ_bound
      calc
        |θ| ≤ (M : ℝ) * |θ| := le_mul_of_one_le_left (abs_nonneg θ) (by exact_mod_cast hM)
        _ ≤ Real.pi / 2 := h1
        _ < Real.pi := by linarith [Real.pi_pos]
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hs
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hs
      have hj0 : j = 0 := by
        by_contra hne
        have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have habs : |(j : ℝ)| * Real.pi = |θ| := by
          rw [← abs_of_pos Real.pi_pos, ← abs_mul, hj]
        nlinarith [Real.pi_pos]
      rw [hj0, Int.cast_zero, zero_mul] at hj
      exact hθ_ne hj.symm
    rw [dirichletKernel_norm_eq hM ω' m hsin_ne]
    have hnum_arg : Real.pi * ((m : ℕ) - M * ω') = (M : ℝ) * θ := by
      dsimp only [θ]; field_simp [hM_pos.ne']
    change 2 / Real.pi ≤ (1 / (M : ℝ)) * |Real.sin (Real.pi * ((m : ℕ) - M * ω')) / Real.sin θ|
    rw [hnum_arg, abs_div]
    have hnum_lb : 2 / Real.pi * |(M : ℝ) * θ| ≤ |Real.sin ((M : ℝ) * θ)| :=
      Real.mul_abs_le_abs_sin hMθ_bound
    have hden_ub : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin_ne
    have hθ_pos : 0 < |θ| := abs_pos.mpr hθ_ne
    have hMθ_abs : |(M : ℝ) * θ| = (M : ℝ) * |θ| := by rw [abs_mul, abs_of_pos hM_pos]
    calc
      2 / Real.pi = (1 / (M : ℝ)) * ((2 / Real.pi * ((M : ℝ) * |θ|)) / |θ|) := by
        field_simp [hM_pos.ne', hθ_pos.ne', Real.pi_ne_zero]
      _ = (1 / (M : ℝ)) * ((2 / Real.pi * |(M : ℝ) * θ|) / |θ|) := by rw [← hMθ_abs]
      _ ≤ (1 / (M : ℝ)) * (|Real.sin ((M : ℝ) * θ)| / |θ|) := by gcongr
      _ ≤ (1 / (M : ℝ)) * (|Real.sin ((M : ℝ) * θ)| / |Real.sin θ|) := by gcongr

/-- For `M ≥ 2`, `‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ = 1` iff `ω ≡ m / M (mod ℤ)`. -/
theorem dirichletKernel_norm_eq_one_iff {M : ℕ} (hM : 2 ≤ M) (ω : ℝ) (m : Fin M) :
    ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ = 1 ↔ ∃ k : ℤ, ω - ((m : ℕ) : ℝ) / M = k := by
  have hM_pos : 0 < M := by omega
  constructor
  · intro hnorm
    let z : ℂ := Complex.exp (Complex.I * 2 * Real.pi * ((((m : ℕ) : ℝ) / M : ℂ) - ω))
    have hz_norm : ‖z‖ = 1 := by
      have hr : ((((m : ℕ) : ℝ) / M : ℂ) - ω) = (((((m : ℕ) : ℝ) / M - ω) : ℝ) : ℂ) := by
        push_cast; rfl
      dsimp only [z]; rw [hr, norm_exp_I_two_pi]
    have hsum_norm : ‖∑ n : Fin M, z ^ (n : ℕ)‖ = M := by
      have h := hnorm
      rw [dft_inner_sum_eq, norm_mul, norm_inv, Complex.norm_natCast] at h
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      change (M : ℝ)⁻¹ * ‖∑ n : Fin M, z ^ (n : ℕ)‖ = 1 at h
      calc
        ‖∑ n : Fin M, z ^ (n : ℕ)‖ = (M : ℝ) * ((M : ℝ)⁻¹ * ‖∑ n : Fin M, z ^ (n : ℕ)‖) := by
          field_simp [hM0]
        _ = M := by rw [h, mul_one]
    have hsplit : (∑ n : Fin M, z ^ (n : ℕ)) = (1 + z) + ∑ n ∈ Finset.Ico 2 M, z ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n),
        ← Finset.sum_range_add_sum_Ico (fun n => z ^ n) hM, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp
    have htail : ‖∑ n ∈ Finset.Ico 2 M, z ^ n‖ ≤ (M : ℝ) - 2 := by
      calc
        ‖∑ n ∈ Finset.Ico 2 M, z ^ n‖ ≤ ∑ n ∈ Finset.Ico 2 M, ‖z ^ n‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Finset.Ico 2 M, (1 : ℝ) :=
          Finset.sum_congr rfl fun n _ => by rw [norm_pow, hz_norm, one_pow]
        _ = (M : ℝ) - 2 := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hM]
          norm_num
    have h1z : 2 ≤ ‖1 + z‖ := by
      have htri : ‖∑ n : Fin M, z ^ (n : ℕ)‖ ≤ ‖1 + z‖ + ‖∑ n ∈ Finset.Ico 2 M, z ^ n‖ := by
        rw [hsplit]; exact norm_add_le _ _
      linarith
    have hnz : z.re * z.re + z.im * z.im = 1 := by
      have := congrArg (· ^ 2) hz_norm
      rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    have hre1 : z.re = 1 := by
      have hsq : (4 : ℝ) ≤ ‖1 + z‖ ^ 2 := by nlinarith
      have hnormSq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
        linarith
      linarith [(Complex.re_le_norm z).trans_eq hz_norm]
    have him0 : z.im = 0 := by rw [hre1] at hnz; nlinarith
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (Complex.ext hre1 him0 : z = 1)
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : ((((m : ℕ) : ℝ) / M : ℂ) - ω) = (k : ℂ) :=
      mul_right_cancel₀ h2piI (by linear_combination hk)
    have hR : ((m : ℕ) : ℝ) / M - ω = k := by exact_mod_cast hC
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    apply dirichletKernel_eq_one_of_sin_eq_zero hM_pos ω m
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have harg : Real.pi / M * ((m : ℕ) - M * ω) = (-k : ℤ) * Real.pi := by
      have hω : ω = ((m : ℕ) : ℝ) / M + k := by linarith
      rw [hω]; push_cast; field_simp [hM0]; ring
    rw [harg]
    exact Real.sin_eq_zero_iff.mpr ⟨-k, rfl⟩

/-- At an exact grid point `ω = m₀ / M + k`, every other index `m ≠ m₀` vanishes. -/
theorem dirichletKernel_norm_lt_one_of_ne_grid {M : ℕ} (hM : 2 ≤ M) (ω : ℝ) (m₀ m : Fin M)
    (k : ℤ) (hω : ω = ((m₀ : ℕ) : ℝ) / M + k) (hm : m ≠ m₀) :
    ((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m = 0 ∧
      ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ < 1 := by
  have hvec := dftMatrix_conjTranspose_mulVec_steeringVec_grid (by omega : 0 < M) m₀ k
  rw [← hω] at hvec
  have h0 : ((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m = 0 := by rw [hvec, Pi.single_eq_of_ne hm]
  exact ⟨h0, by simp [h0]⟩

/-- For `M ≥ 2`, if `ω` is off the DFT frequency grid, every entry has norm `< 1`. -/
theorem dirichletKernel_norm_lt_one_of_off_grid {M : ℕ} (hM : 2 ≤ M) (ω : ℝ)
    (hω : ∀ (m : Fin M) (k : ℤ), ω ≠ ((m : ℕ) : ℝ) / M + k) (m : Fin M) :
    ‖((dftMatrix M)ᴴ *ᵥ steeringVec M ω) m‖ < 1 := by
  refine lt_of_le_of_ne (dirichletKernel_norm_le_one (by omega) ω m) ?_
  intro heq
  obtain ⟨k, hk⟩ := (dirichletKernel_norm_eq_one_iff hM ω m).mp heq
  exact hω m k (by linarith)

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

/-- Elevation AoA profile (`L = 2` paths) for `K_tot = 3` users in `[-π / 2, π / 2]`. -/
def witnessPhi : Fin 3 → Fin 2 → ℝ
  | 0 => ![0, Real.pi / 6]
  | 1 => ![Real.pi / 3, -(Real.pi / 4)]
  | 2 => ![Real.pi / 4, 0]

/-- Horizontal AoA profile (`L = 2` paths) for `K_tot = 3` users in `[-π / 2, π / 2]`. -/
def witnessTheta : Fin 3 → Fin 2 → ℝ
  | 0 => ![0, Real.pi / 4]
  | 1 => ![Real.pi / 6, -(Real.pi / 3)]
  | 2 => ![0, Real.pi / 6]

/-- Nonzero complex path gains (`L = 2`) for `K_tot = 3` users. -/
def witnessG : Fin 3 → Fin 2 → ℂ
  | 0 => ![1, Complex.I / 2]
  | 1 => ![1 / 2, 1 + Complex.I]
  | 2 => ![1, 1]

/-- Active user set (`K_a = 2` among `K_tot = 3` users). -/
def witnessActive : Finset (Fin 3) := {0, 1}

/-- Codeword choices for `K_tot = 3` users in codebook `Fin 4` (`C = 4`). -/
def witnessChoice : Fin 3 → Fin 4 := ![0, 2, 0]

/-- Codebook matrix `Ã ∈ ℂ^{2 × 4}` with nonzero columns. -/
def witnessA : Matrix (Fin 2) (Fin 4) ℂ :=
  ![![1, 0, 1, Complex.I], ![0, 1, Complex.I, 1]]

/-- Stacked spatial channels `H̃ ∈ ℂ^{3 × (4 × 4)}` for the witness. -/
def witnessHtilde : Matrix (Fin 3) (Fin 4 × Fin 4) ℂ :=
  Matrix.of fun k p =>
    spatialChannelVec 4 4 2 (witnessG k)
      (fun l => elevFreq halfWavelengthSpacing (witnessPhi k l))
      (fun l => horizFreq halfWavelengthSpacing (witnessPhi k l) (witnessTheta k l)) p

/-- Joint non-degeneracy certificate on the `M_v = 4, M_h = 4, L = 2, C = 4, K_a = 2`
intended-domain witness. -/
theorem intended_domain_witness_valid :
    let M_v : ℕ := 4
    let M_h : ℕ := 4
    let L : ℕ := 2
    let C : ℕ := 4
    let K_a : ℕ := witnessActive.card
    let σ : ℝ := 1 / 2
    let Xi := codewordSelectionMatrix witnessActive witnessChoice
    let W_bar : Matrix (Fin 2) (Fin M_h × Fin M_v) ℂ := 0
    K_a = 2 ∧
      (∀ k l, witnessPhi k l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ k l, witnessTheta k l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      upaUnitary M_v M_h ∈ Matrix.unitaryGroup (Fin M_h × Fin M_v) ℂ ∧
      IsCodewordSelection witnessActive Xi ∧
      spatialChannelMatrix M_v M_h L (witnessG 0)
        (fun l => elevFreq halfWavelengthSpacing (witnessPhi 0 l))
        (fun l => horizFreq halfWavelengthSpacing (witnessPhi 0 l) (witnessTheta 0 l)) ≠ 0 ∧
      angularChannelVec (witnessHtilde.row 0) ≠ 0 ∧
      angularCodewordSignal Xi (angularChannelStack witnessHtilde) ≠ 0 ∧
      ((2 * σ ^ 2 : ℝ) • (1 : Matrix (Fin M_h × Fin M_v) (Fin M_h × Fin M_v) ℂ)).PosSemidef ∧
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M_h × Fin M_v → ℂ)
          ((2 * σ ^ 2 : ℝ) • 1)).map (fun w => w ᵥ* (upaUnitary M_v M_h).map star) =
        TauCeti.Probability.properComplexGaussianMeasure 0 ((2 * σ ^ 2 : ℝ) • 1) ∧
      (uniformChoiceMeasure C K_a
          {f : Fin K_a → Fin C | ∀ k : Fin K_a, f k ≠ (1 : Fin C)}).toReal =
        (1 - (C : ℝ)⁻¹) ^ K_a ∧
      realifyCols (angularReceivedSignal witnessA Xi witnessHtilde W_bar) =
        witnessA.realify *
            realifyCols (angularCodewordSignal Xi (angularChannelStack witnessHtilde)) +
          realifyCols (angularNoise W_bar) := by
  have hKa : witnessActive.card = 2 := by decide
  have hPhi : ∀ k l, witnessPhi k l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      exact ⟨by simp [witnessPhi]; linarith [Real.pi_pos],
        by simp [witnessPhi]; linarith [Real.pi_pos]⟩
  have hTheta : ∀ k l, witnessTheta k l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      exact ⟨by simp [witnessTheta]; linarith [Real.pi_pos],
        by simp [witnessTheta]; linarith [Real.pi_pos]⟩
  have h00_ne :
      spatialChannelMatrix 4 4 2 (witnessG 0)
        (fun l => elevFreq halfWavelengthSpacing (witnessPhi 0 l))
        (fun l => horizFreq halfWavelengthSpacing (witnessPhi 0 l) (witnessTheta 0 l)) 0 0 ≠ 0 := by
    intro h0
    simp only [spatialChannelMatrix_apply, Fin.sum_univ_two, steeringVec_apply, Fin.val_zero] at h0
    have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [witnessG, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, hsqrt4] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  have hspatial0 :
      spatialChannelMatrix 4 4 2 (witnessG 0)
        (fun l => elevFreq halfWavelengthSpacing (witnessPhi 0 l))
        (fun l => horizFreq halfWavelengthSpacing (witnessPhi 0 l) (witnessTheta 0 l)) ≠ 0 :=
    fun h0 => h00_ne (congrFun (congrFun h0 0) 0)
  have hang0 : angularChannelVec (witnessHtilde.row 0) ≠ 0 := by
    intro h0
    have hrow :
        witnessHtilde.row 0 =
          vectorizeMatrix
            (spatialChannelMatrix 4 4 2 (witnessG 0)
              (fun l => elevFreq halfWavelengthSpacing (witnessPhi 0 l))
              (fun l => horizFreq halfWavelengthSpacing (witnessPhi 0 l) (witnessTheta 0 l))) := by
      rw [vectorizeMatrix_spatialChannelMatrix]; rfl
    rw [angularChannelVec_def] at h0
    have hleft := congrArg (fun v => upaUnitary 4 4 *ᵥ v) h0
    rw [Matrix.mulVec_mulVec, upaUnitary_mul_conjTranspose (by decide) (by decide),
      Matrix.one_mulVec, Matrix.mulVec_zero, hrow] at hleft
    exact h00_ne (congrFun hleft (0, 0))
  have hX :
      angularCodewordSignal (codewordSelectionMatrix witnessActive witnessChoice)
        (angularChannelStack witnessHtilde) ≠ 0 := by
    intro h0
    have hrow0 :
        (angularCodewordSignal (codewordSelectionMatrix witnessActive witnessChoice)
          (angularChannelStack witnessHtilde)).row 0 = 0 := by rw [h0]; rfl
    have hrow_eq :
        (angularCodewordSignal (codewordSelectionMatrix witnessActive witnessChoice)
          (angularChannelStack witnessHtilde)).row 0 =
          angularChannelVec (witnessHtilde.row 0) := by
      ext p
      simp only [angularCodewordSignal_def, Matrix.row_apply, Matrix.mul_apply, Matrix.map_apply,
        Fin.sum_univ_three, codewordSelectionMatrix_apply, witnessActive, witnessChoice]
      simp [← Matrix.row_apply, row_angularChannelStack]
    exact hang0 (hrow_eq.symm.trans hrow0)
  refine ⟨hKa, hPhi, hTheta, upaUnitary_mem_unitaryGroup (by decide) (by decide),
    isCodewordSelection_codewordSelectionMatrix witnessActive witnessChoice, hspatial0, hang0, hX,
    posSemidef_two_mul_sq_smul_one _, upa_noise_invariance (by decide) (by decide) _,
    inactiveRow_prob (by decide) _, realify_angularSignal_eq _ _ _ _⟩

end Papers.arxiv_2202_08096

end
