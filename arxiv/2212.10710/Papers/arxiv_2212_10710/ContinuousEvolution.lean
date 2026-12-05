module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2212_10710.ContinuousProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Spectral Evolution, Chapman–Kolmogorov Equations, and Ergodicity of Birth and Death Processes

Formalization of the continuous-time probability evolution, spectral expansion formulas,
transition probability kernels, Chapman–Kolmogorov semigroup equations, probability conservation,
and ergodic convergence to the stationary distribution `π(x)` on both finite state spaces
`Fin (N + 1)` and the semi-infinite lattice `ℕ` for `arXiv:2212.10710` (`arXiv:2212.10710v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.finClassicalEvolution`,
  `Papers.arxiv_2212_10710.finClassicalCoeff`,
  `Papers.arxiv_2212_10710.finClassicalTransition`: finite matrix-exponential probability
  evolution `𝒫(x; t)`, expansion coefficients `c_n`, and transition probabilities `𝒫(x, y; t)`,
  together with `finClassicalEvolution_hasDerivAt`, `finClassicalEvolution_sum`,
  `finClassicalEvolution_eq_spectral`, `finClassicalTransition_eq_spectral`,
  `finClassicalTransition_chapman_kolmogorov`, `finClassicalEvolution_tendsto`, and
  `finClassicalTransition_tendsto`.
* `Papers.arxiv_2212_10710.natClassicalCoeff`,
  `Papers.arxiv_2212_10710.natClassicalEvolution`,
  `Papers.arxiv_2212_10710.natClassicalTransition`: semi-infinite spectral expansion
  coefficients, probability evolution, and transition kernel on `ℓ²(ℕ, ℝ)`, together with
  `natHilbertBasis_complete`, `natClassicalEvolution_zero`, `natClassicalTransition_zero`,
  `natClassicalTransition_chapman_kolmogorov`, `natClassicalEvolution_eq_tsum_transition`,
  `natClassicalTransition_hasSum`, `natClassicalEvolution_hasSum`,
  `natClassicalEvolution_tendsto`, and `natClassicalTransition_tendsto`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 2:
  - `\eqref{BDeq}`–`\eqref{bdproconv}`: `finClassicalEvolution_hasDerivAt`,
    `finClassicalEvolution_zero`, `finClassicalEvolution_sum`, `natClassicalEvolution_hasSum`,
    `natClassicalTransition_hasSum`.
  - `\eqref{pidef}`: `natNormConst0_pos`, `natStationaryDist_pos`, `natStationaryDist_hasSum`.
  - Theorem 2.1 (`\label{theo1}`, `\eqref{ctbdsol1}`–`\eqref{piapp}`):
    `finClassicalEvolution_eq_spectral`, `finClassicalCoeff_zero`,
    `finClassicalTransition_eq_spectral`, `finClassicalTransition_chapman_kolmogorov`,
    `finClassicalEvolution_tendsto`, `finClassicalTransition_tendsto`,
    `natHilbertBasis_complete`, `natClassicalCoeff_summable`, `natClassicalCoeff_memℓp`,
    `natClassicalEvolution_summable`, `natClassicalTransition_summable`,
    `natClassicalCoeff_zero`, `natClassicalEvolution_zero`, `natClassicalTransition_zero`,
    `natClassicalEvolution_eq_tsum_transition`, `natClassicalTransition_chapman_kolmogorov`,
    `natClassicalEvolution_tendsto`, `natClassicalTransition_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter
open scoped ENNReal BigOperators Matrix Topology RealInnerProductSpace

/-! ### Section 1: Continuous-Time Evolution on `Fin (N + 1)` -/

/-- Continuous-time probability distribution `𝒫(x; t) = (e^{t L} P₀)(x)` on `Fin (N + 1)`. -/
def finClassicalEvolution {N : ℕ} (B D : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) (t : ℝ) :
    Fin (N + 1) → ℝ :=
  NormedSpace.exp (t • finBDGenerator B D) *ᵥ P0

theorem finClassicalEvolution_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) :
    finClassicalEvolution B D P0 = fun t ↦ NormedSpace.exp (t • finBDGenerator B D) *ᵥ P0 := by
  rfl

@[simp]
theorem finClassicalEvolution_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ)
    (t : ℝ) (x : Fin (N + 1)) :
    finClassicalEvolution B D P0 t x =
      (NormedSpace.exp (t • finBDGenerator B D) *ᵥ P0) x := by
  rfl

/-- Spectral expansion coefficients `c_n = ∑_x φ̂_n(x) φ̂₀(x)⁻¹ P₀(x)` on `Fin (N + 1)`. -/
def finClassicalCoeff {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (P0 : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  ∑ x : Fin (N + 1), finPhiHat B D hBD n x * (finPhiHat B D hBD 0 x)⁻¹ * P0 x

theorem finClassicalCoeff_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (P0 : Fin (N + 1) → ℝ) :
    finClassicalCoeff B D hBD P0 = fun n ↦
      ∑ x : Fin (N + 1), finPhiHat B D hBD n x * (finPhiHat B D hBD 0 x)⁻¹ * P0 x := by
  rfl

@[simp]
theorem finClassicalCoeff_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (P0 : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    finClassicalCoeff B D hBD P0 n =
      ∑ x : Fin (N + 1), finPhiHat B D hBD n x * (finPhiHat B D hBD 0 x)⁻¹ * P0 x := by
  rfl

/-- Continuous-time transition probability matrix entry `𝒫(x, y; t) = (e^{t L})_{x, y}`
on `Fin (N + 1)`. -/
def finClassicalTransition {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ) (x y : Fin (N + 1)) : ℝ :=
  NormedSpace.exp (t • finBDGenerator B D) x y

theorem finClassicalTransition_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finClassicalTransition B D = fun t x y ↦
      NormedSpace.exp (t • finBDGenerator B D) x y := by
  rfl

@[simp]
theorem finClassicalTransition_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (t : ℝ)
    (x y : Fin (N + 1)) :
    finClassicalTransition B D t x y = NormedSpace.exp (t • finBDGenerator B D) x y := by
  rfl

/-- Initial value `𝒫(·; 0) = P₀` of the finite classical evolution. -/
@[simp]
theorem finClassicalEvolution_zero {N : ℕ} (B D : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) :
    finClassicalEvolution B D P0 0 = P0 := by
  simp [finClassicalEvolution_def, NormedSpace.exp_zero]

/-- Initial value `𝒫(x, y; 0) = δ_{x,y}` of the finite classical transition matrix. -/
theorem finClassicalTransition_zero {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition B D 0 x y = if x = y then 1 else 0 := by
  simp [NormedSpace.exp_zero, Matrix.one_apply]

/-- Chapman–Kolmogorov equation `𝒫(x, y; t + s) = ∑_z 𝒫(x, z; t) 𝒫(z, y; s)` on `Fin (N + 1)`. -/
theorem finClassicalTransition_chapman_kolmogorov {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (t s : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition B D (t + s) x y =
      ∑ z : Fin (N + 1), finClassicalTransition B D t x z * finClassicalTransition B D s z y := by
  have hcomm : Commute (t • finBDGenerator B D) (s • finBDGenerator B D) :=
    (Commute.refl (finBDGenerator B D)).smul_left t |>.smul_right s
  simp only [finClassicalTransition_apply, add_smul,
    Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_apply]

/-- Spectral decomposition of the finite transition matrix
`𝒫(x, y; t) = φ̂₀(x) φ̂₀(y)⁻¹ ∑_n e^{-ℰ(n) t} φ̂_n(x) φ̂_n(y)`. -/
theorem finClassicalTransition_eq_spectral {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition B D t x y =
      finPhiHat B D hBD 0 x * (finPhiHat B D hBD 0 y)⁻¹ *
        ∑ n : Fin (N + 1),
          Real.exp (-finEigenvalue B D hBD n * t) * finPhiHat B D hBD n x *
            finPhiHat B D hBD n y := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun z n ↦ finPhiHat B D hBD n z
  have hUtU : Uᵀ * U = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [U] using finPhiHat_orthonormal hBD n m
  have hUUt : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUtU
  have hPhi_ne : ∀ z : Fin (N + 1), finPhi0 B D z ≠ 0 := fun z ↦ (finPhi0_pos hBD z).ne'
  let invPhi : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal fun z ↦ (finPhi0 B D z)⁻¹
  have hPhi_mul : finPhiDiag B D * invPhi = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [finPhiDiag_def, invPhi, hPhi_ne a]
    · simp [finPhiDiag_def, invPhi, hab]
  have hinv_mul : invPhi * finPhiDiag B D = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hPhi_mul
  let uW : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ˣ :=
    ⟨finPhiDiag B D * U, Uᵀ * invPhi,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUUt, Matrix.one_mul, hPhi_mul],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc invPhi, hinv_mul, Matrix.one_mul, hUtU]⟩
  have hHU : finQuantumHamiltonian B D * U = U * Matrix.diagonal (finEigenvalue B D hBD) := by
    ext z n; rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, mul_comm] using
      congr_fun (finQuantumHamiltonian_mulVec_finPhiHat hBD n) z
  have hLW : finBDGenerator B D * (finPhiDiag B D * U) =
      (finPhiDiag B D * U) * Matrix.diagonal (fun n ↦ -finEigenvalue B D hBD n) := by
    have hneg : finBDGenerator B D * finPhiDiag B D =
        -(finPhiDiag B D * finQuantumHamiltonian B D) := by
      rw [finPhiDiag_mul_quantumHamiltonian hBD, Matrix.neg_mul, neg_neg]
    calc finBDGenerator B D * (finPhiDiag B D * U)
        = (finBDGenerator B D * finPhiDiag B D) * U := (Matrix.mul_assoc _ _ _).symm
      _ = -(finPhiDiag B D * (finQuantumHamiltonian B D * U)) := by
          rw [hneg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (finPhiDiag B D * U) * Matrix.diagonal (fun n ↦ -finEigenvalue B D hBD n) := by
          rw [hHU, ← Matrix.mul_assoc]; ext a b; simp [Matrix.mul_diagonal]
  have hL_conj : t • finBDGenerator B D =
      uW.val * Matrix.diagonal (fun n ↦ -finEigenvalue B D hBD n * t) * uW⁻¹.val := by
    have hsmul : (t • finBDGenerator B D) * uW.val =
        uW.val * Matrix.diagonal (fun n ↦ -finEigenvalue B D hBD n * t) := by
      change (t • finBDGenerator B D) * (finPhiDiag B D * U) =
        (finPhiDiag B D * U) * Matrix.diagonal (fun n ↦ -finEigenvalue B D hBD n * t)
      rw [Matrix.smul_mul, hLW]; ext a b
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]; ring
    have hmul := congr_arg (· * uW⁻¹.val) hsmul
    rwa [Matrix.mul_assoc (t • finBDGenerator B D), Units.mul_inv, Matrix.mul_one] at hmul
  have hexp : NormedSpace.exp (t • finBDGenerator B D) =
      (finPhiDiag B D * (U * Matrix.diagonal
        (NormedSpace.exp fun n ↦ -finEigenvalue B D hBD n * t))) * (Uᵀ * invPhi) := by
    rw [hL_conj, Matrix.exp_units_conj, Matrix.exp_diagonal]
    dsimp only [uW]
    rw [Matrix.mul_assoc (finPhiDiag B D) U]; rfl
  rw [finClassicalTransition_apply, hexp, Matrix.mul_apply, finPhiHat_zero_apply hBD x,
    finPhiHat_zero_apply hBD y, Finset.mul_sum]
  have hd0_ne : finNormConst0 B D ≠ 0 := (finNormConst0_pos B D).ne'
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [invPhi]
  rw [finPhiDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp only [U, Matrix.of_apply, Matrix.transpose_apply, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  rw [mul_inv_rev]; field_simp [hd0_ne, hPhi_ne y]

/-- Spectral formula `𝒫(x; t) = φ̂₀(x) ∑_n c_n e^{-ℰ(n) t} φ̂_n(x)` for the finite classical
evolution. -/
theorem finClassicalEvolution_eq_spectral {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (P0 : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) :
    finClassicalEvolution B D P0 t x =
      finPhiHat B D hBD 0 x *
        ∑ n : Fin (N + 1),
          finClassicalCoeff B D hBD P0 n * Real.exp (-finEigenvalue B D hBD n * t) *
            finPhiHat B D hBD n x := by
  rw [finClassicalEvolution_apply, Matrix.mulVec, dotProduct]
  simp_rw [← finClassicalTransition_apply, finClassicalTransition_eq_spectral hBD t x,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [finClassicalCoeff_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma finPhiHat_zero_ne_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    finPhiHat B D hBD 0 x ≠ 0 := by
  rw [finPhiHat_zero_apply hBD x]
  exact mul_ne_zero (finNormConst0_pos B D).ne' (finPhi0_pos hBD x).ne'

/-- Ground expansion coefficient `c₀ = 1` for any normalized initial distribution on
`Fin (N + 1)`. -/
theorem finClassicalCoeff_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {P0 : Fin (N + 1) → ℝ}
    (hP0 : ∑ x : Fin (N + 1), P0 x = 1) :
    finClassicalCoeff B D hBD P0 0 = 1 := by
  rw [finClassicalCoeff_apply, ← hP0]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_inv_cancel₀ (finPhiHat_zero_ne_zero hBD x), one_mul]

/-- Differential equation `∂_t 𝒫(x; t) = (L 𝒫(·; t))(x)` on `Fin (N + 1)`. -/
theorem finClassicalEvolution_hasDerivAt {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (P0 : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) :
    HasDerivAt (fun s ↦ finClassicalEvolution B D P0 s x)
      ((finBDGenerator B D *ᵥ finClassicalEvolution B D P0 t) x) t := by
  have heq : (fun s ↦ finClassicalEvolution B D P0 s x) = fun s ↦
      finPhiHat B D hBD 0 x *
        ∑ n : Fin (N + 1),
          finClassicalCoeff B D hBD P0 n * Real.exp (-finEigenvalue B D hBD n * s) *
            finPhiHat B D hBD n x :=
    funext fun s ↦ finClassicalEvolution_eq_spectral hBD P0 s x
  rw [heq]
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ n : Fin (N + 1),
        finClassicalCoeff B D hBD P0 n * Real.exp (-finEigenvalue B D hBD n * s) *
          finPhiHat B D hBD n x)
      (∑ n : Fin (N + 1),
        finClassicalCoeff B D hBD P0 n *
          (Real.exp (-finEigenvalue B D hBD n * t) * -finEigenvalue B D hBD n) *
          finPhiHat B D hBD n x) t := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ -finEigenvalue B D hBD n * s)
        (-finEigenvalue B D hBD n) t := by
      simpa using (hasDerivAt_id t).const_mul (-finEigenvalue B D hBD n)
    have hexp := (Real.hasDerivAt_exp (-finEigenvalue B D hBD n * t)).comp t hlin
    exact (hexp.const_mul (finClassicalCoeff B D hBD P0 n)).mul_const (finPhiHat B D hBD n x)
  refine (hsum_deriv.const_mul (finPhiHat B D hBD 0 x)).congr_deriv ?_
  have hvec : finClassicalEvolution B D P0 t = ∑ n : Fin (N + 1),
      (finNormConst0 B D * finClassicalCoeff B D hBD P0 n *
        Real.exp (-finEigenvalue B D hBD n * t)) •
        fun y ↦ finPhi0 B D y * finPhiHat B D hBD n y := by
    ext y
    rw [finClassicalEvolution_eq_spectral hBD P0 t y, finPhiHat_zero_apply hBD y,
      Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec, Matrix.mulVec_sum, Finset.sum_apply, finPhiHat_zero_apply hBD x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mulVec_smul, finBDGenerator_mulVec_finPhi0_mul_finPhiHat hBD n]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Conservation of total probability `∑_x 𝒫(x; t) = ∑_x P₀(x)` on `Fin (N + 1)`. -/
theorem finClassicalEvolution_sum {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (P0 : Fin (N + 1) → ℝ) (t : ℝ) :
    (∑ x : Fin (N + 1), finClassicalEvolution B D P0 t x) = ∑ x : Fin (N + 1), P0 x := by
  let f : ℝ → ℝ := fun s ↦ ∑ x : Fin (N + 1), finClassicalEvolution B D P0 s x
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hsum :
        (∑ x : Fin (N + 1), (finBDGenerator B D *ᵥ finClassicalEvolution B D P0 s) x) = 0 := by
      simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, finBDGenerator_col_sum hBD, zero_mul, Finset.sum_const_zero]
    rw [← hsum]
    exact HasDerivAt.fun_sum fun x _ ↦ finClassicalEvolution_hasDerivAt hBD P0 s x
  simpa [f] using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Ergodic convergence `lim_{t → ∞} 𝒫(x, y; t) = π(x)` of the finite transition matrix. -/
theorem finClassicalTransition_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    Tendsto (fun t ↦ finClassicalTransition B D t x y) atTop (𝓝 (finStationaryDist B D x)) := by
  have heq : (fun t ↦ finClassicalTransition B D t x y) = fun t ↦
      finPhiHat B D hBD 0 x * (finPhiHat B D hBD 0 y)⁻¹ *
        ∑ n : Fin (N + 1),
          Real.exp (-finEigenvalue B D hBD n * t) * finPhiHat B D hBD n x *
            finPhiHat B D hBD n y :=
    funext fun t ↦ finClassicalTransition_eq_spectral hBD t x y
  rw [heq]
  have hlim_sum : Tendsto (fun t : ℝ ↦ ∑ n : Fin (N + 1),
      Real.exp (-finEigenvalue B D hBD n * t) * finPhiHat B D hBD n x * finPhiHat B D hBD n y)
      atTop (𝓝 (∑ n : Fin (N + 1),
        if n = 0 then finPhiHat B D hBD 0 x * finPhiHat B D hBD 0 y else 0)) := by
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [finEigenvalue_zero hBD]
    · simp only [hn, ↓reduceIte]
      have hatBot : Tendsto (fun t : ℝ ↦ -finEigenvalue B D hBD n * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (finEigenvalue_pos hBD hn)) tendsto_id
      simpa using ((Real.tendsto_exp_atBot.comp hatBot).mul_const
        (finPhiHat B D hBD n x)).mul_const (finPhiHat B D hBD n y)
  have hval : finPhiHat B D hBD 0 x * (finPhiHat B D hBD 0 y)⁻¹ *
      (∑ n : Fin (N + 1), if n = 0 then finPhiHat B D hBD 0 x * finPhiHat B D hBD 0 y else 0) =
      finStationaryDist B D x := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← finPhiHat_zero_sq hBD]
    calc finPhiHat B D hBD 0 x * (finPhiHat B D hBD 0 y)⁻¹ *
          (finPhiHat B D hBD 0 x * finPhiHat B D hBD 0 y)
        = finPhiHat B D hBD 0 x ^ 2 *
            ((finPhiHat B D hBD 0 y)⁻¹ * finPhiHat B D hBD 0 y) := by ring
      _ = finPhiHat B D hBD 0 x ^ 2 := by
        rw [inv_mul_cancel₀ (finPhiHat_zero_ne_zero hBD y), mul_one]
  rw [← hval]
  exact hlim_sum.const_mul _

/-- Ergodic convergence `lim_{t → ∞} 𝒫(x; t) = π(x)` for any normalized initial distribution on
`Fin (N + 1)`. -/
theorem finClassicalEvolution_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {P0 : Fin (N + 1) → ℝ}
    (hP0 : ∑ y : Fin (N + 1), P0 y = 1) (x : Fin (N + 1)) :
    Tendsto (fun t ↦ finClassicalEvolution B D P0 t x) atTop (𝓝 (finStationaryDist B D x)) := by
  have heq : (fun t ↦ finClassicalEvolution B D P0 t x) =
      fun t ↦ ∑ y : Fin (N + 1), finClassicalTransition B D t x y * P0 y :=
    funext fun _ ↦ rfl
  rw [heq, show finStationaryDist B D x = ∑ y : Fin (N + 1), finStationaryDist B D x * P0 y by
    rw [← Finset.mul_sum, hP0, mul_one]]
  exact tendsto_finsetSum _ fun y _ ↦ (finClassicalTransition_tendsto hBD x y).mul_const (P0 y)

/-! ### Section 2: Semi-Infinite Continuous-Time Evolution on `ℕ` -/

private lemma natPhi0_sq_summable {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D) :
    Summable fun x : ℕ ↦ natPhi0 B D x ^ 2 := by
  have hs := ((isSummableNatBirthDeathRates_iff B D).mp hBD).2.summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs

/-- Strict positivity `d₀ > 0` of the semi-infinite normalization constant. -/
theorem natNormConst0_pos {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D) :
    0 < natNormConst0 B D := by
  rw [natNormConst0_def]
  have hpos : 0 < ∑' x : ℕ, natPhi0 B D x ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < natPhi0 B D 0 ^ 2)
      ((natPhi0_sq_summable hBD).le_tsum 0 fun y _ ↦ sq_nonneg _)
  exact div_pos one_pos (Real.sqrt_pos.mpr hpos)

/-- Strict positivity `π(x) > 0` of the semi-infinite stationary distribution. -/
theorem natStationaryDist_pos {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D) (x : ℕ) :
    0 < natStationaryDist B D x := by
  rw [natStationaryDist_apply]
  exact mul_pos (sq_pos_of_pos (natNormConst0_pos hBD))
    (sq_pos_of_pos (natPhi0_pos ((isSummableNatBirthDeathRates_iff B D).mp hBD).1 x))

/-- Normalization `∑'_{x : ℕ} π(x) = 1` (`HasSum (natStationaryDist B D) 1`) on `ℕ`. -/
theorem natStationaryDist_hasSum {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D) :
    HasSum (natStationaryDist B D) 1 := by
  have hsum := natPhi0_sq_summable hBD
  have hpos : 0 < ∑' x : ℕ, natPhi0 B D x ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < natPhi0 B D 0 ^ 2)
      (hsum.le_tsum 0 fun y _ ↦ sq_nonneg _)
  have hmul := hsum.hasSum.mul_left (natNormConst0 B D ^ 2)
  have h1 : natNormConst0 B D ^ 2 * ∑' x : ℕ, natPhi0 B D x ^ 2 = 1 := by
    rw [natNormConst0_def, div_pow, one_pow, Real.sq_sqrt hpos.le, one_div_mul_cancel hpos.ne']
  rw [h1] at hmul
  exact hmul.congr_fun fun x ↦ natStationaryDist_apply B D x

/-- Spectral expansion coefficients `c_n = ∑'_{x : ℕ} φ̂_n(x) φ̂₀(x)⁻¹ P₀(x)` on `ℕ`. -/
def natClassicalCoeff (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (P0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' x : ℕ, phiHat n x * (phiHat 0 x)⁻¹ * P0 x

theorem natClassicalCoeff_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (P0 : ℕ → ℝ) :
    natClassicalCoeff phiHat P0 = fun n ↦ ∑' x : ℕ, phiHat n x * (phiHat 0 x)⁻¹ * P0 x := by
  rfl

@[simp]
theorem natClassicalCoeff_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (P0 : ℕ → ℝ) (n : ℕ) :
    natClassicalCoeff phiHat P0 n = ∑' x : ℕ, phiHat n x * (phiHat 0 x)⁻¹ * P0 x := by
  rfl

/-- Semi-infinite classical continuous-time evolution
`𝒫(x; t) = φ̂₀(x) ∑'_{n : ℕ} c_n e^{-ℰ(n) t} φ̂_n(x)`. -/
def natClassicalEvolution (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) (t : ℝ) (x : ℕ) : ℝ :=
  phiHat 0 x * ∑' n : ℕ, natClassicalCoeff phiHat P0 n * Real.exp (-E n * t) * phiHat n x

theorem natClassicalEvolution_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) :
    natClassicalEvolution phiHat E P0 = fun t x ↦
      phiHat 0 x *
        ∑' n : ℕ, natClassicalCoeff phiHat P0 n * Real.exp (-E n * t) * phiHat n x := by
  rfl

@[simp]
theorem natClassicalEvolution_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) (t : ℝ) (x : ℕ) :
    natClassicalEvolution phiHat E P0 t x =
      phiHat 0 x *
        ∑' n : ℕ, natClassicalCoeff phiHat P0 n * Real.exp (-E n * t) * phiHat n x := by
  rfl

/-- Semi-infinite classical continuous-time transition kernel
`𝒫(x, y; t) = φ̂₀(x) φ̂₀(y)⁻¹ ∑'_{n : ℕ} e^{-ℰ(n) t} φ̂_n(x) φ̂_n(y)`. -/
def natClassicalTransition (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) : ℝ :=
  phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, Real.exp (-E n * t) * phiHat n x * phiHat n y

theorem natClassicalTransition_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) :
    natClassicalTransition phiHat E = fun t x y ↦
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, Real.exp (-E n * t) * phiHat n x * phiHat n y := by
  rfl

@[simp]
theorem natClassicalTransition_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    natClassicalTransition phiHat E t x y =
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, Real.exp (-E n * t) * phiHat n x * phiHat n y := by
  rfl

private lemma realVertexKet_eq_single (x : ℕ) :
    realVertexKet x = lp.single 2 x (1 : ℝ) := by
  refine lp.ext (funext fun y ↦ ?_)
  by_cases hy : y = x
  · subst hy; simp
  · rw [realVertexKet_apply_of_ne hy, lp.single_apply, Pi.single_eq_of_ne hy]

private lemma inner_realVertexKet_right (u : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    ⟪u, realVertexKet x⟫ = u x := by
  rw [realVertexKet_eq_single, lp.inner_single_right]; simp

private lemma inner_realVertexKet_left (x : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪realVertexKet x, u⟫ = u x := by
  rw [realVertexKet_eq_single, lp.inner_single_left]; simp

private lemma repr_realVertexKet_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x n : ℕ) :
    phiHat.repr (realVertexKet x) n = phiHat n x := by
  rw [phiHat.repr_apply_apply, inner_realVertexKet_right]

private lemma holderConjugate_two_two :
    Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
  rw [Real.holderConjugate_iff]; norm_num

private lemma lp2_summable_mul (u w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun i : ℕ ↦ u i * w i :=
  Summable.of_norm <| by simpa [norm_mul] using lp.summable_mul holderConjugate_two_two u w

/-- Completeness `∑'_{n : ℕ} φ̂_n(x) φ̂_n(y) = δ_{x,y}` of a real `HilbertBasis` of `ℓ²(ℕ, ℝ)`. -/
theorem natHilbertBasis_complete (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (x y : ℕ) :
    Summable (fun n : ℕ ↦ phiHat n x * phiHat n y) ∧
      (∑' n : ℕ, phiHat n x * phiHat n y) = if x = y then 1 else 0 := by
  have hs := phiHat.summable_inner_mul_inner (realVertexKet x) (realVertexKet y)
  have ht := phiHat.tsum_inner_mul_inner (realVertexKet x) (realVertexKet y)
  simp only [inner_realVertexKet_left, inner_realVertexKet_right] at hs ht
  refine ⟨hs, ht.trans ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]; exact realVertexKet_apply_of_ne (Ne.symm hxy)

/-- Summability of the defining series for `natClassicalCoeff phiHat P0 n` whenever
`P₀ / φ̂₀ ∈ ℓ²(ℕ)`. -/
theorem natClassicalCoeff_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (n : ℕ) :
    Summable fun x : ℕ ↦ phiHat n x * (phiHat 0 x)⁻¹ * P0 x := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩
  exact (lp2_summable_mul (phiHat n) q0).congr fun x ↦ by dsimp [q0]; ring

private lemma natClassicalCoeff_eq_repr (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (n : ℕ) :
    natClassicalCoeff phiHat P0 n = phiHat.repr ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩ n := by
  rw [phiHat.repr_apply_apply, lp.inner_eq_tsum, natClassicalCoeff_apply]
  refine tsum_congr fun x ↦ ?_
  change phiHat n x * (phiHat 0 x)⁻¹ * P0 x = (P0 x / phiHat 0 x) * phiHat n x
  ring

/-- Square-summability `c ∈ ℓ²(ℕ)` of the expansion coefficients `natClassicalCoeff phiHat P0`. -/
theorem natClassicalCoeff_memℓp (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) :
    Memℓp (natClassicalCoeff phiHat P0) 2 := by
  have heq : natClassicalCoeff phiHat P0 =
      fun n ↦ phiHat.repr ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩ n :=
    funext (natClassicalCoeff_eq_repr phiHat hP0_l2)
  rw [heq]
  exact lp.memℓp _

private lemma memℓp_exp_mul {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ Real.exp (-E n * t) * c n) 2 := by
  have hc : Memℓp (fun n : ℕ ↦ c n) 2 := lp.memℓp c
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  refine hc.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
  gcongr
  have hexp_le : Real.exp (-E n * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hE n)) ht)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

private def diagExpLp {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ Real.exp (-E n * t) * c n, memℓp_exp_mul hE ht c⟩

@[simp]
private lemma diagExpLp_apply {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagExpLp hE ht c n = Real.exp (-E n * t) * c n := rfl

private def spectralSemigroup (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  phiHat.repr.symm (diagExpLp hE ht (phiHat.repr u))

private lemma repr_spectralSemigroup (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    phiHat.repr (spectralSemigroup phiHat hE ht u) = diagExpLp hE ht (phiHat.repr u) :=
  phiHat.repr.apply_symm_apply _

private lemma spectralSemigroup_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    spectralSemigroup phiHat hE ht u x =
      ∑' n : ℕ, phiHat.repr u n * Real.exp (-E n * t) * phiHat n x := by
  rw [← inner_realVertexKet_left, ← phiHat.repr.inner_map_map, repr_spectralSemigroup,
    lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change diagExpLp hE ht (phiHat.repr u) n * phiHat.repr (realVertexKet x) n = _
  rw [diagExpLp_apply, repr_realVertexKet_apply]; ring

/-- Summability of the defining series for `natClassicalEvolution phiHat E P0 t x` for `t ≥ 0`. -/
theorem natClassicalEvolution_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {P0 : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (x : ℕ) :
    Summable fun n : ℕ ↦ natClassicalCoeff phiHat P0 n * Real.exp (-E n * t) * phiHat n x := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩
  refine (lp2_summable_mul (diagExpLp hE ht (phiHat.repr q0))
    (phiHat.repr (realVertexKet x))).congr fun n ↦ ?_
  rw [diagExpLp_apply, repr_realVertexKet_apply]
  have hcoeff := natClassicalCoeff_eq_repr phiHat hP0_l2 n
  dsimp [q0]; rw [← hcoeff]; ring

/-- Summability of the defining series for `natClassicalTransition phiHat E t x y` for `t ≥ 0`. -/
theorem natClassicalTransition_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t) (x y : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-E n * t) * phiHat n x * phiHat n y := by
  refine (lp2_summable_mul (diagExpLp hE ht (phiHat.repr (realVertexKet y)))
    (phiHat.repr (realVertexKet x))).congr fun n ↦ ?_
  rw [diagExpLp_apply, repr_realVertexKet_apply, repr_realVertexKet_apply]; ring

private lemma natPhiHat_zero_ne_zero {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x) (x : ℕ) :
    phiHat 0 x ≠ 0 := by
  rw [hphi0 x]
  exact mul_ne_zero (natNormConst0_pos hBD).ne'
    (natPhi0_pos ((isSummableNatBirthDeathRates_iff B D).mp hBD).1 x).ne'

/-- Ground expansion coefficient `c₀ = 1` on `ℕ` for any normalized initial distribution
`HasSum P0 1`. -/
theorem natClassicalCoeff_zero {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {P0 : ℕ → ℝ} (hP0_sum : HasSum P0 1) :
    natClassicalCoeff phiHat P0 0 = 1 := by
  rw [natClassicalCoeff_apply, ← hP0_sum.tsum_eq]
  exact tsum_congr fun x ↦ by rw [mul_inv_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 x), one_mul]

/-- Initial value `𝒫(x; 0) = P₀(x)` of the semi-infinite classical evolution. -/
theorem natClassicalEvolution_zero {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (E : ℕ → ℝ) {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (x : ℕ) :
    natClassicalEvolution phiHat E P0 0 x = P0 x := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun y ↦ P0 y / phiHat 0 y, hP0_l2⟩
  have htsum : (∑' n : ℕ, natClassicalCoeff phiHat P0 n * Real.exp (-E n * 0) * phiHat n x) =
      P0 x / phiHat 0 x := by
    have h1 := phiHat.tsum_inner_mul_inner (realVertexKet x) q0
    simp only [inner_realVertexKet_left, ← phiHat.repr_apply_apply] at h1
    exact h1.symm.trans (tsum_congr fun n ↦ by
      rw [mul_zero, Real.exp_zero, mul_one, natClassicalCoeff_eq_repr phiHat hP0_l2 n]
      dsimp [q0]; ring) |>.symm
  rw [natClassicalEvolution_apply, htsum,
    mul_div_cancel₀ _ (natPhiHat_zero_ne_zero hBD hphi0 x)]

/-- Initial value `𝒫(x, y; 0) = δ_{x,y}` of the semi-infinite classical transition kernel. -/
theorem natClassicalTransition_zero {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (E : ℕ → ℝ) (x y : ℕ) :
    natClassicalTransition phiHat E 0 x y = if x = y then 1 else 0 := by
  rw [natClassicalTransition_apply]
  have hcomp : (∑' n : ℕ, Real.exp (-E n * 0) * phiHat n x * phiHat n y) =
      if x = y then 1 else 0 := by simpa using (natHilbertBasis_complete phiHat x y).2
  rw [hcomp]
  by_cases hxy : x = y
  · subst hxy; simp [mul_inv_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 x)]
  · simp [hxy]

/-- Chapman–Kolmogorov equation `𝒫(x, y; t + s) = ∑'_{z : ℕ} 𝒫(x, z; t) 𝒫(z, y; s)` on `ℕ` for
`t, s ≥ 0`. -/
theorem natClassicalTransition_chapman_kolmogorov {B D : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : ℕ) :
    Summable (fun z : ℕ ↦
      natClassicalTransition phiHat E t x z * natClassicalTransition phiHat E s z y) ∧
      natClassicalTransition phiHat E (t + s) x y =
        ∑' z : ℕ,
          natClassicalTransition phiHat E t x z * natClassicalTransition phiHat E s z y := by
  have htrans_eq : ∀ {r : ℝ} (hr : 0 ≤ r) (a b : ℕ),
      natClassicalTransition phiHat E r a b =
        phiHat 0 a * (phiHat 0 b)⁻¹ * spectralSemigroup phiHat hE hr (realVertexKet b) a := by
    intro r hr a b
    rw [natClassicalTransition_apply, spectralSemigroup_apply]
    congr 1; refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
  have hsym_ket : ∀ {r : ℝ} (hr : 0 ≤ r) (a b : ℕ),
      spectralSemigroup phiHat hE hr (realVertexKet b) a =
        spectralSemigroup phiHat hE hr (realVertexKet a) b := by
    intro r hr a b
    rw [spectralSemigroup_apply, spectralSemigroup_apply]
    refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply, repr_realVertexKet_apply]; ring
  have hterm : ∀ z : ℕ,
      natClassicalTransition phiHat E t x z * natClassicalTransition phiHat E s z y =
        (phiHat 0 x * (phiHat 0 y)⁻¹) *
          (spectralSemigroup phiHat hE ht (realVertexKet x) z *
            spectralSemigroup phiHat hE hs (realVertexKet y) z) := fun z ↦ by
    rw [htrans_eq ht x z, htrans_eq hs z y, hsym_ket ht x z]
    calc (phiHat 0 x * (phiHat 0 z)⁻¹ * spectralSemigroup phiHat hE ht (realVertexKet x) z) *
          (phiHat 0 z * (phiHat 0 y)⁻¹ * spectralSemigroup phiHat hE hs (realVertexKet y) z)
        = phiHat 0 x * (phiHat 0 y)⁻¹ * ((phiHat 0 z)⁻¹ * phiHat 0 z) *
            (spectralSemigroup phiHat hE ht (realVertexKet x) z *
              spectralSemigroup phiHat hE hs (realVertexKet y) z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 z), mul_one]
  have hsum_z : Summable (fun z : ℕ ↦
      natClassicalTransition phiHat E t x z * natClassicalTransition phiHat E s z y) :=
    ((lp2_summable_mul (spectralSemigroup phiHat hE ht (realVertexKet x))
      (spectralSemigroup phiHat hE hs (realVertexKet y))).mul_left
      (phiHat 0 x * (phiHat 0 y)⁻¹)).congr fun z ↦ (hterm z).symm
  refine ⟨hsum_z, ?_⟩
  simp_rw [hterm, tsum_mul_left]
  rw [htrans_eq (add_nonneg ht hs) x y]
  congr 1
  have hinner_z : (∑' z : ℕ, spectralSemigroup phiHat hE ht (realVertexKet x) z *
      spectralSemigroup phiHat hE hs (realVertexKet y) z) =
      ⟪spectralSemigroup phiHat hE ht (realVertexKet x),
        spectralSemigroup phiHat hE hs (realVertexKet y)⟫ := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun z ↦ mul_comm _ _
  rw [hinner_z, ← phiHat.repr.inner_map_map, repr_spectralSemigroup, repr_spectralSemigroup,
    lp.inner_eq_tsum, spectralSemigroup_apply]
  refine tsum_congr fun n ↦ ?_
  change phiHat.repr (realVertexKet y) n * Real.exp (-E n * (t + s)) * phiHat n x =
    diagExpLp hE hs (phiHat.repr (realVertexKet y)) n *
      diagExpLp hE ht (phiHat.repr (realVertexKet x)) n
  rw [diagExpLp_apply, diagExpLp_apply, repr_realVertexKet_apply phiHat x n,
    show -E n * (t + s) = -E n * t + -E n * s by ring, Real.exp_add]
  ring

private lemma spectral_tsum_tendsto (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE_pos : ∀ n : ℕ, n ≠ 0 → 0 < E n)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℕ, c n * Real.exp (-E n * t) * phiHat n x)
      atTop (𝓝 (c 0 * phiHat 0 x)) := by
  have hE_nonneg : ∀ n : ℕ, 0 ≤ E n := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn, hE0]
    · exact (hE_pos n hn).le
  have hbound_sum : Summable (fun n : ℕ ↦ ‖c n‖ * ‖phiHat n x‖) :=
    (lp.summable_mul holderConjugate_two_two c (phiHat.repr (realVertexKet x))).congr fun n ↦ by
      rw [repr_realVertexKet_apply]
  let g : ℕ → ℝ := fun n ↦ if n = 0 then c 0 * phiHat 0 x else 0
  have hlim_term : ∀ n : ℕ,
      Tendsto (fun t : ℝ ↦ c n * Real.exp (-E n * t) * phiHat n x) atTop (𝓝 (g n)) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [g, hE0]
    · dsimp [g]; simp only [hn, ↓reduceIte]
      have hatBot : Tendsto (fun t : ℝ ↦ -E n * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hE_pos n hn)) tendsto_id
      simpa using ((Real.tendsto_exp_atBot.comp hatBot).const_mul (c n)).mul_const (phiHat n x)
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ,
      ‖c n * Real.exp (-E n * t) * phiHat n x‖ ≤ ‖c n‖ * ‖phiHat n x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht n
    have hexp_le : Real.exp (-E n * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hE_nonneg n)) ht)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖c n‖ * Real.exp (-E n * t) * ‖phiHat n x‖
        ≤ ‖c n‖ * 1 * ‖phiHat n x‖ := by gcongr
      _ = ‖c n‖ * ‖phiHat n x‖ := by ring
  have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hlim_term hbound
  rwa [show (∑' n : ℕ, g n) = c 0 * phiHat 0 x by simp [g]] at htannery

/-- Ergodic convergence `lim_{t → ∞} 𝒫(x; t) = π(x)` of the semi-infinite classical evolution. -/
theorem natClassicalEvolution_tendsto {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE_pos : ∀ n : ℕ, n ≠ 0 → 0 < E n)
    {P0 : ℕ → ℝ} (hP0_sum : HasSum P0 1) (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2)
    (x : ℕ) :
    Tendsto (fun t ↦ natClassicalEvolution phiHat E P0 t x)
      atTop (𝓝 (natStationaryDist B D x)) := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨natClassicalCoeff phiHat P0, natClassicalCoeff_memℓp phiHat hP0_l2⟩
  have hlim := (spectral_tsum_tendsto phiHat hE0 hE_pos c x).const_mul (phiHat 0 x)
  have hval : phiHat 0 x * (c 0 * phiHat 0 x) = natStationaryDist B D x := by
    change phiHat 0 x * (natClassicalCoeff phiHat P0 0 * phiHat 0 x) = natStationaryDist B D x
    rw [natClassicalCoeff_zero hBD hphi0 hP0_sum, one_mul, hphi0 x, natStationaryDist_apply]; ring
  rwa [hval] at hlim

/-- Ergodic convergence `lim_{t → ∞} 𝒫(x, y; t) = π(x)` of the semi-infinite transition kernel. -/
theorem natClassicalTransition_tendsto {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE_pos : ∀ n : ℕ, n ≠ 0 → 0 < E n) (x y : ℕ) :
    Tendsto (fun t ↦ natClassicalTransition phiHat E t x y)
      atTop (𝓝 (natStationaryDist B D x)) := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := phiHat.repr (realVertexKet y)
  have hlim := (spectral_tsum_tendsto phiHat hE0 hE_pos c x).const_mul
    (phiHat 0 x * (phiHat 0 y)⁻¹)
  have hcongr : (fun t : ℝ ↦
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, c n * Real.exp (-E n * t) * phiHat n x) =
      fun t : ℝ ↦ natClassicalTransition phiHat E t x y := by
    ext t; rw [natClassicalTransition_apply]; congr 1
    refine tsum_congr fun n ↦ ?_
    change phiHat.repr (realVertexKet y) n * Real.exp (-E n * t) * phiHat n x = _
    rw [repr_realVertexKet_apply]; ring
  have hval : phiHat 0 x * (phiHat 0 y)⁻¹ * (c 0 * phiHat 0 x) = natStationaryDist B D x := by
    change phiHat 0 x * (phiHat 0 y)⁻¹ * (phiHat.repr (realVertexKet y) 0 * phiHat 0 x) = _
    rw [repr_realVertexKet_apply, hphi0 x, natStationaryDist_apply]
    calc natNormConst0 B D * natPhi0 B D x * (phiHat 0 y)⁻¹ *
          (phiHat 0 y * (natNormConst0 B D * natPhi0 B D x))
        = (natNormConst0 B D ^ 2 * natPhi0 B D x ^ 2) * ((phiHat 0 y)⁻¹ * phiHat 0 y) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 y), mul_one]
  rwa [hcongr, hval] at hlim

/-- Transition-kernel superposition `𝒫(x; t) = ∑'_{y : ℕ} 𝒫(x, y; t) P₀(y)` on `ℕ` for `t ≥ 0`. -/
theorem natClassicalEvolution_eq_tsum_transition
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) {P0 : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP0_l2 : Memℓp (fun y ↦ P0 y / phiHat 0 y) 2) (x : ℕ) :
    Summable (fun y : ℕ ↦ natClassicalTransition phiHat E t x y * P0 y) ∧
      natClassicalEvolution phiHat E P0 t x =
        ∑' y : ℕ, natClassicalTransition phiHat E t x y * P0 y := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun y ↦ P0 y / phiHat 0 y, hP0_l2⟩
  have hterm : ∀ y : ℕ, natClassicalTransition phiHat E t x y * P0 y =
      phiHat 0 x * (spectralSemigroup phiHat hE ht (realVertexKet x) y * q0 y) := fun y ↦ by
    have htrans : natClassicalTransition phiHat E t x y =
        phiHat 0 x * (phiHat 0 y)⁻¹ * spectralSemigroup phiHat hE ht (realVertexKet x) y := by
      rw [natClassicalTransition_apply, spectralSemigroup_apply]
      congr 1; refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
    rw [htrans]; dsimp [q0]; rw [div_eq_mul_inv]; ring
  have hsum : Summable (fun y : ℕ ↦ natClassicalTransition phiHat E t x y * P0 y) :=
    ((lp2_summable_mul (spectralSemigroup phiHat hE ht (realVertexKet x)) q0).mul_left
      (phiHat 0 x)).congr fun y ↦ (hterm y).symm
  refine ⟨hsum, ?_⟩
  simp_rw [hterm, tsum_mul_left]
  rw [natClassicalEvolution_apply]
  congr 1
  have hinner : (∑' y : ℕ, spectralSemigroup phiHat hE ht (realVertexKet x) y * q0 y) =
      ⟪spectralSemigroup phiHat hE ht (realVertexKet x), q0⟫ := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun y ↦ mul_comm _ _
  rw [hinner, ← phiHat.repr.inner_map_map, repr_spectralSemigroup, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change natClassicalCoeff phiHat P0 n * Real.exp (-E n * t) * phiHat n x =
    (phiHat.repr q0) n * diagExpLp hE ht (phiHat.repr (realVertexKet x)) n
  rw [diagExpLp_apply, repr_realVertexKet_apply, ← natClassicalCoeff_eq_repr phiHat hP0_l2 n]
  ring

/-- Column probability conservation `∑'_{x : ℕ} 𝒫(x, y; t) = 1` of the semi-infinite transition
kernel for `t ≥ 0`. -/
theorem natClassicalTransition_hasSum {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t) (y : ℕ) :
    HasSum (fun x : ℕ ↦ natClassicalTransition phiHat E t x y) 1 := by
  have hterm : ∀ x : ℕ, natClassicalTransition phiHat E t x y =
      (phiHat 0 y)⁻¹ *
        (phiHat 0 x * spectralSemigroup phiHat hE ht (realVertexKet y) x) := fun x ↦ by
    rw [natClassicalTransition_apply, spectralSemigroup_apply]
    have hts : (∑' n : ℕ, Real.exp (-E n * t) * phiHat n x * phiHat n y) =
        ∑' n : ℕ, phiHat.repr (realVertexKet y) n * Real.exp (-E n * t) * phiHat n x :=
      tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
    rw [hts]; ring
  have hsum : Summable (fun x : ℕ ↦ natClassicalTransition phiHat E t x y) :=
    ((lp2_summable_mul (phiHat 0) (spectralSemigroup phiHat hE ht (realVertexKet y))).mul_left
      (phiHat 0 y)⁻¹).congr fun x ↦ (hterm x).symm
  have htsum : (∑' x : ℕ, natClassicalTransition phiHat E t x y) = 1 := by
    simp_rw [hterm, tsum_mul_left]
    have hinner : (∑' x : ℕ, phiHat 0 x * spectralSemigroup phiHat hE ht (realVertexKet y) x) =
        ⟪phiHat 0, spectralSemigroup phiHat hE ht (realVertexKet y)⟫ := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun x ↦ mul_comm _ _
    rw [hinner, ← phiHat.repr.inner_map_map, phiHat.repr_self, repr_spectralSemigroup,
      lp.inner_single_left, diagExpLp_apply, repr_realVertexKet_apply]
    simp [hE0, inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 y)]
  exact htsum ▸ hsum.hasSum

/-- Conservation of total probability `∑'_{x : ℕ} 𝒫(x; t) = 1` on `ℕ` for `t ≥ 0`. -/
theorem natClassicalEvolution_hasSum {B D : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE : ∀ n, 0 ≤ E n) {t : ℝ} (ht : 0 ≤ t)
    {P0 : ℕ → ℝ} (hP0_sum : HasSum P0 1) (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) :
    HasSum (natClassicalEvolution phiHat E P0 t) 1 := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩
  have hterm : ∀ x : ℕ, natClassicalEvolution phiHat E P0 t x =
      phiHat 0 x * spectralSemigroup phiHat hE ht q0 x := fun x ↦ by
    rw [natClassicalEvolution_apply, spectralSemigroup_apply]
    congr 1; exact tsum_congr fun n ↦ by rw [← natClassicalCoeff_eq_repr phiHat hP0_l2 n]
  have hsum : Summable (natClassicalEvolution phiHat E P0 t) :=
    (lp2_summable_mul (phiHat 0) (spectralSemigroup phiHat hE ht q0)).congr fun x ↦ (hterm x).symm
  have htsum : (∑' x : ℕ, natClassicalEvolution phiHat E P0 t x) = 1 := by
    simp_rw [hterm]
    have hinner : (∑' x : ℕ, phiHat 0 x * spectralSemigroup phiHat hE ht q0 x) =
        ⟪phiHat 0, spectralSemigroup phiHat hE ht q0⟫ := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun x ↦ mul_comm _ _
    rw [hinner, ← phiHat.repr.inner_map_map, phiHat.repr_self, repr_spectralSemigroup,
      lp.inner_single_left, diagExpLp_apply, ← natClassicalCoeff_eq_repr phiHat hP0_l2 0,
      hE0, neg_zero, zero_mul, Real.exp_zero, one_mul, natClassicalCoeff_zero hBD hphi0 hP0_sum]
    simp
  exact htsum ▸ hsum.hasSum

end Papers.arxiv_2212_10710
