module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xie Xie, Chen He, Feifei Gao, Zhu Han, and Z. Jane Wang, "Joint Precoding for Active Intelligent
Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks",
arXiv:2206.13801 (v1), https://arxiv.org/abs/2206.13801. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Active Intelligent Transmitting Surface Channel, Signal, and WSR Model

Formalizes the outdoor-to-indoor millimeter-wave (mmWave) downlink communication model assisted by
an active intelligent transmitting surface (active-ITS), including uniform planar array (UPA)
steering vectors, Saleh--Valenzuela multipath channels, active-ITS amplification and phase-shift
matrices, received signal expressions, interference-plus-noise covariance matrices, SINR matrices,
achievable user rates, weighted sum-rate (WSR) power-constrained feasibility, passive-RIS
specialization, and a finite WSR upper bound.

## Main declarations

* `Papers.«arxiv-2206.13801».frobeniusNormSq`: squared Frobenius norm of a complex matrix, together
  with trace, diagonal, scalar, unitary-invariance, and submultiplicativity identities.
* `Papers.«arxiv-2206.13801».upaArrayResponse`, `Papers.«arxiv-2206.13801».upaArrayResponseVec`:
  UPA steering vector on an `H × V` grid and its unit-norm normalization.
* `Papers.«arxiv-2206.13801».salehValenzuelaChannel`, `Papers.«arxiv-2206.13801».bsToItsChannel`,
  `Papers.«arxiv-2206.13801».itsToUeChannel`: Saleh--Valenzuela multipath mmWave channel matrices.
* `Papers.«arxiv-2206.13801».ampDiagMatrix`, `Papers.«arxiv-2206.13801».phaseDiagMatrix`,
  `Papers.«arxiv-2206.13801».transmissiveCoeffMatrix`: diagonal amplification matrix `A`,
  phase-shift matrix `Θ`, and Hadamard transmissive coefficient matrix `Φ = A ⊙ Θ`.
* `Papers.«arxiv-2206.13801».bsTransmitSignal`, `Papers.«arxiv-2206.13801».itsReceivedSignal`,
  `Papers.«arxiv-2206.13801».itsRefractedSignal`, `Papers.«arxiv-2206.13801».ueReceivedSignal`:
  baseband signal transmission, active-ITS refraction with amplified noise, and multi-user
  reception.
* `Papers.«arxiv-2206.13801».interferenceNoiseCov`, `Papers.«arxiv-2206.13801».totalSignalCov`,
  `Papers.«arxiv-2206.13801».sinrMatrix`, `Papers.«arxiv-2206.13801».achievableRate`,
  `Papers.«arxiv-2206.13801».weightedSumRate`: positive-definite interference-plus-noise
  covariance, SINR matrix, non-negative achievable data rates, and WSR objective.
* `Papers.«arxiv-2206.13801».bsPowerUsed`, `Papers.«arxiv-2206.13801».itsPowerUsed`,
  `Papers.«arxiv-2206.13801».passiveRIS_specialization`,
  `Papers.«arxiv-2206.13801».weightedSumRate_le_upperBound`: BS and active-ITS power constraints,
  passive-RIS reduction, and finite WSR upper bound under the active-ITS power budget.

## Source correspondence

Corresponds to `2022June11Arxiv.tex` (`arXiv:2206.13801v1`),
Section II (`\label{sec2}`):
* Subsection II.A (`\eqref{aresponse}` and unnumbered channel equations): `upaArrayResponse`,
  `upaArrayResponseVec`, `salehValenzuelaChannel`, `bsToItsChannel`, `itsToUeChannel`.
* Subsection II.B (signal, covariance, SINR, and rate equations): `ampDiagMatrix`,
  `phaseDiagMatrix`, `transmissiveCoeffMatrix`, `bsTransmitSignal`, `itsReceivedSignal`,
  `itsRefractedSignal`, `ueReceivedSignal`, `interferenceNoiseCov`, `totalSignalCov`,
  `sinrMatrix`, `achievableRate`.
* Subsection II.C (`\eqref{p1}`--`\eqref{p13}` and Remark 1): `weightedSumRate`, `bsPowerUsed`,
  `itsPowerUsed`, `passiveRIS_specialization`, `weightedSumRate_le_upperBound`.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2206_13801

/-! ### 1. Squared Frobenius norm and spectral log-determinant bound -/

section Frobenius

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a complex matrix `A`. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Definitional equation for `ActiveITS.frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := rfl

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobeniusNormSq]

/-- Expresses `frobeniusNormSq A` as the real part of `Tr(Aᴴ * A)`. -/
theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Expresses `frobeniusNormSq A` as the real part of `Tr(A * Aᴴ)`. -/
theorem frobeniusNormSq_eq_re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.trace_mul_comm]

/-- Conjugate transposition preserves the squared Frobenius norm. -/
@[simp, grind =]
theorem frobeniusNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq Aᴴ = frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← frobeniusNormSq_eq_re_trace_mul_conjTranspose]

/-- Scaling a matrix scales its squared Frobenius norm by `‖c‖ ^ 2`. -/
@[simp, grind =]
theorem frobeniusNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobeniusNormSq (c • A) = ‖c‖ ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

/-- Squared Frobenius norm of a diagonal matrix. -/
@[simp, grind =]
theorem frobeniusNormSq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    frobeniusNormSq (Matrix.diagonal d) = ∑ i, ‖d i‖ ^ 2 := by
  simp only [frobeniusNormSq_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [apply_ite]

/-- Squared Frobenius norm of the identity matrix. -/
@[simp, grind =]
theorem frobeniusNormSq_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobeniusNormSq (1 : Matrix n n ℂ) = Fintype.card n := by
  rw [← Matrix.diagonal_one, frobeniusNormSq_diagonal]
  simp

/-- Submultiplicativity of the squared Frobenius norm. -/
theorem frobeniusNormSq_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobeniusNormSq (A * B) ≤ frobeniusNormSq A * frobeniusNormSq B := by
  simp only [frobeniusNormSq_def, Matrix.mul_apply]
  have hcs (i : m) (j : n) :
      ‖∑ l : k, A i l * B l j‖ ^ 2 ≤ (∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ‖B l j‖ ^ 2) := by
    calc ‖∑ l : k, A i l * B l j‖ ^ 2
        ≤ (∑ l : k, ‖A i l * B l j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ l : k, ‖A i l‖ * ‖B l j‖) ^ 2 := by simp only [norm_mul]
      _ ≤ (∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ‖B l j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ ‖A i l‖) (fun l ↦ ‖B l j‖)
  calc ∑ i : m, ∑ j : n, ‖∑ l : k, A i l * B l j‖ ^ 2
      ≤ ∑ i : m, ∑ j : n, (∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ‖B l j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = ∑ i : m, (∑ l : k, ‖A i l‖ ^ 2) * (∑ j : n, ∑ l : k, ‖B l j‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : m, ∑ l : k, ‖A i l‖ ^ 2) * (∑ j : n, ∑ l : k, ‖B l j‖ ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : m, ∑ l : k, ‖A i l‖ ^ 2) * (∑ l : k, ∑ j : n, ‖B l j‖ ^ 2) := by
        congr 1
        exact Finset.sum_comm

/-- Left multiplication by an isometric matrix preserves the squared Frobenius norm. -/
theorem frobeniusNormSq_isometry_mul {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] {U : Matrix m k ℂ} (hU : Uᴴ * U = 1) (A : Matrix k n ℂ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul,
    frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- If `B` is positive semidefinite, then `1 + B` has real determinant `≥ 1` and
`Real.log (1 + B).det.re ≤ B.trace.re`. -/
theorem one_le_re_det_one_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    1 ≤ (1 + B).det.re ∧ (1 + B).det.im = 0 ∧ Real.log (1 + B).det.re ≤ B.trace.re := by
  have hdiag :
      1 + B =
        (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.1.eigenvectorUnitary)
          (Matrix.diagonal (fun i ↦ ((1 + hB.1.eigenvalues i : ℝ) : ℂ))) := by
    have h1 :
        Matrix.diagonal (fun i ↦ ((1 + hB.1.eigenvalues i : ℝ) : ℂ)) =
          1 + Matrix.diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h1, map_add, map_one, ← hB.1.spectral_theorem]
  have hdet_eq : (1 + B).det = ((∏ i : n, (1 + hB.1.eigenvalues i) : ℝ) : ℂ) := by
    have hu :
        (hB.1.eigenvectorUnitary : Matrix n n ℂ) * star (hB.1.eigenvectorUnitary : Matrix n n ℂ) =
          1 :=
      Unitary.mul_star_self_of_mem hB.1.eigenvectorUnitary.2
    rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
      mul_comm (hB.1.eigenvectorUnitary : Matrix n n ℂ).det, mul_assoc,
      ← Matrix.det_mul, hu, Matrix.det_one, mul_one, Matrix.det_diagonal]
    simp
  have hdet_re : (1 + B).det.re = ∏ i : n, (1 + hB.1.eigenvalues i) := by
    rw [hdet_eq, Complex.ofReal_re]
  have hdet_im : (1 + B).det.im = 0 := by
    rw [hdet_eq, Complex.ofReal_im]
  have heig_nonneg : ∀ i : n, 0 ≤ hB.1.eigenvalues i := hB.eigenvalues_nonneg
  have hprod_ge_one : 1 ≤ ∏ i : n, (1 + hB.1.eigenvalues i) := by
    simpa using finset_prod_le_prod_nonneg Finset.univ
      (fun _ : n ↦ (1 : ℝ)) (fun i : n ↦ 1 + hB.1.eigenvalues i)
      (fun _ _ ↦ zero_le_one) (fun i _ ↦ by linarith [heig_nonneg i])
  have hprod_pos : 0 < ∏ i : n, (1 + hB.1.eigenvalues i) := lt_of_lt_of_le zero_lt_one hprod_ge_one
  have hprod_le_exp :
      ∏ i : n, (1 + hB.1.eigenvalues i) ≤ Real.exp (∑ i : n, hB.1.eigenvalues i) := by
    rw [Real.exp_sum]
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun i : n ↦ 1 + hB.1.eigenvalues i) (fun i : n ↦ Real.exp (hB.1.eigenvalues i))
      (fun i _ ↦ by linarith [heig_nonneg i])
      (fun i _ ↦ by linarith [Real.add_one_le_exp (hB.1.eigenvalues i)])
  have htr_re : B.trace.re = ∑ i : n, hB.1.eigenvalues i := by
    rw [hB.1.trace_eq_sum_eigenvalues]
    simp
  refine ⟨hdet_re ▸ hprod_ge_one, hdet_im, ?_⟩
  rw [hdet_re, htr_re]
  calc Real.log (∏ i : n, (1 + hB.1.eigenvalues i))
      ≤ Real.log (Real.exp (∑ i : n, hB.1.eigenvalues i)) :=
        Real.log_le_log hprod_pos hprod_le_exp
    _ = ∑ i : n, hB.1.eigenvalues i := Real.log_exp _

end Frobenius

/-! ### 2. Uniform planar array steering vectors and Saleh--Valenzuela channels -/

section ChannelModel

/-- Uniform planar array (UPA) steering vector on an `H × V` grid with element spacing `d`,
carrier wavelength `lam`, azimuth angle `ν`, and elevation angle `ϑ`. -/
noncomputable def upaArrayResponse (H V : ℕ) (d lam ν ϑ : ℝ) : Fin H × Fin V → ℂ :=
  fun idx ↦
    ((1 / Real.sqrt ((H : ℝ) * (V : ℝ)) : ℝ) : ℂ) *
      Complex.exp
        ((2 * Real.pi * d / lam *
          ((idx.1 : ℝ) * Real.sin ϑ * Real.sin ν + (idx.2 : ℝ) * Real.cos ϑ) : ℝ) *
          Complex.I)

/-- Definitional equation for `ActiveITS.upaArrayResponse`. -/
theorem upaArrayResponse_def (H V : ℕ) (d lam ν ϑ : ℝ) (idx : Fin H × Fin V) :
    upaArrayResponse H V d lam ν ϑ idx =
      ((1 / Real.sqrt ((H : ℝ) * (V : ℝ)) : ℝ) : ℂ) *
        Complex.exp
          ((2 * Real.pi * d / lam *
            ((idx.1 : ℝ) * Real.sin ϑ * Real.sin ν + (idx.2 : ℝ) * Real.cos ϑ) : ℝ) *
            Complex.I) := rfl

/-- Flattened `H * V`-element UPA steering vector indexed by `Fin (H * V)`. -/
noncomputable def upaArrayResponseVec (H V : ℕ) (d lam ν ϑ : ℝ) : Fin (H * V) → ℂ :=
  upaArrayResponse H V d lam ν ϑ ∘ finProdFinEquiv.symm

/-- Definitional equation for `ActiveITS.upaArrayResponseVec`. -/
theorem upaArrayResponseVec_def (H V : ℕ) (d lam ν ϑ : ℝ) (m : Fin (H * V)) :
    upaArrayResponseVec H V d lam ν ϑ m =
      upaArrayResponse H V d lam ν ϑ (finProdFinEquiv.symm m) := rfl

/-- Under half-wavelength spacing `d = lam / 2` (`lam ≠ 0`), the spatial phase factor `2π d / lam`
simplifies to `π`. -/
theorem upaArrayResponse_halfWavelength (H V : ℕ) {d lam : ℝ} (hlam : lam ≠ 0)
    (hd : d = lam / 2) (ν ϑ : ℝ) (idx : Fin H × Fin V) :
    upaArrayResponse H V d lam ν ϑ idx =
      ((1 / Real.sqrt ((H : ℝ) * (V : ℝ)) : ℝ) : ℂ) *
        Complex.exp
          ((Real.pi * ((idx.1 : ℝ) * Real.sin ϑ * Real.sin ν + (idx.2 : ℝ) * Real.cos ϑ) : ℝ) *
            Complex.I) := by
  rw [upaArrayResponse_def]
  have hfac : 2 * Real.pi * d / lam = Real.pi := by
    rw [hd]
    field_simp [hlam]
  rw [hfac]

/-- Every UPA steering vector on a nonempty `H × V` grid (`0 < H`, `0 < V`) has unit Euclidean
norm squared. -/
theorem upaArrayResponse_normSq_eq_one {H V : ℕ} (hH : 0 < H) (hV : 0 < V)
    (d lam ν ϑ : ℝ) :
    ∑ idx : Fin H × Fin V, ‖upaArrayResponse H V d lam ν ϑ idx‖ ^ 2 = 1 := by
  have hHV : (0 : ℝ) < (H : ℝ) * (V : ℝ) := mul_pos (Nat.cast_pos.mpr hH) (Nat.cast_pos.mpr hV)
  have hterm :
      ∀ idx : Fin H × Fin V,
        ‖upaArrayResponse H V d lam ν ϑ idx‖ ^ 2 = 1 / ((H : ℝ) * (V : ℝ)) := by
    intro idx
    rw [upaArrayResponse_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one, _root_.one_div_pow, Real.sq_sqrt hHV.le]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  exact mul_one_div_cancel hHV.ne'

/-- The flattened UPA steering vector has unit Euclidean norm squared when `0 < H` and `0 < V`. -/
theorem upaArrayResponseVec_normSq_eq_one {H V : ℕ} (hH : 0 < H) (hV : 0 < V)
    (d lam ν ϑ : ℝ) :
    ∑ m : Fin (H * V), ‖upaArrayResponseVec H V d lam ν ϑ m‖ ^ 2 = 1 := by
  rw [← upaArrayResponse_normSq_eq_one hH hV d lam ν ϑ]
  exact Equiv.sum_comp finProdFinEquiv.symm
    (fun idx ↦ ‖upaArrayResponse H V d lam ν ϑ idx‖ ^ 2)

/-- Saleh--Valenzuela multipath channel matrix formed from `L` propagation paths with complex path
gains `γ`, receive array response vectors `aRx`, and transmit array response vectors `aTx`. -/
noncomputable def salehValenzuelaChannel (M_rx M_tx L : ℕ) (γ : Fin L → ℂ)
    (aRx : Fin L → Fin M_rx → ℂ) (aTx : Fin L → Fin M_tx → ℂ) :
    Matrix (Fin M_rx) (Fin M_tx) ℂ :=
  ((Real.sqrt (((M_rx : ℝ) * (M_tx : ℝ)) / (L : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L, γ l • Matrix.vecMulVec (aRx l) (star (aTx l))

/-- Definitional equation for `ActiveITS.salehValenzuelaChannel`. -/
theorem salehValenzuelaChannel_def (M_rx M_tx L : ℕ) (γ : Fin L → ℂ)
    (aRx : Fin L → Fin M_rx → ℂ) (aTx : Fin L → Fin M_tx → ℂ) :
    salehValenzuelaChannel M_rx M_tx L γ aRx aTx =
      ((Real.sqrt (((M_rx : ℝ) * (M_tx : ℝ)) / (L : ℝ)) : ℝ) : ℂ) •
        ∑ l : Fin L, γ l • Matrix.vecMulVec (aRx l) (star (aTx l)) := rfl

/-- BS-to-ITS Saleh--Valenzuela channel matrix `G ∈ ℂ^{(H_I V_I) × (H_B V_B)}` built from UPA
steering vectors. -/
noncomputable def bsToItsChannel (H_B V_B H_I V_I L_BI : ℕ) (d lam : ℝ)
    (α_path : Fin L_BI → ℂ) (ν_AOA ϑ_AOA ν_AOD ϑ_AOD : Fin L_BI → ℝ) :
    Matrix (Fin (H_I * V_I)) (Fin (H_B * V_B)) ℂ :=
  salehValenzuelaChannel (H_I * V_I) (H_B * V_B) L_BI α_path
    (fun l ↦ upaArrayResponseVec H_I V_I d lam (ν_AOA l) (ϑ_AOA l))
    (fun l ↦ upaArrayResponseVec H_B V_B d lam (ν_AOD l) (ϑ_AOD l))

/-- Definitional equation for `ActiveITS.bsToItsChannel`. -/
theorem bsToItsChannel_def (H_B V_B H_I V_I L_BI : ℕ) (d lam : ℝ)
    (α_path : Fin L_BI → ℂ) (ν_AOA ϑ_AOA ν_AOD ϑ_AOD : Fin L_BI → ℝ) :
    bsToItsChannel H_B V_B H_I V_I L_BI d lam α_path ν_AOA ϑ_AOA ν_AOD ϑ_AOD =
      salehValenzuelaChannel (H_I * V_I) (H_B * V_B) L_BI α_path
        (fun l ↦ upaArrayResponseVec H_I V_I d lam (ν_AOA l) (ϑ_AOA l))
        (fun l ↦ upaArrayResponseVec H_B V_B d lam (ν_AOD l) (ϑ_AOD l)) := rfl

/-- ITS-to-UE `k` Saleh--Valenzuela channel matrix `H_k` built from UPA steering vectors. -/
noncomputable def itsToUeChannel (H_I V_I H_U V_U P_IU : ℕ) (d lam : ℝ)
    (β_path : Fin P_IU → ℂ) (ν_AOA ϑ_AOA ν_AOD ϑ_AOD : Fin P_IU → ℝ) :
    Matrix (Fin (H_U * V_U)) (Fin (H_I * V_I)) ℂ :=
  salehValenzuelaChannel (H_U * V_U) (H_I * V_I) P_IU β_path
    (fun p ↦ upaArrayResponseVec H_U V_U d lam (ν_AOA p) (ϑ_AOA p))
    (fun p ↦ upaArrayResponseVec H_I V_I d lam (ν_AOD p) (ϑ_AOD p))

/-- Definitional equation for `ActiveITS.itsToUeChannel`. -/
theorem itsToUeChannel_def (H_I V_I H_U V_U P_IU : ℕ) (d lam : ℝ)
    (β_path : Fin P_IU → ℂ) (ν_AOA ϑ_AOA ν_AOD ϑ_AOD : Fin P_IU → ℝ) :
    itsToUeChannel H_I V_I H_U V_U P_IU d lam β_path ν_AOA ϑ_AOA ν_AOD ϑ_AOD =
      salehValenzuelaChannel (H_U * V_U) (H_I * V_I) P_IU β_path
        (fun p ↦ upaArrayResponseVec H_U V_U d lam (ν_AOA p) (ϑ_AOA p))
        (fun p ↦ upaArrayResponseVec H_I V_I d lam (ν_AOD p) (ϑ_AOD p)) := rfl

end ChannelModel

/-! ### 3. Active-ITS diagonal matrices and baseband signal model -/

section SignalModel

/-- Diagonal power-amplification matrix `A = diag(a₁, …, a_N)` of an active-ITS. -/
def ampDiagMatrix {N : ℕ} (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (a n : ℂ))

/-- Definitional equation for `ActiveITS.ampDiagMatrix`. -/
theorem ampDiagMatrix_def {N : ℕ} (a : Fin N → ℝ) :
    ampDiagMatrix a = Matrix.diagonal (fun n ↦ (a n : ℂ)) := rfl

@[simp, grind =]
theorem ampDiagMatrix_apply {N : ℕ} (a : Fin N → ℝ) (i j : Fin N) :
    ampDiagMatrix a i j = if i = j then (a i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Diagonal transmissive phase-shifting matrix `Θ = diag(exp(i φ₁), …, exp(i φ_N))`. -/
noncomputable def phaseDiagMatrix {N : ℕ} (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I))

/-- Definitional equation for `ActiveITS.phaseDiagMatrix`. -/
theorem phaseDiagMatrix_def {N : ℕ} (φ : Fin N → ℝ) :
    phaseDiagMatrix φ = Matrix.diagonal (fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)) := rfl

@[simp, grind =]
theorem phaseDiagMatrix_apply {N : ℕ} (φ : Fin N → ℝ) (i j : Fin N) :
    phaseDiagMatrix φ i j = if i = j then Complex.exp ((φ i : ℂ) * Complex.I) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Active-ITS transmissive coefficient matrix `Φ = A ⊙ Θ` formed as the Hadamard product of `A`
and `Θ`. -/
noncomputable def transmissiveCoeffMatrix {N : ℕ} (a φ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ampDiagMatrix a ⊙ phaseDiagMatrix φ

/-- Definitional equation for `ActiveITS.transmissiveCoeffMatrix`. -/
theorem transmissiveCoeffMatrix_def {N : ℕ} (a φ : Fin N → ℝ) :
    transmissiveCoeffMatrix a φ = ampDiagMatrix a ⊙ phaseDiagMatrix φ := rfl

@[simp, grind =]
theorem transmissiveCoeffMatrix_apply {N : ℕ} (a φ : Fin N → ℝ) (i j : Fin N) :
    transmissiveCoeffMatrix a φ i j =
      if i = j then (a i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I) else 0 := by
  simp only [transmissiveCoeffMatrix_def, Matrix.hadamard_apply, ampDiagMatrix_apply,
    phaseDiagMatrix_apply]
  split_ifs <;> simp

/-- `transmissiveCoeffMatrix a φ` equals `diag(a_n exp(i φ_n))`. -/
theorem transmissiveCoeffMatrix_eq_diagonal {N : ℕ} (a φ : Fin N → ℝ) :
    transmissiveCoeffMatrix a φ =
      Matrix.diagonal (fun n ↦ (a n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)) := by
  ext i j
  simp [Matrix.diagonal_apply]

/-- `transmissiveCoeffMatrix a φ` also equals `ampDiagMatrix a * phaseDiagMatrix φ`. -/
theorem transmissiveCoeffMatrix_eq_mul {N : ℕ} (a φ : Fin N → ℝ) :
    transmissiveCoeffMatrix a φ = ampDiagMatrix a * phaseDiagMatrix φ := by
  rw [transmissiveCoeffMatrix_eq_diagonal, ampDiagMatrix_def, phaseDiagMatrix_def,
    Matrix.diagonal_mul_diagonal]

/-- The phase-shifting matrix `Θ` is unitary: `Θᴴ * Θ = 1`. -/
@[simp, grind =]
theorem phaseDiagMatrix_conjTranspose_mul_self {N : ℕ} (φ : Fin N → ℝ) :
    (phaseDiagMatrix φ)ᴴ * phaseDiagMatrix φ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseDiagMatrix_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
      simp
    · intro b _ hbi
      simp [hbi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbj : b = j
    · subst hbj
      simp [Ne.symm hij]
    · simp [hbj]

/-- `Φᴴ * Φ = diag(a_n ^ 2)`. -/
theorem transmissiveCoeffMatrix_conjTranspose_mul_self {N : ℕ} (a φ : Fin N → ℝ) :
    (transmissiveCoeffMatrix a φ)ᴴ * transmissiveCoeffMatrix a φ =
      Matrix.diagonal (fun n ↦ ((a n ^ 2 : ℝ) : ℂ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, transmissiveCoeffMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]
      calc (a i : ℂ) * Complex.exp (-((φ i : ℂ) * Complex.I)) *
            ((a i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I))
          = ((a i : ℂ) * (a i : ℂ)) *
              (Complex.exp (-((φ i : ℂ) * Complex.I)) * Complex.exp ((φ i : ℂ) * Complex.I)) := by
            ring
        _ = ((a i ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
              ← Complex.ofReal_mul, sq]
    · intro b _ hbi
      simp [hbi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbj : b = j
    · subst hbj
      simp [Ne.symm hij]
    · simp [hbj]

/-- Squared Frobenius norm of `transmissiveCoeffMatrix a φ` equals `∑ n, a n ^ 2`. -/
theorem frobeniusNormSq_transmissiveCoeffMatrix {N : ℕ} (a φ : Fin N → ℝ) :
    frobeniusNormSq (transmissiveCoeffMatrix a φ) = ∑ n : Fin N, a n ^ 2 := by
  rw [transmissiveCoeffMatrix_eq_diagonal, frobeniusNormSq_diagonal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
    sq_abs]

/-- Baseband signal `x = ∑_k W_k s_k` transmitted by the BS. -/
def bsTransmitSignal {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (s_vec : Fin K → Fin s → ℂ) : Fin M_t → ℂ :=
  ∑ k : Fin K, W k *ᵥ s_vec k

/-- Definitional equation for `ActiveITS.bsTransmitSignal`. -/
theorem bsTransmitSignal_def {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (s_vec : Fin K → Fin s → ℂ) :
    bsTransmitSignal W s_vec = ∑ k : Fin K, W k *ᵥ s_vec k := rfl

/-- Signal `y_ITS^r = G x + υ` incident at the active-ITS. -/
def itsReceivedSignal {M_t N : ℕ} (G : Matrix (Fin N) (Fin M_t) ℂ)
    (x : Fin M_t → ℂ) (υ : Fin N → ℂ) : Fin N → ℂ :=
  G *ᵥ x + υ

/-- Definitional equation for `ActiveITS.itsReceivedSignal`. -/
theorem itsReceivedSignal_def {M_t N : ℕ} (G : Matrix (Fin N) (Fin M_t) ℂ)
    (x : Fin M_t → ℂ) (υ : Fin N → ℂ) :
    itsReceivedSignal G x υ = G *ᵥ x + υ := rfl

/-- Refracted signal `y_ITS^t = κ A Θ (G x + υ)` leaving the active-ITS. -/
def itsRefractedSignal {N : ℕ} (κ : ℝ) (A Θ : Matrix (Fin N) (Fin N) ℂ)
    (y_r : Fin N → ℂ) : Fin N → ℂ :=
  (κ : ℂ) • ((A * Θ) *ᵥ y_r)

/-- Definitional equation for `ActiveITS.itsRefractedSignal`. -/
theorem itsRefractedSignal_def {N : ℕ} (κ : ℝ) (A Θ : Matrix (Fin N) (Fin N) ℂ)
    (y_r : Fin N → ℂ) :
    itsRefractedSignal κ A Θ y_r = (κ : ℂ) • ((A * Θ) *ᵥ y_r) := rfl

/-- Signal `y_k` received at the `k`-th UE after passing through the active-ITS and channel
`H_k`. -/
def ueReceivedSignal {M_t M_r N K s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (s_vec : Fin K → Fin s → ℂ)
    (υ : Fin N → ℂ) (n_k : Fin M_r → ℂ) (k : Fin K) : Fin M_r → ℂ :=
  (κ : ℂ) • ((H_kᴴ * Φ * G * W k) *ᵥ s_vec k) +
    (∑ i ∈ Finset.univ.erase k, (κ : ℂ) • ((H_kᴴ * Φ * G * W i) *ᵥ s_vec i)) +
    (κ : ℂ) • ((H_kᴴ * Φ) *ᵥ υ) + n_k

/-- Definitional equation for `ActiveITS.ueReceivedSignal`. -/
theorem ueReceivedSignal_def {M_t M_r N K s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (s_vec : Fin K → Fin s → ℂ)
    (υ : Fin N → ℂ) (n_k : Fin M_r → ℂ) (k : Fin K) :
    ueReceivedSignal κ G H_k Φ W s_vec υ n_k k =
      (κ : ℂ) • ((H_kᴴ * Φ * G * W k) *ᵥ s_vec k) +
        (∑ i ∈ Finset.univ.erase k, (κ : ℂ) • ((H_kᴴ * Φ * G * W i) *ᵥ s_vec i)) +
        (κ : ℂ) • ((H_kᴴ * Φ) *ᵥ υ) + n_k := rfl

/-- End-to-end equivalence between `H_kᴴ y_ITS^t + n_k` (with `Φ = A * Θ`) and
`ueReceivedSignal`. -/
theorem ueReceivedSignal_eq_endToEnd {M_t M_r N K s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (A Θ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (s_vec : Fin K → Fin s → ℂ) (υ : Fin N → ℂ) (n_k : Fin M_r → ℂ) (k : Fin K) :
    H_kᴴ *ᵥ itsRefractedSignal κ A Θ (itsReceivedSignal G (bsTransmitSignal W s_vec) υ) + n_k =
      ueReceivedSignal κ G H_k (A * Θ) W s_vec υ n_k k := by
  rw [itsRefractedSignal_def, itsReceivedSignal_def, bsTransmitSignal_def, ueReceivedSignal_def]
  have hsum :
      (κ : ℂ) • ((H_kᴴ * (A * Θ) * G) *ᵥ ∑ i : Fin K, W i *ᵥ s_vec i) =
        (κ : ℂ) • ((H_kᴴ * (A * Θ) * G * W k) *ᵥ s_vec k) +
          ∑ i ∈ Finset.univ.erase k, (κ : ℂ) • ((H_kᴴ * (A * Θ) * G * W i) *ᵥ s_vec i) := by
    rw [Matrix.mulVec_sum, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [Matrix.mulVec_mulVec]
  calc H_kᴴ *ᵥ ((κ : ℂ) • ((A * Θ) *ᵥ (G *ᵥ (∑ i : Fin K, W i *ᵥ s_vec i) + υ))) + n_k
      = (κ : ℂ) •
          (H_kᴴ *ᵥ ((A * Θ) *ᵥ (G *ᵥ ∑ i : Fin K, W i *ᵥ s_vec i) + (A * Θ) *ᵥ υ)) + n_k := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    _ = (κ : ℂ) • ((H_kᴴ * (A * Θ) * G) *ᵥ ∑ i : Fin K, W i *ᵥ s_vec i) +
          (κ : ℂ) • ((H_kᴴ * (A * Θ)) *ᵥ υ) + n_k := by
        rw [Matrix.mulVec_add, smul_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (κ : ℂ) • ((H_kᴴ * (A * Θ) * G * W k) *ᵥ s_vec k) +
          (∑ i ∈ Finset.univ.erase k, (κ : ℂ) • ((H_kᴴ * (A * Θ) * G * W i) *ᵥ s_vec i)) +
          (κ : ℂ) • ((H_kᴴ * (A * Θ)) *ᵥ υ) + n_k := by
        rw [hsum]

end SignalModel

/-! ### 4. Covariance matrices, SINR, achievable rates, and WSR problem formulation -/

section ProblemFormulation

/-- Effective desired channel matrix `S_k = κ H_kᴴ Φ G W_k` for user `k`. -/
def desiredChannelMatrix {M_t M_r N s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W_k : Matrix (Fin M_t) (Fin s) ℂ) : Matrix (Fin M_r) (Fin s) ℂ :=
  (κ : ℂ) • (H_kᴴ * Φ * G * W_k)

/-- Definitional equation for `ActiveITS.desiredChannelMatrix`. -/
theorem desiredChannelMatrix_def {M_t M_r N s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    desiredChannelMatrix κ G H_k Φ W_k = (κ : ℂ) • (H_kᴴ * Φ * G * W_k) := rfl

/-- Product `S_k * S_kᴴ` expanded as `κ^2 H_kᴴ Φ G W_k W_kᴴ Gᴴ Φᴴ H_k`. -/
theorem desiredChannelMatrix_mul_conjTranspose {M_t M_r N s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    desiredChannelMatrix κ G H_k Φ W_k * (desiredChannelMatrix κ G H_k Φ W_k)ᴴ =
      ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W_k * W_kᴴ * Gᴴ * Φᴴ * H_k) := by
  rw [desiredChannelMatrix_def, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    sq, Complex.ofReal_mul]

/-- Interference-plus-noise covariance matrix `V_k` at user `k`. -/
def interferenceNoiseCov {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin M_r) (Fin M_r) ℂ :=
  (∑ i ∈ Finset.univ.erase k,
      ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) +
    ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k) +
    (σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)

/-- Definitional equation for `ActiveITS.interferenceNoiseCov`. -/
theorem interferenceNoiseCov_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    interferenceNoiseCov κ δ σSq G H_k Φ W k =
      (∑ i ∈ Finset.univ.erase k,
          ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) +
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k) +
        (σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ) := rfl

/-- Total received signal covariance matrix `V̄_k = V_k + κ^2 H_kᴴ Φ G W_k W_kᴴ Gᴴ Φᴴ H_k`. -/
def totalSignalCov {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin M_r) (Fin M_r) ℂ :=
  interferenceNoiseCov κ δ σSq G H_k Φ W k +
    ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W k * (W k)ᴴ * Gᴴ * Φᴴ * H_k)

/-- Definitional equation for `ActiveITS.totalSignalCov`. -/
theorem totalSignalCov_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    totalSignalCov κ δ σSq G H_k Φ W k =
      interferenceNoiseCov κ δ σSq G H_k Φ W k +
        ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W k * (W k)ᴴ * Gᴴ * Φᴴ * H_k) := rfl

/-- Expresses `totalSignalCov` as `interferenceNoiseCov + S_k * S_kᴴ`. -/
theorem totalSignalCov_eq_add_desired {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    totalSignalCov κ δ σSq G H_k Φ W k =
      interferenceNoiseCov κ δ σSq G H_k Φ W k +
        desiredChannelMatrix κ G H_k Φ (W k) * (desiredChannelMatrix κ G H_k Φ (W k))ᴴ := by
  rw [totalSignalCov_def, desiredChannelMatrix_mul_conjTranspose]

/-- Expresses `totalSignalCov` as the full sum over all `K` users plus active-ITS and thermal
noise covariances. -/
theorem totalSignalCov_eq_sum_all {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    totalSignalCov κ δ σSq G H_k Φ W k =
      (∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) +
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k) +
        (σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ) := by
  rw [totalSignalCov_def, interferenceNoiseCov_def]
  have hsum :
      (∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) =
        ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W k * (W k)ᴴ * Gᴴ * Φᴴ * H_k) +
          ∑ i ∈ Finset.univ.erase k,
            ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsum]
  abel

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]
  exact ⟨by simpa using hr, by simp⟩

private theorem ofReal_pos_complex {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) := by
  rw [Complex.pos_iff]
  exact ⟨by simpa using hr, by simp⟩

private theorem posSemidef_sum {n ι : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_conj_term {M_t M_r N s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W_i : Matrix (Fin M_t) (Fin s) ℂ) :
    (((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W_i * W_iᴴ * Gᴴ * Φᴴ * H_k)).PosSemidef := by
  rw [← desiredChannelMatrix_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The interference-plus-noise covariance matrix `V_k` is positive semidefinite even when
`0 ≤ σSq`. -/
theorem interferenceNoiseCov_posSemidef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 ≤ σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (interferenceNoiseCov κ δ σSq G H_k Φ W k).PosSemidef := by
  rw [interferenceNoiseCov_def]
  have h1 :
      (∑ i ∈ Finset.univ.erase k,
        ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)).PosSemidef :=
    posSemidef_sum _ _ fun i _ ↦ posSemidef_conj_term κ G H_k Φ (W i)
  have h2 : (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)).PosSemidef := by
    have hmul : H_kᴴ * Φ * Φᴴ * H_k = (H_kᴴ * Φ) * (H_kᴴ * Φ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul
      (ofReal_nonneg_complex (by positivity))
  have h3 : ((σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ofReal_nonneg_complex hσ)
  exact (h1.add h2).add h3

/-- The interference-plus-noise covariance matrix `V_k` is positive definite whenever `0 < σSq`. -/
theorem interferenceNoiseCov_posDef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (interferenceNoiseCov κ δ σSq G H_k Φ W k).PosDef := by
  rw [interferenceNoiseCov_def]
  have h1 :
      (∑ i ∈ Finset.univ.erase k,
        ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)).PosSemidef :=
    posSemidef_sum _ _ fun i _ ↦ posSemidef_conj_term κ G H_k Φ (W i)
  have h2 : (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)).PosSemidef := by
    have hmul : H_kᴴ * Φ * Φᴴ * H_k = (H_kᴴ * Φ) * (H_kᴴ * Φ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul
      (ofReal_nonneg_complex (by positivity))
  have h3 : ((σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (ofReal_pos_complex hσ)
  rw [add_comm]
  exact h3.add_posSemidef (h1.add h2)

/-- The total received signal covariance matrix `V̄_k` is positive definite whenever `0 < σSq`. -/
theorem totalSignalCov_posDef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (totalSignalCov κ δ σSq G H_k Φ W k).PosDef := by
  rw [totalSignalCov_def]
  exact (interferenceNoiseCov_posDef κ δ hσ G H_k Φ W k).add_posSemidef
    (posSemidef_conj_term κ G H_k Φ (W k))

/-- SINR matrix `Γ_k = κ^2 H_kᴴ Φ G W_k W_kᴴ Gᴴ Φᴴ H_k V_k⁻¹` at user `k`. -/
noncomputable def sinrMatrix {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin M_r) (Fin M_r) ℂ :=
  ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W k * (W k)ᴴ * Gᴴ * Φᴴ * H_k) *
    (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹

/-- Definitional equation for `ActiveITS.sinrMatrix`. -/
theorem sinrMatrix_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    sinrMatrix κ δ σSq G H_k Φ W k =
      ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W k * (W k)ᴴ * Gᴴ * Φᴴ * H_k) *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ := rfl

/-- Sylvester determinant identity: `det(I_{M_r} + Γ_k) = det(I_s + S_kᴴ V_k⁻¹ S_k)`. -/
theorem det_one_add_sinrMatrix_eq {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    ((1 : Matrix (Fin M_r) (Fin M_r) ℂ) + sinrMatrix κ δ σSq G H_k Φ W k).det =
      ((1 : Matrix (Fin s) (Fin s) ℂ) +
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k)).det := by
  rw [sinrMatrix_def, ← desiredChannelMatrix_mul_conjTranspose, Matrix.mul_assoc,
    Matrix.det_one_add_mul_comm]

/-- The dual Gram-capacitance matrix `I_s + S_kᴴ V_k⁻¹ S_k` is positive definite when `0 < σSq`. -/
theorem one_add_desired_conj_inv_mul_posDef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    ((1 : Matrix (Fin s) (Fin s) ℂ) +
      (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
        desiredChannelMatrix κ G H_k Φ (W k)).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    ((interferenceNoiseCov_posDef κ δ hσ G H_k Φ W k).inv.posSemidef.conjTranspose_mul_mul_same _)

/-- For `0 < σSq`, `det(I + Γ_k)` is real with real part `≥ 1`. -/
theorem one_le_re_det_one_add_sinrMatrix {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    1 ≤ ((1 : Matrix (Fin M_r) (Fin M_r) ℂ) + sinrMatrix κ δ σSq G H_k Φ W k).det.re ∧
      ((1 : Matrix (Fin M_r) (Fin M_r) ℂ) + sinrMatrix κ δ σSq G H_k Φ W k).det.im = 0 := by
  rw [det_one_add_sinrMatrix_eq]
  have hB :
      ((desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
        desiredChannelMatrix κ G H_k Φ (W k)).PosSemidef :=
    (interferenceNoiseCov_posDef κ δ hσ G H_k Φ W k).inv.posSemidef.conjTranspose_mul_mul_same _
  rcases one_le_re_det_one_add_of_posSemidef hB with ⟨h1, him, _⟩
  exact ⟨h1, him⟩

/-- Achievable data rate `R_k = log det(I + Γ_k)` (in nats) of the `k`-th UE. -/
noncomputable def achievableRate {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : ℝ :=
  Real.log ((1 : Matrix (Fin M_r) (Fin M_r) ℂ) + sinrMatrix κ δ σSq G H_k Φ W k).det.re

/-- Definitional equation for `ActiveITS.achievableRate`. -/
theorem achievableRate_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    achievableRate κ δ σSq G H_k Φ W k =
      Real.log ((1 : Matrix (Fin M_r) (Fin M_r) ℂ) + sinrMatrix κ δ σSq G H_k Φ W k).det.re := rfl

/-- The achievable data rate `R_k` is nonnegative whenever `0 < σSq`. -/
theorem achievableRate_nonneg {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    0 ≤ achievableRate κ δ σSq G H_k Φ W k := by
  rw [achievableRate_def]
  exact Real.log_nonneg (one_le_re_det_one_add_sinrMatrix κ δ hσ G H_k Φ W k).1

/-- Weighted sum-rate (WSR) objective `R(W, Φ) = ∑_k α_k R_k`. -/
noncomputable def weightedSumRate {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  ∑ k : Fin K, α k * achievableRate κ δ (σSq k) G (H k) Φ W k

/-- Definitional equation for `ActiveITS.weightedSumRate`. -/
theorem weightedSumRate_def {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    weightedSumRate κ δ σSq α G H Φ W =
      ∑ k : Fin K, α k * achievableRate κ δ (σSq k) G (H k) Φ W k := rfl

/-- Total BS transmit power `∑_k ‖W_k‖_F^2`. -/
noncomputable def bsPowerUsed {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  ∑ k : Fin K, frobeniusNormSq (W k)

/-- Definitional equation for `ActiveITS.bsPowerUsed`. -/
theorem bsPowerUsed_def {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    bsPowerUsed W = ∑ k : Fin K, frobeniusNormSq (W k) := rfl

/-- Active-ITS total output amplification power `∑_k κ^2 ‖Φ G W_k‖_F^2 + δ^2 κ^2 ‖Φ‖_F^2`. -/
noncomputable def itsPowerUsed {M_t N K s : ℕ} (κ δ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  (∑ k : Fin K, κ ^ 2 * frobeniusNormSq (Φ * G * W k)) + δ ^ 2 * κ ^ 2 * frobeniusNormSq Φ

/-- Definitional equation for `ActiveITS.itsPowerUsed`. -/
theorem itsPowerUsed_def {M_t N K s : ℕ} (κ δ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    itsPowerUsed κ δ G Φ W =
      (∑ k : Fin K, κ ^ 2 * frobeniusNormSq (Φ * G * W k)) + δ ^ 2 * κ ^ 2 * frobeniusNormSq Φ :=
  rfl

/-- Expresses `itsPowerUsed` in trace form, matching the trace constraint formulation. -/
theorem itsPowerUsed_eq_re_trace {M_t N K s : ℕ} (κ δ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    itsPowerUsed κ δ G Φ W =
      (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) +
        (((δ ^ 2 * κ ^ 2 : ℝ) : ℂ) • (Φᴴ * Φ)).trace.re := by
  rw [itsPowerUsed_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]

/-- Passive-RIS specialization: setting `A = I_N` (`a = fun _ ↦ 1`) makes `Φ = Θ` unitary, so
`‖Φ‖_F^2 = N` and `‖Φ G W_k‖_F^2 = ‖G W_k‖_F^2`. -/
theorem passiveRIS_specialization {M_t N s : ℕ} (φ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    ampDiagMatrix (fun _ : Fin N ↦ (1 : ℝ)) = 1 ∧
      transmissiveCoeffMatrix (fun _ : Fin N ↦ (1 : ℝ)) φ = phaseDiagMatrix φ ∧
      frobeniusNormSq (transmissiveCoeffMatrix (fun _ : Fin N ↦ (1 : ℝ)) φ) = N ∧
      frobeniusNormSq (transmissiveCoeffMatrix (fun _ : Fin N ↦ (1 : ℝ)) φ * G * W_k) =
        frobeniusNormSq (G * W_k) := by
  have hA : ampDiagMatrix (fun _ : Fin N ↦ (1 : ℝ)) = 1 := by
    rw [ampDiagMatrix_def]
    exact Matrix.diagonal_one
  have hΦ : transmissiveCoeffMatrix (fun _ : Fin N ↦ (1 : ℝ)) φ = phaseDiagMatrix φ := by
    rw [transmissiveCoeffMatrix_eq_mul, hA, Matrix.one_mul]
  refine ⟨hA, hΦ, ?_, ?_⟩
  · rw [hΦ, frobeniusNormSq_eq_re_trace_conjTranspose_mul (phaseDiagMatrix φ),
      phaseDiagMatrix_conjTranspose_mul_self, Matrix.trace_one, Complex.natCast_re,
      Fintype.card_fin]
  · rw [hΦ, Matrix.mul_assoc,
      frobeniusNormSq_isometry_mul (phaseDiagMatrix_conjTranspose_mul_self φ)]

private theorem trace_conj_inv_le_of_add_posSemidef {m s : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : P.PosSemidef) (S : Matrix (Fin m) (Fin s) ℂ) :
    (Sᴴ * ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ * S).trace.re ≤
      σSq⁻¹ * frobeniusNormSq S := by
  have hσI : ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (ofReal_pos_complex hσ)
  have hV : ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P).PosDef := hσI.add_posSemidef hP
  have hV_unit : IsUnit ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) := hV.isUnit
  have hV_mul_inv :
      ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) *
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)
  have hinv_mul_V :
      ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ *
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)
  have hV_inv_herm : ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ᴴ =
      ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hV.isHermitian.eq]
  have hM_psd : (P + ((σSq⁻¹ : ℝ) : ℂ) • (P * Pᴴ)).PosSemidef :=
    hP.add ((Matrix.posSemidef_self_mul_conjTranspose P).smul
      (ofReal_nonneg_complex (inv_nonneg.mpr hσ.le)))
  have hinner_eq :
      ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) *
        (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
          ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) *
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) =
      P + ((σSq⁻¹ : ℝ) : ℂ) • (P * Pᴴ) := by
    have h1 :
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) *
          (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) =
        ((σSq⁻¹ : ℝ) : ℂ) • P := by
      rw [Matrix.mul_sub, hV_mul_inv, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ.ne', Complex.ofReal_one,
        one_smul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      abel
    rw [h1, Matrix.smul_mul, Matrix.mul_add, smul_add, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one, one_smul,
      hP.isHermitian.eq]
  have hdiff_eq :
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ =
      (((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹)ᴴ *
        (P + ((σSq⁻¹ : ℝ) : ℂ) • (P * Pᴴ)) *
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ := by
    rw [hV_inv_herm, ← hinner_eq]
    calc ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
          ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹
        = 1 * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ *
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)) *
          (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) *
          (((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) *
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) := by
          rw [hinv_mul_V, hV_mul_inv]
      _ = ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ *
            (((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P) *
              (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
                ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) *
              ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)) *
            ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ := by
          simp only [Matrix.mul_assoc]
  have hdiff_psd :
      (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹).PosSemidef := by
    rw [hdiff_eq]
    exact hM_psd.conjTranspose_mul_mul_same _
  have hcong :
      (Sᴴ * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) * S).PosSemidef :=
    hdiff_psd.conjTranspose_mul_mul_same S
  have htr_nonneg :
      0 ≤ (Sᴴ * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) * S).trace.re :=
    (Complex.nonneg_iff.mp hcong.trace_nonneg).1
  have hsub_eq :
      Sᴴ * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹) * S =
      ((σSq⁻¹ : ℝ) : ℂ) • (Sᴴ * S) -
        Sᴴ * ((σSq : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + P)⁻¹ * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hsub_eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, ← frobeniusNormSq_eq_re_trace_conjTranspose_mul] at htr_nonneg
  linarith

/-- Per-user rate upper bound: `R_k ≤ σ_k⁻² ‖H_k‖_F^2 (κ^2 ‖Φ G W_k‖_F^2)`. -/
theorem achievableRate_le_bound {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    achievableRate κ δ σSq G H_k Φ W k ≤
      σSq⁻¹ * frobeniusNormSq H_k * (κ ^ 2 * frobeniusNormSq (Φ * G * W k)) := by
  rw [achievableRate_def, det_one_add_sinrMatrix_eq]
  have hV_inv_psd : (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹.PosSemidef :=
    (interferenceNoiseCov_posDef κ δ hσ G H_k Φ W k).inv.posSemidef
  have hB :
      ((desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
        desiredChannelMatrix κ G H_k Φ (W k)).PosSemidef :=
    hV_inv_psd.conjTranspose_mul_mul_same _
  have hlog :
      Real.log ((1 : Matrix (Fin s) (Fin s) ℂ) +
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k)).det.re ≤
      ((desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
        desiredChannelMatrix κ G H_k Φ (W k)).trace.re :=
    (one_le_re_det_one_add_of_posSemidef hB).2.2
  have hV_split :
      interferenceNoiseCov κ δ σSq G H_k Φ W k =
        (σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ) +
          ((∑ i ∈ Finset.univ.erase k,
              ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) +
            ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)) := by
    rw [interferenceNoiseCov_def]
    abel
  have hP_psd :
      ((∑ i ∈ Finset.univ.erase k,
          ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) +
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)).PosSemidef := by
    refine (posSemidef_sum _ _ fun i _ ↦ posSemidef_conj_term κ G H_k Φ (W i)).add ?_
    have hmul : H_kᴴ * Φ * Φᴴ * H_k = (H_kᴴ * Φ) * (H_kᴴ * Φ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul
      (ofReal_nonneg_complex (by positivity))
  have htr :
      ((desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
        (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
        desiredChannelMatrix κ G H_k Φ (W k)).trace.re ≤
      σSq⁻¹ * frobeniusNormSq (desiredChannelMatrix κ G H_k Φ (W k)) := by
    rw [hV_split]
    exact trace_conj_inv_le_of_add_posSemidef hσ hP_psd _
  have hS_norm :
      frobeniusNormSq (desiredChannelMatrix κ G H_k Φ (W k)) ≤
        frobeniusNormSq H_k * (κ ^ 2 * frobeniusNormSq (Φ * G * W k)) := by
    have hS_eq :
        desiredChannelMatrix κ G H_k Φ (W k) = (κ : ℂ) • (H_kᴴ * (Φ * G * W k)) := by
      simp [desiredChannelMatrix_def, Matrix.mul_assoc]
    rw [hS_eq, frobeniusNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
    calc frobeniusNormSq (H_kᴴ * (Φ * G * W k))
        ≤ frobeniusNormSq H_kᴴ * frobeniusNormSq (Φ * G * W k) :=
          frobeniusNormSq_mul_le _ _
      _ = frobeniusNormSq H_k * frobeniusNormSq (Φ * G * W k) := by
          rw [frobeniusNormSq_conjTranspose]
  calc Real.log ((1 : Matrix (Fin s) (Fin s) ℂ) +
          (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
            (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
            desiredChannelMatrix κ G H_k Φ (W k)).det.re
      ≤ ((desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k)).trace.re := hlog
    _ ≤ σSq⁻¹ * frobeniusNormSq (desiredChannelMatrix κ G H_k Φ (W k)) := htr
    _ ≤ σSq⁻¹ * (frobeniusNormSq H_k * (κ ^ 2 * frobeniusNormSq (Φ * G * W k))) :=
        mul_le_mul_of_nonneg_left hS_norm (inv_nonneg.mpr hσ.le)
    _ = σSq⁻¹ * frobeniusNormSq H_k * (κ ^ 2 * frobeniusNormSq (Φ * G * W k)) := by ring

/-- **Finite WSR upper bound**: under `0 ≤ α_k`, `0 < σ_k^2`, and the active-ITS amplification
power budget `itsPowerUsed κ δ G Φ W ≤ P_ITS`, the weighted sum-rate `R(W, Φ)` is uniformly
bounded above by `∑_k α_k σ_k⁻² ‖H_k‖_F^2 P_ITS`. -/
theorem weightedSumRate_le_upperBound {M_t M_r N K s : ℕ} (κ δ P_ITS : ℝ)
    (σSq α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 < σSq k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (hITS : itsPowerUsed κ δ G Φ W ≤ P_ITS) :
    weightedSumRate κ δ σSq α G H Φ W ≤
      ∑ k : Fin K, α k * ((σSq k)⁻¹ * frobeniusNormSq (H k) * P_ITS) := by
  rw [weightedSumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hα k)
  have hk_le : κ ^ 2 * frobeniusNormSq (Φ * G * W k) ≤ P_ITS := by
    have hterm_le :
        κ ^ 2 * frobeniusNormSq (Φ * G * W k) ≤
          ∑ i : Fin K, κ ^ 2 * frobeniusNormSq (Φ * G * W i) :=
      Finset.single_le_sum
        (f := fun i ↦ κ ^ 2 * frobeniusNormSq (Φ * G * W i))
        (fun i _ ↦ mul_nonneg (sq_nonneg κ) (frobeniusNormSq_nonneg _))
        (Finset.mem_univ k)
    have hnoise_nonneg : 0 ≤ δ ^ 2 * κ ^ 2 * frobeniusNormSq Φ :=
      mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg κ)) (frobeniusNormSq_nonneg Φ)
    linarith [itsPowerUsed_def κ δ G Φ W]
  calc achievableRate κ δ (σSq k) G (H k) Φ W k
      ≤ (σSq k)⁻¹ * frobeniusNormSq (H k) * (κ ^ 2 * frobeniusNormSq (Φ * G * W k)) :=
        achievableRate_le_bound κ δ (hσ k) G (H k) Φ W k
    _ ≤ (σSq k)⁻¹ * frobeniusNormSq (H k) * P_ITS :=
        mul_le_mul_of_nonneg_left hk_le
          (mul_nonneg (inv_nonneg.mpr (hσ k).le) (frobeniusNormSq_nonneg (H k)))

end ProblemFormulation

end Papers.arxiv_2206_13801
