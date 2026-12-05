module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2207_10591.ChannelModel

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# 3GPP-Inspired Compressed Sensing Feedback Scheme and High-SNR Error Floor

This module formalizes the 3GPP-inspired compressed sensing (CS) channel estimation and feedback
scheme in wideband FDD massive MIMO-OFDM systems, proving under standard Lean axioms that any
`s₀`-sparse angle-delay dictionary estimator incurs a strictly positive SNR-independent MSE floor
and zero quality scaling exponent (`α_cs = 0`) under off-grid multipath mismatch.

## Main declarations

* **Angle-delay dictionary & Kronecker vectorization**: `csChannelMatrixReconstruct`,
  `csChannelMatrixReconstruct_apply`, `csDictionary`, `vec_csChannelMatrixReconstruct`,
  `csSensingMatrix`, `csPilotSignal_eq`, `csLeastSquaresEstimate`, and
  `posDef_conjTranspose_mul_self_cs`.
* **Scalar quantization codebooks & feedback bit budget**: `csAmpCodebook`, `csPhaseCodebook`,
  `csFeedbackBits`, `csFeedbackBitsReal`, `csFeedbackDim`, positivity and monotonicity lemmas, and
  high-SNR uplink dimension convergence `tendsto_csFeedbackDim_uplinkCapacity_atTop`.
* **Sparsity & best `s₀`-term approximation residual**: `IsSparseVector`, `isSparseVector_iff`,
  `isSparseVector_iff_exists_finset`, `isSparseVector_iff_card_filter`, `csApproxResidualSq`,
  `csApproxResidualSq_eq_infDist_sq`, `exists_isSparseVector_csApproxResidualSq_eq`,
  `csApproxResidualSq_pos_of_not_mem`, `continuous_csApproxResidualSq`, and
  `integrable_csApproxResidualSq_properComplexGaussian`.
* **Universal MSE floor & zero quality scaling exponent**: `mse_csApproxResidualSq_le`,
  `integral_csApproxResidualSq_pos_of_not_range_le`, `integral_csApproxResidualSq_pos_of_lt_rank`,
  `cs_mse_floor_of_sparse_image`, `hasQualityScalingExponent_zero_of_cs`, and
  `cs_zero_qse_of_sparse_estimators`.
* **Concrete off-grid ULA steering witness**: `ulaSteeringVec`, `delaySteeringVec`,
  `dftAngleMatrix`, `dftDelayMatrix`, `dftDictionary`, `offGridPathChannel`, and
  `csApproxResidualSq_dftDictionary_offGrid_pos`.

## Source correspondence

Formalizes Section `\label{sec:CS_based}` (equations `\label{eq:H_tilde_expression}`, and
`\label{eq:cs_bits}`, together with the off-grid
mismatch error floor and quality scaling exponent `α_cs = 0`) in
`main-one-col.tex` (`arXiv:2207.10591v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal Kronecker

namespace Papers.arxiv_2207_10591

/-! ### 1. Angle-delay dictionary, Kronecker vectorization, and least-squares recovery -/

/-- Reconstructs the `M × N` space-frequency channel matrix `A * W * Bᵀ` from an angle steering
dictionary `A`, sparse coefficient matrix `W`, and delay Fourier dictionary `B`. -/
@[expose]
def csChannelMatrixReconstruct {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  A * W * Bᵀ

/-- Definitional expansion of `csChannelMatrixReconstruct`. -/
theorem csChannelMatrixReconstruct_def {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) :
    csChannelMatrixReconstruct A W B = A * W * Bᵀ := rfl

/-- Entrywise double-sum expansion of `csChannelMatrixReconstruct A W B`. -/
@[simp, grind =]
theorem csChannelMatrixReconstruct_apply {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) (m : Fin M) (n : Fin N) :
    csChannelMatrixReconstruct A W B m n =
      ∑ j : Fin G_a, ∑ i : Fin G_d, W j i * A m j * B n i := by
  simp only [csChannelMatrixReconstruct_def, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Outer-product sum representation of `csChannelMatrixReconstruct A W B`. -/
theorem csChannelMatrixReconstruct_eq_sum_outer {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) :
    csChannelMatrixReconstruct A W B =
      ∑ j : Fin G_a, ∑ i : Fin G_d, W j i • Matrix.vecMulVec (A.col j) (B.col i) := by
  ext m n
  rw [csChannelMatrixReconstruct_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
    smul_eq_mul, mul_assoc]

/-- Joint angle-delay dictionary `B ⊗ₖ A` mapping vectorized `G_a × G_d` coefficient vectors to
concatenated `ChannelIndex M N` wideband channels. -/
@[expose]
def csDictionary {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ) :
    Matrix (ChannelIndex M N) (Fin G_d × Fin G_a) ℂ :=
  B ⊗ₖ A

/-- Definitional expansion of `csDictionary`. -/
theorem csDictionary_def {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ) :
    csDictionary A B = B ⊗ₖ A := rfl

/-- Entrywise formula for `csDictionary A B`. -/
@[simp, grind =]
theorem csDictionary_apply {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ)
    (nm : ChannelIndex M N) (ij : Fin G_d × Fin G_a) :
    csDictionary A B nm ij = B nm.1 ij.1 * A nm.2 ij.2 := rfl

/-- Exact Kronecker vectorization identity `csDictionary A B *ᵥ vec W = vec (A * W * Bᵀ)`. -/
theorem vec_csChannelMatrixReconstruct {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) :
    csDictionary A B *ᵥ (Matrix.vecLinearEquiv ℂ (Fin G_a) (Fin G_d) W) =
      Matrix.vecLinearEquiv ℂ (Fin M) (Fin N) (A * W * Bᵀ) := by
  ext ⟨n, m⟩
  simp only [Matrix.mulVec, dotProduct, csDictionary_apply, Matrix.vecLinearEquiv_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Kronecker vectorization identity stated in terms of `csChannelMatrixReconstruct`. -/
theorem vec_csChannelMatrixReconstruct_eq {M N G_a G_d : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) :
    csDictionary A B *ᵥ (Matrix.vecLinearEquiv ℂ (Fin G_a) (Fin G_d) W) =
      Matrix.vecLinearEquiv ℂ (Fin M) (Fin N) (csChannelMatrixReconstruct A W B) :=
  vec_csChannelMatrixReconstruct A W B

/-- Compressed sensing matrix `Phi = Xtrᴴ * (B ⊗ₖ A)` linking angle-delay coefficients to
received downlink pilot observations. -/
@[expose]
def csSensingMatrix {M N G_a G_d β_tr : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ)
    (Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ) :
    Matrix (Fin β_tr) (Fin G_d × Fin G_a) ℂ :=
  Xtrᴴ * csDictionary A B

/-- Definitional expansion of `csSensingMatrix`. -/
theorem csSensingMatrix_def {M N G_a G_d β_tr : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ)
    (Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ) :
    csSensingMatrix A B Xtr = Xtrᴴ * csDictionary A B := rfl

/-- Received pilot signal equation `ofdmPilotSignal Xtr (csDictionary A B *ᵥ w) z =
csSensingMatrix A B Xtr *ᵥ w + z` in the angle-delay basis. -/
theorem csPilotSignal_eq {M N G_a G_d β_tr : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ)
    (Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ)
    (w : Fin G_d × Fin G_a → ℂ) (z : Fin β_tr → ℂ) :
    ofdmPilotSignal Xtr (csDictionary A B *ᵥ w) z =
      csSensingMatrix A B Xtr *ᵥ w + z := by
  rw [ofdmPilotSignal_def, csSensingMatrix_def, Matrix.mulVec_mulVec]

/-- Matrix-coefficient version of `csPilotSignal_eq` using `csChannelMatrixReconstruct`. -/
theorem csPilotSignal_vec_eq {M N G_a G_d β_tr : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (W : Matrix (Fin G_a) (Fin G_d) ℂ)
    (B : Matrix (Fin N) (Fin G_d) ℂ) (Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ)
    (z : Fin β_tr → ℂ) :
    ofdmPilotSignal Xtr
        (Matrix.vecLinearEquiv ℂ (Fin M) (Fin N) (csChannelMatrixReconstruct A W B)) z =
      csSensingMatrix A B Xtr *ᵥ (Matrix.vecLinearEquiv ℂ (Fin G_a) (Fin G_d) W) + z := by
  rw [← vec_csChannelMatrixReconstruct_eq A W B, csPilotSignal_eq]

/-- Conjugating the row-vector measurement `star (csDictionary A B *ᵥ w) ᵥ* Xtr + z` yields
`csSensingMatrix A B Xtr *ᵥ w + star z`. -/
theorem star_vecMul_csDictionary_add_eq {M N G_a G_d β_tr : ℕ}
    (A : Matrix (Fin M) (Fin G_a) ℂ) (B : Matrix (Fin N) (Fin G_d) ℂ)
    (Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ)
    (w : Fin G_d × Fin G_a → ℂ) (z : Fin β_tr → ℂ) :
    star (star (csDictionary A B *ᵥ w) ᵥ* Xtr + z) =
      csSensingMatrix A B Xtr *ᵥ w + star z := by
  rw [star_vecMul_add_eq_ofdmPilotSignal, csPilotSignal_eq]

/-- Least-squares coefficient estimator `(Phiᴴ * Phi)⁻¹ * Phiᴴ *ᵥ ytr`. -/
@[expose]
def csLeastSquaresEstimate {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (Phi : Matrix m κ ℂ) (ytr : m → ℂ) : κ → ℂ :=
  ((Phiᴴ * Phi)⁻¹ * Phiᴴ) *ᵥ ytr

/-- Definitional expansion of `csLeastSquaresEstimate`. -/
theorem csLeastSquaresEstimate_def {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (Phi : Matrix m κ ℂ) (ytr : m → ℂ) :
    csLeastSquaresEstimate Phi ytr = ((Phiᴴ * Phi)⁻¹ * Phiᴴ) *ᵥ ytr := rfl

/-- Factored application form `(Phiᴴ * Phi)⁻¹ *ᵥ (Phiᴴ *ᵥ ytr)` of `csLeastSquaresEstimate`. -/
theorem csLeastSquaresEstimate_apply {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (Phi : Matrix m κ ℂ) (ytr : m → ℂ) :
    csLeastSquaresEstimate Phi ytr = (Phiᴴ * Phi)⁻¹ *ᵥ (Phiᴴ *ᵥ ytr) :=
  (Matrix.mulVec_mulVec ytr (Phiᴴ * Phi)⁻¹ Phiᴴ).symm

private lemma star_dotProduct_self_re_cs {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : ι, Complex.normSq (x i) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A complex matrix `Phi` has full column rank (`Phi.rank = Fintype.card κ`) if and only if its
Gram matrix `Phiᴴ * Phi` is positive definite. -/
theorem posDef_conjTranspose_mul_self_iff_rank_eq {m κ : Type*} [Fintype m] [Fintype κ]
    (Phi : Matrix m κ ℂ) :
    (Phiᴴ * Phi).PosDef ↔ Phi.rank = Fintype.card κ := by
  classical
  rw [Matrix.rank_eq_card_iff_mulVec_injective Phi, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x y hxy ↦ ?_, fun hinj ↦ ⟨Matrix.isHermitian_conjTranspose_mul_self Phi,
      fun x hx ↦ ?_⟩⟩
  · by_contra hne
    have hlt := hpos (sub_ne_zero.mpr hne)
    have hzero : (Phiᴴ * Phi) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
    rw [hzero, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
  · have hPhix : Phi *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (h0.trans (Matrix.mulVec_zero Phi).symm))
    have hre :
        (star x ⬝ᵥ (Phiᴴ * Phi) *ᵥ x).re = ∑ i : m, Complex.normSq ((Phi *ᵥ x) i) := by
      have h1 : star x ⬝ᵥ (Phiᴴ * Phi) *ᵥ x = star (Phi *ᵥ x) ⬝ᵥ (Phi *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [h1, star_dotProduct_self_re_cs]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPhix
    refine Complex.pos_iff.mpr ⟨?_,
      (Matrix.isHermitian_conjTranspose_mul_self Phi).im_star_dotProduct_mulVec_self x |>.symm⟩
    rw [hre]
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg ((Phi *ᵥ x) i))
        (Finset.mem_univ i₀))

/-- When the compressed sensing matrix `Phi : Matrix (Fin β_tr) (Fin G_d × Fin G_a) ℂ` has full
column rank `G_a * G_d`, the normal matrix `Phiᴴ * Phi` is positive definite (hence invertible).
-/
theorem posDef_conjTranspose_mul_self_cs {G_a G_d β_tr : ℕ}
    (Phi : Matrix (Fin β_tr) (Fin G_d × Fin G_a) ℂ) (hrank : Phi.rank = G_a * G_d) :
    (Phiᴴ * Phi).PosDef :=
  (posDef_conjTranspose_mul_self_iff_rank_eq Phi).mpr
    (by simpa [Fintype.card_prod, Nat.mul_comm] using hrank)

private lemma mul_le_of_rank_eq_cs {G_a G_d β_tr : ℕ}
    (Phi : Matrix (Fin β_tr) (Fin G_d × Fin G_a) ℂ) (hrank : Phi.rank = G_a * G_d) :
    G_a * G_d ≤ β_tr := by
  simpa [hrank] using Phi.rank_le_card_height

/-- Exact noiseless recovery of `w` by `csLeastSquaresEstimate` when `(Phiᴴ * Phi).PosDef`. -/
theorem csLeastSquaresEstimate_mulVec {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    {Phi : Matrix m κ ℂ} (hPos : (Phiᴴ * Phi).PosDef) (w : κ → ℂ) :
    csLeastSquaresEstimate Phi (Phi *ᵥ w) = w := by
  have hdet : IsUnit (Phiᴴ * Phi).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  rw [csLeastSquaresEstimate_apply, Matrix.mulVec_mulVec w Phiᴴ Phi,
    Matrix.mulVec_mulVec w (Phiᴴ * Phi)⁻¹ (Phiᴴ * Phi),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- When `A`, `B`, and `Xtrᴴ` have full column rank (`A.rank = G_a`, `B.rank = G_d`, and
`Xtr.rank = M * N`), the sensing matrix `csSensingMatrix A B Xtr` has rank `G_a * G_d` and
positive-definite normal matrix. -/
theorem rank_csSensingMatrix_of_fullRank {M N G_a G_d β_tr : ℕ}
    {A : Matrix (Fin M) (Fin G_a) ℂ} (hA : A.rank = G_a)
    {B : Matrix (Fin N) (Fin G_d) ℂ} (hB : B.rank = G_d)
    {Xtr : Matrix (ChannelIndex M N) (Fin β_tr) ℂ} (hX : Xtr.rank = M * N) :
    (csSensingMatrix A B Xtr).rank = G_a * G_d ∧
      ((csSensingMatrix A B Xtr)ᴴ * csSensingMatrix A B Xtr).PosDef := by
  have hXconj : Xtrᴴ.rank = Fintype.card (ChannelIndex M N) := by
    rw [Matrix.rank_conjTranspose, hX, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm]
  have hrank : (csSensingMatrix A B Xtr).rank = G_a * G_d := by
    rw [csSensingMatrix_def,
      Matrix.rank_mul_eq_right_of_rank_eq_card Xtrᴴ (csDictionary A B) hXconj,
      csDictionary_def, Matrix.rank_kronecker, hB, hA, Nat.mul_comm]
  exact ⟨hrank, posDef_conjTranspose_mul_self_cs (csSensingMatrix A B Xtr) hrank⟩

/-! ### 2. Scalar quantization codebooks and feedback bit budget -/

/-- Uniform `b`-bit normalized amplitude quantization codebook `Q_amp` on `(0, 1]`. -/
@[expose]
def csAmpCodebook (b : ℕ) (l : Fin (2 ^ b)) : ℝ :=
  (2 : ℝ) ^ (-(b : ℤ)) * ((l : ℕ) + 1 : ℝ)

/-- Definitional expansion of `csAmpCodebook`. -/
theorem csAmpCodebook_def (b : ℕ) (l : Fin (2 ^ b)) :
    csAmpCodebook b l = (2 : ℝ) ^ (-(b : ℤ)) * ((l : ℕ) + 1 : ℝ) := rfl

/-- Uniform `b`-bit phase quantization codebook `Q_phase` on `(0, 2π]`. -/
@[expose]
def csPhaseCodebook (b : ℕ) (l : Fin (2 ^ b)) : ℝ :=
  2 * Real.pi * (2 : ℝ) ^ (-(b : ℤ)) * ((l : ℕ) + 1 : ℝ)

/-- Definitional expansion of `csPhaseCodebook`. -/
theorem csPhaseCodebook_def (b : ℕ) (l : Fin (2 ^ b)) :
    csPhaseCodebook b l = 2 * Real.pi * (2 : ℝ) ^ (-(b : ℤ)) * ((l : ℕ) + 1 : ℝ) := rfl

/-- Relation `csPhaseCodebook b l = 2 * π * csAmpCodebook b l`. -/
theorem csPhaseCodebook_eq_two_pi_mul (b : ℕ) (l : Fin (2 ^ b)) :
    csPhaseCodebook b l = 2 * Real.pi * csAmpCodebook b l := by
  rw [csPhaseCodebook_def, csAmpCodebook_def]; ring

/-- Every amplitude codebook point is strictly positive. -/
theorem csAmpCodebook_pos (b : ℕ) (l : Fin (2 ^ b)) : 0 < csAmpCodebook b l := by
  rw [csAmpCodebook_def]; positivity

/-- Every amplitude codebook point is at most `1`. -/
theorem csAmpCodebook_le_one (b : ℕ) (l : Fin (2 ^ b)) : csAmpCodebook b l ≤ 1 := by
  rw [csAmpCodebook_def]
  have hcast : ((l : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (b : ℤ) := by exact_mod_cast l.isLt
  calc
    (2 : ℝ) ^ (-(b : ℤ)) * ((l : ℕ) + 1 : ℝ)
        ≤ (2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ (b : ℤ) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = 1 := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]

/-- Every amplitude codebook point lies in `Set.Ioc 0 1`. -/
theorem csAmpCodebook_mem_Ioc (b : ℕ) (l : Fin (2 ^ b)) : csAmpCodebook b l ∈ Set.Ioc 0 1 :=
  ⟨csAmpCodebook_pos b l, csAmpCodebook_le_one b l⟩

/-- `csAmpCodebook b` is strictly increasing in the quantization index. -/
theorem csAmpCodebook_strictMono (b : ℕ) : StrictMono (csAmpCodebook b) := fun l₁ l₂ hl ↦
  mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hl) (by positivity)

/-- `csAmpCodebook b` is injective, so the amplitude codebook has cardinality `2 ^ b`. -/
theorem csAmpCodebook_injective (b : ℕ) : Function.Injective (csAmpCodebook b) :=
  (csAmpCodebook_strictMono b).injective

/-- Cardinality of the image of `csAmpCodebook b` equals `2 ^ b`. -/
@[simp]
theorem card_image_csAmpCodebook (b : ℕ) : (Finset.univ.image (csAmpCodebook b)).card = 2 ^ b := by
  rw [Finset.card_image_of_injective _ (csAmpCodebook_injective b), Finset.card_fin]

/-- Every phase codebook point is strictly positive. -/
theorem csPhaseCodebook_pos (b : ℕ) (l : Fin (2 ^ b)) : 0 < csPhaseCodebook b l := by
  rw [csPhaseCodebook_eq_two_pi_mul]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (csAmpCodebook_pos b l)

/-- Every phase codebook point is at most `2π`. -/
theorem csPhaseCodebook_le_two_pi (b : ℕ) (l : Fin (2 ^ b)) :
    csPhaseCodebook b l ≤ 2 * Real.pi := by
  rw [csPhaseCodebook_eq_two_pi_mul]
  simpa using mul_le_mul_of_nonneg_left (csAmpCodebook_le_one b l) (by positivity)

/-- Every phase codebook point lies in `Set.Ioc 0 (2 * Real.pi)`. -/
theorem csPhaseCodebook_mem_Ioc (b : ℕ) (l : Fin (2 ^ b)) :
    csPhaseCodebook b l ∈ Set.Ioc 0 (2 * Real.pi) :=
  ⟨csPhaseCodebook_pos b l, csPhaseCodebook_le_two_pi b l⟩

/-- `csPhaseCodebook b` is strictly increasing in the quantization index. -/
theorem csPhaseCodebook_strictMono (b : ℕ) : StrictMono (csPhaseCodebook b) := fun l₁ l₂ hl ↦ by
  simp only [csPhaseCodebook_eq_two_pi_mul]
  exact mul_lt_mul_of_pos_left (csAmpCodebook_strictMono b hl) (by positivity)

/-- `csPhaseCodebook b` is injective, so the phase codebook has cardinality `2 ^ b`. -/
theorem csPhaseCodebook_injective (b : ℕ) : Function.Injective (csPhaseCodebook b) :=
  (csPhaseCodebook_strictMono b).injective

/-- Cardinality of the image of `csPhaseCodebook b` equals `2 ^ b`. -/
@[simp]
theorem card_image_csPhaseCodebook (b : ℕ) :
    (Finset.univ.image (csPhaseCodebook b)).card = 2 ^ b := by
  rw [Finset.card_image_of_injective _ (csPhaseCodebook_injective b), Finset.card_fin]

/-- Total uplink feedback bit count `B_cs = 2 * b * (s₀ - 1) + ⌈log₂ s₀⌉ + s₀ * ⌈log₂(G_a * G_d)⌉`
for quantizing `s₀` sparse angle-delay dictionary coefficients (`0 < s₀`; see
`csFeedbackBitsReal_eq_of_pos`) with `b`-bit amplitude and phase codebooks. -/
@[expose]
def csFeedbackBits (b s₀ G_a G_d : ℕ) : ℕ :=
  2 * b * (s₀ - 1) + Nat.clog 2 s₀ + s₀ * Nat.clog 2 (G_a * G_d)

/-- Definitional expansion of `csFeedbackBits`. -/
theorem csFeedbackBits_def (b s₀ G_a G_d : ℕ) : csFeedbackBits b s₀ G_a G_d =
    2 * b * (s₀ - 1) + Nat.clog 2 s₀ + s₀ * Nat.clog 2 (G_a * G_d) := rfl

/-- Real-valued feedback bit count `csFeedbackBitsReal b s₀ G_a G_d`. -/
@[expose]
def csFeedbackBitsReal (b s₀ G_a G_d : ℕ) : ℝ := (csFeedbackBits b s₀ G_a G_d : ℝ)

/-- Definitional expansion of `csFeedbackBitsReal`. -/
theorem csFeedbackBitsReal_def (b s₀ G_a G_d : ℕ) :
    csFeedbackBitsReal b s₀ G_a G_d = (csFeedbackBits b s₀ G_a G_d : ℝ) := rfl

/-- Expanded real-valued expression for `csFeedbackBitsReal`. -/
theorem csFeedbackBitsReal_eq (b s₀ G_a G_d : ℕ) :
    csFeedbackBitsReal b s₀ G_a G_d =
      2 * (b : ℝ) * ((s₀ - 1 : ℕ) : ℝ) + (Nat.clog 2 s₀ : ℝ) +
        (s₀ : ℝ) * (Nat.clog 2 (G_a * G_d) : ℝ) := by
  rw [csFeedbackBitsReal_def, csFeedbackBits_def]; push_cast; ring

/-- Expanded real-valued expression for `csFeedbackBitsReal` when `0 < s₀`. -/
theorem csFeedbackBitsReal_eq_of_pos {s₀ : ℕ} (hs₀ : 0 < s₀) (b G_a G_d : ℕ) :
    csFeedbackBitsReal b s₀ G_a G_d =
      2 * (b : ℝ) * ((s₀ : ℝ) - 1) + (Nat.clog 2 s₀ : ℝ) +
        (s₀ : ℝ) * (Nat.clog 2 (G_a * G_d) : ℝ) := by
  rw [csFeedbackBitsReal_eq, Nat.cast_pred hs₀]

/-- Uplink feedback channel-use dimension `β_fb = B_cs / C_ul` required by the CS-based feedback
scheme over an uplink channel of capacity `C_ul`. -/
@[expose]
def csFeedbackDim (b s₀ G_a G_d : ℕ) (C_ul : ℝ) : ℝ :=
  (csFeedbackBits b s₀ G_a G_d : ℝ) / C_ul

/-- Definitional expansion of `csFeedbackDim`. -/
theorem csFeedbackDim_def (b s₀ G_a G_d : ℕ) (C_ul : ℝ) :
    csFeedbackDim b s₀ G_a G_d C_ul = (csFeedbackBits b s₀ G_a G_d : ℝ) / C_ul := rfl

/-- Relation `csFeedbackDim b s₀ G_a G_d C_ul = csFeedbackBitsReal b s₀ G_a G_d / C_ul`. -/
theorem csFeedbackDim_eq_real_div (b s₀ G_a G_d : ℕ) (C_ul : ℝ) :
    csFeedbackDim b s₀ G_a G_d C_ul = csFeedbackBitsReal b s₀ G_a G_d / C_ul := rfl

/-- Strict positivity of `csFeedbackBits` whenever `1 < s₀`. -/
theorem csFeedbackBits_pos_of_one_lt_sparsity {s₀ : ℕ} (hs₀ : 1 < s₀) (b G_a G_d : ℕ) :
    0 < csFeedbackBits b s₀ G_a G_d := by
  have hclog : 0 < Nat.clog 2 s₀ := Nat.clog_pos (by norm_num) hs₀
  rw [csFeedbackBits_def]; omega

/-- Strict positivity of `csFeedbackBits` whenever `0 < s₀` and `1 < G_a * G_d`. -/
theorem csFeedbackBits_pos_of_one_lt_grid {s₀ G_a G_d : ℕ} (hs₀ : 0 < s₀) (hG : 1 < G_a * G_d)
    (b : ℕ) : 0 < csFeedbackBits b s₀ G_a G_d := by
  have hprod : 0 < s₀ * Nat.clog 2 (G_a * G_d) :=
    Nat.mul_pos hs₀ (Nat.clog_pos (by norm_num) hG)
  rw [csFeedbackBits_def]; omega

/-- Strict positivity of `csFeedbackDim` whenever `1 < s₀` and `0 < C_ul`. -/
theorem csFeedbackDim_pos_of_one_lt_sparsity {s₀ : ℕ} (hs₀ : 1 < s₀) (b G_a G_d : ℕ)
    {C_ul : ℝ} (hC : 0 < C_ul) : 0 < csFeedbackDim b s₀ G_a G_d C_ul :=
  div_pos (Nat.cast_pos.mpr (csFeedbackBits_pos_of_one_lt_sparsity hs₀ b G_a G_d)) hC

/-- Strict positivity of `csFeedbackDim` whenever `0 < s₀`, `1 < G_a * G_d`, and `0 < C_ul`. -/
theorem csFeedbackDim_pos_of_one_lt_grid {s₀ G_a G_d : ℕ} (hs₀ : 0 < s₀) (hG : 1 < G_a * G_d)
    (b : ℕ) {C_ul : ℝ} (hC : 0 < C_ul) : 0 < csFeedbackDim b s₀ G_a G_d C_ul :=
  div_pos (Nat.cast_pos.mpr (csFeedbackBits_pos_of_one_lt_grid hs₀ hG b)) hC

/-- Monotonicity of `csFeedbackBits` in the quantization bit depth `b`. -/
theorem csFeedbackBits_mono_bits {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (s₀ G_a G_d : ℕ) :
    csFeedbackBits b₁ s₀ G_a G_d ≤ csFeedbackBits b₂ s₀ G_a G_d := by
  simp only [csFeedbackBits_def]; gcongr

/-- Monotonicity of `csFeedbackBits` in the sparsity level `s₀`. -/
theorem csFeedbackBits_mono_sparsity (b : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (G_a G_d : ℕ) :
    csFeedbackBits b s₁ G_a G_d ≤ csFeedbackBits b s₂ G_a G_d := by
  simp only [csFeedbackBits_def]
  have h1 : s₁ - 1 ≤ s₂ - 1 := Nat.sub_le_sub_right hs 1
  have h2 : Nat.clog 2 s₁ ≤ Nat.clog 2 s₂ := Nat.clog_mono_right 2 hs
  gcongr

/-- Monotonicity of `csFeedbackBits` in the dictionary grid dimensions `(G_a, G_d)`. -/
theorem csFeedbackBits_mono_grid (b s₀ : ℕ) {G_a₁ G_a₂ G_d₁ G_d₂ : ℕ}
    (ha : G_a₁ ≤ G_a₂) (hd : G_d₁ ≤ G_d₂) :
    csFeedbackBits b s₀ G_a₁ G_d₁ ≤ csFeedbackBits b s₀ G_a₂ G_d₂ := by
  simp only [csFeedbackBits_def]
  have hclog : Nat.clog 2 (G_a₁ * G_d₁) ≤ Nat.clog 2 (G_a₂ * G_d₂) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul ha hd)
  gcongr

/-- Monotonicity of `csFeedbackDim` in `(b, s₀, G_a, G_d)` for positive uplink capacity `C_ul`. -/
theorem csFeedbackDim_mono {b₁ b₂ s₁ s₂ G_a₁ G_a₂ G_d₁ G_d₂ : ℕ}
    (hb : b₁ ≤ b₂) (hs : s₁ ≤ s₂) (ha : G_a₁ ≤ G_a₂) (hd : G_d₁ ≤ G_d₂)
    {C_ul : ℝ} (hC : 0 < C_ul) :
    csFeedbackDim b₁ s₁ G_a₁ G_d₁ C_ul ≤ csFeedbackDim b₂ s₂ G_a₂ G_d₂ C_ul :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((csFeedbackBits_mono_bits hb s₁ G_a₁ G_d₁).trans
      ((csFeedbackBits_mono_sparsity b₂ hs G_a₁ G_d₁).trans
        (csFeedbackBits_mono_grid b₂ s₂ ha hd)))) hC.le

/-- Over the MIMO-MAC uplink capacity `uplinkCapacity M κ snrDL`, the required feedback dimension
`csFeedbackDim b s₀ G_a G_d (uplinkCapacity M κ snrDL)` vanishes as `snrDL → ∞`. -/
theorem tendsto_csFeedbackDim_uplinkCapacity_atTop (b s₀ G_a G_d : ℕ) {M : ℕ} (hM : 0 < M)
    {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun snrDL ↦ csFeedbackDim b s₀ G_a G_d (uplinkCapacity M κ snrDL))
      Filter.atTop (nhds 0) := by
  simp_rw [csFeedbackDim_def]
  exact tendsto_const_nhds.div_atTop (tendsto_uplinkCapacity_atTop hM hκ)

/-! ### 3. Sparsity and best `s₀`-term dictionary approximation residual -/

/-- A coefficient vector `w : ι → ℂ` is `s₀`-sparse if its support `{i | w i ≠ 0}` has
cardinality at most `s₀`. -/
@[expose]
def IsSparseVector {ι : Type*} (s₀ : ℕ) (w : ι → ℂ) : Prop :=
  { i | w i ≠ 0 }.ncard ≤ s₀

/-- Definitional expansion of `IsSparseVector`. -/
theorem isSparseVector_def {ι : Type*} (s₀ : ℕ) (w : ι → ℂ) :
    IsSparseVector s₀ w ↔ { i | w i ≠ 0 }.ncard ≤ s₀ := Iff.rfl

/-- Characterization of `IsSparseVector` by support cardinality. -/
theorem isSparseVector_iff {ι : Type*} (s₀ : ℕ) (w : ι → ℂ) :
    IsSparseVector s₀ w ↔ { i | w i ≠ 0 }.ncard ≤ s₀ := Iff.rfl

/-- Equivalence between `IsSparseVector s₀ w` and existence of a supporting `Finset` of cardinality
at most `s₀` on any finite index type `ι`. -/
theorem isSparseVector_iff_exists_finset {ι : Type*} [Finite ι] (s₀ : ℕ) (w : ι → ℂ) :
    IsSparseVector s₀ w ↔ ∃ S : Finset ι, S.card ≤ s₀ ∧ ∀ i ∉ S, w i = 0 := by
  rw [isSparseVector_iff]
  refine ⟨fun h ↦ ?_, fun ⟨S, hcard, hzero⟩ ↦ ?_⟩
  · have hfin : { i : ι | w i ≠ 0 }.Finite := Set.toFinite _
    refine ⟨hfin.toFinset, by simpa [Set.ncard_eq_toFinset_card _ hfin] using h, fun i hi ↦ ?_⟩
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr hne)
  · have hsub : { i : ι | w i ≠ 0 } ⊆ (S : Set ι) := fun i hi ↦ by
      by_contra hmem
      exact hi (hzero i hmem)
    exact (Set.ncard_le_ncard hsub S.finite_toSet).trans_eq (Set.ncard_coe_finset S) |>.trans hcard

/-- Equivalence between `IsSparseVector s₀ w` and filtered `Finset.univ` support cardinality on a
`Fintype`. -/
theorem isSparseVector_iff_card_filter {ι : Type*} [Fintype ι] (s₀ : ℕ) (w : ι → ℂ)
    [DecidablePred fun i : ι ↦ w i ≠ 0] :
    IsSparseVector s₀ w ↔ (Finset.univ.filter fun i ↦ w i ≠ 0).card ≤ s₀ := by
  have hset : ((Finset.univ.filter fun i : ι ↦ w i ≠ 0) : Set ι) = { i : ι | w i ≠ 0 } := by
    ext i; simp
  rw [isSparseVector_iff, ← hset, Set.ncard_coe_finset]

/-- The zero vector is `s₀`-sparse for every `s₀`. -/
@[simp]
theorem isSparseVector_zero {ι : Type*} (s₀ : ℕ) : IsSparseVector s₀ (0 : ι → ℂ) := by
  simp [IsSparseVector]

/-- Monotonicity of `IsSparseVector` in the sparsity bound `s₀`. -/
theorem isSparseVector_mono {ι : Type*} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {w : ι → ℂ}
    (hw : IsSparseVector s₁ w) : IsSparseVector s₂ w :=
  hw.trans hs

/-- Scalar multiplication preserves `s₀`-sparsity. -/
theorem isSparseVector_smul {ι : Type*} {s₀ : ℕ} (c : ℂ) {w : ι → ℂ}
    (hw : IsSparseVector s₀ w) : IsSparseVector s₀ (c • w) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have heq : { i : ι | (c • w) i ≠ 0 } = { i : ι | w i ≠ 0 } := Set.ext fun i ↦ by simp [hc]
    rwa [IsSparseVector, heq]

/-- A single-entry vector `Pi.single i c` is `s₀`-sparse whenever `0 < s₀`. -/
theorem isSparseVector_single {ι : Type*} [DecidableEq ι] {s₀ : ℕ} (hs₀ : 0 < s₀)
    (i : ι) (c : ℂ) : IsSparseVector s₀ (Pi.single (M := fun _ : ι ↦ ℂ) i c) := by
  have hsub : { j : ι | Pi.single (M := fun _ : ι ↦ ℂ) i c j ≠ 0 } ⊆ ({i} : Set ι) :=
    fun j hj ↦ by
      by_contra hne
      exact hj (Pi.single_eq_of_ne (M := fun _ : ι ↦ ℂ) hne c)
  exact ((Set.ncard_le_ncard hsub (Set.finite_singleton i)).trans_eq
    (Set.ncard_singleton i)).trans hs₀

/-- Best `s₀`-term squared Euclidean approximation error of `h : ChannelIndex M N → ℂ` in the
dictionary `D : Matrix (ChannelIndex M N) κ ℂ`. -/
@[expose]
def csApproxResidualSq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) : ℝ :=
  sInf { e : ℝ | ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ e = ∑ nm, ‖h nm - (D *ᵥ w) nm‖ ^ 2 }

/-- Definitional expansion of `csApproxResidualSq`. -/
theorem csApproxResidualSq_def {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    csApproxResidualSq D s₀ h =
      sInf { e : ℝ | ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ e = ∑ nm, ‖h nm - (D *ᵥ w) nm‖ ^ 2 } :=
  rfl

/-- Nonnegativity of `csApproxResidualSq D s₀ h`. -/
theorem csApproxResidualSq_nonneg {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    0 ≤ csApproxResidualSq D s₀ h :=
  Real.sInf_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Any `s₀`-sparse dictionary approximation `D *ᵥ w` has squared error at least
`csApproxResidualSq D s₀ h`. -/
theorem csApproxResidualSq_le {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ} {w : κ → ℂ} (hw : IsSparseVector s₀ w)
    (h : ChannelIndex M N → ℂ) :
    csApproxResidualSq D s₀ h ≤ ∑ nm, ‖h nm - (D *ᵥ w) nm‖ ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, he⟩ ↦ he ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ ⟨w, hw, rfl⟩

/-- Any vector `h_hat` in the `s₀`-sparse dictionary image `{D *ᵥ w | IsSparseVector s₀ w}`
satisfies `csApproxResidualSq D s₀ h ≤ ∑ nm, ‖h nm - h_hat nm‖ ^ 2`. -/
theorem csApproxResidualSq_le_of_mem_image {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ} {h h_hat : ChannelIndex M N → ℂ}
    (hmem : ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat) :
    csApproxResidualSq D s₀ h ≤ ∑ nm, ‖h nm - h_hat nm‖ ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := hmem
  exact csApproxResidualSq_le D hw h

/-- Upper bound `csApproxResidualSq D s₀ h ≤ ∑ nm, ‖h nm‖ ^ 2` obtained from `w = 0`. -/
theorem csApproxResidualSq_le_normSq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    csApproxResidualSq D s₀ h ≤ ∑ nm, ‖h nm‖ ^ 2 := by
  simpa using csApproxResidualSq_le D (isSparseVector_zero (ι := κ) s₀) h

/-- Subspace of `ChannelIndex M N → ℂ` spanned by the columns of `D` indexed by `S : Finset κ`. -/
@[expose]
def csSparseSubspace {M N : ℕ} {κ : Type*} (D : Matrix (ChannelIndex M N) κ ℂ)
    (S : Finset κ) : Submodule ℂ (ChannelIndex M N → ℂ) :=
  Submodule.span ℂ ((fun j ↦ D.col j) '' (S : Set κ))

/-- Definitional expansion of `csSparseSubspace`. -/
theorem csSparseSubspace_def {M N : ℕ} {κ : Type*} (D : Matrix (ChannelIndex M N) κ ℂ)
    (S : Finset κ) :
    csSparseSubspace D S = Submodule.span ℂ ((fun j ↦ D.col j) '' (S : Set κ)) := rfl

private lemma csSparseSubspace_eq_span_range {M N : ℕ} {κ : Type*}
    (D : Matrix (ChannelIndex M N) κ ℂ) (S : Finset κ) :
    csSparseSubspace D S = Submodule.span ℂ (Set.range fun j : ↥S ↦ D.col j.1) := by
  rw [csSparseSubspace_def]; congr 1; ext v; simp

/-- Membership in `csSparseSubspace D S` is equivalent to `v = D *ᵥ w` for some `w` supported
on `S`. -/
theorem mem_csSparseSubspace_iff {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (S : Finset κ) (v : ChannelIndex M N → ℂ) :
    v ∈ csSparseSubspace D S ↔ ∃ w : κ → ℂ, (∀ j ∉ S, w j = 0) ∧ D *ᵥ w = v := by
  classical
  rw [csSparseSubspace_eq_span_range, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨w, hw, hDw⟩ ↦ ⟨fun j ↦ w j.1, ?_⟩⟩
  · refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0,
      fun j hj ↦ by dsimp only; split_ifs; rfl, ?_⟩
    rw [← hc]
    ext nm
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, mul_comm (D nm _)]
    have hsub :
        (∑ x : κ, (if hj : x ∈ S then c ⟨x, hj⟩ else 0) * D nm x) =
          ∑ x ∈ S, (if hj : x ∈ S then c ⟨x, hj⟩ else 0) * D nm x :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]).symm
    rw [hsub, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  · rw [← hDw]
    ext nm
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, mul_comm _ (D nm _)]
    rw [Finset.sum_coe_sort S (fun x ↦ D nm x * w x)]
    exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hw j hj]

/-- Dimension of `csSparseSubspace D S` is at most `S.card`. -/
theorem finrank_csSparseSubspace_le {M N : ℕ} {κ : Type*}
    (D : Matrix (ChannelIndex M N) κ ℂ) (S : Finset κ) :
    Module.finrank ℂ (csSparseSubspace D S) ≤ S.card := by
  classical
  have himg : ((fun j ↦ D.col j) '' (S : Set κ)) =
      ((S.image D.col : Finset (ChannelIndex M N → ℂ)) : Set (ChannelIndex M N → ℂ)) := by
    ext v; simp
  rw [csSparseSubspace_def, himg]
  exact (finrank_span_finset_le_card (S.image D.col)).trans Finset.card_image_le

/-- Characterization of the `s₀`-sparse dictionary image as the union of `csSparseSubspace D S`
over all `S : Finset κ` with `S.card ≤ s₀`. -/
theorem mem_csSparseImage_iff_exists_finset {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (v : ChannelIndex M N → ℂ) :
    (∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = v) ↔
      ∃ S : Finset κ, S.card ≤ s₀ ∧ v ∈ csSparseSubspace D S := by
  refine ⟨fun ⟨w, hw, hDw⟩ ↦ ?_, fun ⟨S, hcard, hv⟩ ↦ ?_⟩
  · obtain ⟨S, hcard, hzero⟩ := (isSparseVector_iff_exists_finset s₀ w).mp hw
    exact ⟨S, hcard, (mem_csSparseSubspace_iff D S v).mpr ⟨w, hzero, hDw⟩⟩
  · obtain ⟨w, hzero, hDw⟩ := (mem_csSparseSubspace_iff D S v).mp hv
    exact ⟨w, (isSparseVector_iff_exists_finset s₀ w).mpr ⟨S, hcard, hzero⟩, hDw⟩

/-- Continuous linear equivalence identifying `ChannelIndex M N → ℂ` with the Euclidean space
`EuclideanSpace ℂ (ChannelIndex M N)`. -/
@[expose]
def csToEuclidean (M N : ℕ) :
    (ChannelIndex M N → ℂ) ≃L[ℂ] EuclideanSpace ℂ (ChannelIndex M N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 v
      invFun := fun x ↦ x.ofLp
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_sq_csToEuclidean {M N : ℕ} (v : ChannelIndex M N → ℂ) :
    ‖csToEuclidean M N v‖ ^ 2 = ∑ nm : ChannelIndex M N, ‖v nm‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Closed union of `s₀`-column subspaces of `D` in `EuclideanSpace ℂ (ChannelIndex M N)`. -/
@[expose]
def csSparseEuclideanUnion {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) :
    Set (EuclideanSpace ℂ (ChannelIndex M N)) :=
  ⋃ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card ≤ s₀),
    ((csSparseSubspace D S).map (csToEuclidean M N).toLinearMap :
      Set (EuclideanSpace ℂ (ChannelIndex M N)))

private lemma mem_csSparseEuclideanUnion_iff {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (u : EuclideanSpace ℂ (ChannelIndex M N)) :
    u ∈ csSparseEuclideanUnion D s₀ ↔
      ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ csToEuclidean M N (D *ᵥ w) = u := by
  simp only [csSparseEuclideanUnion, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨S, hcard, v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (mem_csSparseImage_iff_exists_finset D s₀ v).mpr ⟨S, hcard, hv⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨S, hcard, hv⟩ := (mem_csSparseImage_iff_exists_finset D s₀ (D *ᵥ w)).mp ⟨w, hw, rfl⟩
    exact ⟨S, hcard, D *ᵥ w, hv, rfl⟩

private lemma csSparseEuclideanUnion_nonempty {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) :
    (csSparseEuclideanUnion D s₀).Nonempty :=
  ⟨0, (mem_csSparseEuclideanUnion_iff D s₀ 0).mpr ⟨0, isSparseVector_zero s₀, by simp⟩⟩

private lemma isClosed_csSparseEuclideanUnion {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) :
    IsClosed (csSparseEuclideanUnion D s₀) :=
  (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ Submodule.isClosed_of_finiteDimensional _

private lemma exists_csSparseEuclideanUnion_dist_eq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    ∃ w : κ → ℂ, IsSparseVector s₀ w ∧
      Metric.infDist (csToEuclidean M N h) (csSparseEuclideanUnion D s₀) ^ 2 =
        ∑ nm, ‖h nm - (D *ᵥ w) nm‖ ^ 2 := by
  obtain ⟨u, hu_cl, hdu⟩ := Metric.exists_mem_closure_infDist_eq_dist
    (csSparseEuclideanUnion_nonempty D s₀) (csToEuclidean M N h)
  rw [(isClosed_csSparseEuclideanUnion D s₀).closure_eq] at hu_cl
  obtain ⟨w, hw, rfl⟩ := (mem_csSparseEuclideanUnion_iff D s₀ u).mp hu_cl
  refine ⟨w, hw, ?_⟩
  rw [hdu, dist_eq_norm, ← map_sub, norm_sq_csToEuclidean]
  simp only [Pi.sub_apply]

/-- Exact squared Euclidean distance characterization: `csApproxResidualSq D s₀ h` equals the
squared distance from `csToEuclidean M N h` to `csSparseEuclideanUnion D s₀`. -/
theorem csApproxResidualSq_eq_infDist_sq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    csApproxResidualSq D s₀ h =
      (Metric.infDist (csToEuclidean M N h) (csSparseEuclideanUnion D s₀)) ^ 2 := by
  apply le_antisymm
  · obtain ⟨w, hw, hnorm_eq⟩ := exists_csSparseEuclideanUnion_dist_eq D s₀ h
    exact hnorm_eq ▸ csApproxResidualSq_le D hw h
  · refine le_csInf ⟨∑ nm, ‖h nm‖ ^ 2, 0, isSparseVector_zero s₀, by simp⟩ ?_
    rintro e ⟨w, hw, rfl⟩
    have hmem : csToEuclidean M N (D *ᵥ w) ∈ csSparseEuclideanUnion D s₀ :=
      (mem_csSparseEuclideanUnion_iff D s₀ _).mpr ⟨w, hw, rfl⟩
    have hle : Metric.infDist (csToEuclidean M N h) (csSparseEuclideanUnion D s₀) ≤
        ‖csToEuclidean M N (h - D *ᵥ w)‖ := by
      rw [map_sub, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem
    have hd : 0 ≤ Metric.infDist (csToEuclidean M N h) (csSparseEuclideanUnion D s₀) :=
      Metric.infDist_nonneg
    have hsq := sq_le_sq'
      (by linarith [hd, norm_nonneg (csToEuclidean M N (h - D *ᵥ w))]) hle
    rw [norm_sq_csToEuclidean] at hsq
    simpa only [Pi.sub_apply] using hsq

/-- Attainment of `csApproxResidualSq D s₀ h`: there exists an `s₀`-sparse vector `w` whose
dictionary image `D *ᵥ w` achieves the infimum squared Euclidean error. -/
theorem exists_isSparseVector_csApproxResidualSq_eq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    ∃ w : κ → ℂ, IsSparseVector s₀ w ∧
      csApproxResidualSq D s₀ h = ∑ nm, ‖h nm - (D *ᵥ w) nm‖ ^ 2 := by
  obtain ⟨w, hw, hnorm_eq⟩ := exists_csSparseEuclideanUnion_dist_eq D s₀ h
  exact ⟨w, hw, (csApproxResidualSq_eq_infDist_sq D s₀ h).trans hnorm_eq⟩

/-- `csApproxResidualSq D s₀ h = 0` if and only if `h` lies in the `s₀`-sparse dictionary image
`{D *ᵥ w | IsSparseVector s₀ w}`. -/
theorem csApproxResidualSq_eq_zero_iff {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (h : ChannelIndex M N → ℂ) :
    csApproxResidualSq D s₀ h = 0 ↔ ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h := by
  rw [csApproxResidualSq_eq_infDist_sq, sq_eq_zero_iff,
    ← Metric.mem_closure_iff_infDist_zero (csSparseEuclideanUnion_nonempty D s₀),
    (isClosed_csSparseEuclideanUnion D s₀).closure_eq, mem_csSparseEuclideanUnion_iff]
  simp only [(csToEuclidean M N).injective.eq_iff]

/-- Strict positivity `0 < csApproxResidualSq D s₀ h` whenever `h` cannot be written as `D *ᵥ w`
for any `s₀`-sparse vector `w`. -/
theorem csApproxResidualSq_pos_of_not_mem {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) {h : ChannelIndex M N → ℂ}
    (hnot : ∀ w : κ → ℂ, IsSparseVector s₀ w → D *ᵥ w ≠ h) :
    0 < csApproxResidualSq D s₀ h := by
  refine lt_of_le_of_ne (csApproxResidualSq_nonneg D s₀ h) fun heq ↦ ?_
  obtain ⟨w, hw, hDw⟩ := (csApproxResidualSq_eq_zero_iff D s₀ h).mp heq.symm
  exact hnot w hw hDw

/-- Strict positivity `0 < csApproxResidualSq D s₀ h` whenever `h` does not lie in
`csSparseSubspace D S` for any `S : Finset κ` with `S.card ≤ s₀`. -/
theorem csApproxResidualSq_pos_of_not_mem_span {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) {h : ChannelIndex M N → ℂ}
    (hnot : ∀ S : Finset κ, S.card ≤ s₀ → h ∉ csSparseSubspace D S) :
    0 < csApproxResidualSq D s₀ h := by
  refine csApproxResidualSq_pos_of_not_mem D s₀ fun w hw hDw ↦ ?_
  obtain ⟨S, hcard, hmem⟩ := (mem_csSparseImage_iff_exists_finset D s₀ h).mp ⟨w, hw, hDw⟩
  exact hnot S hcard hmem

/-- Continuity of `h ↦ csApproxResidualSq D s₀ h`. -/
theorem continuous_csApproxResidualSq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) :
    Continuous (csApproxResidualSq D s₀) := by
  have heq : csApproxResidualSq D s₀ =
      fun h ↦ (Metric.infDist (csToEuclidean M N h) (csSparseEuclideanUnion D s₀)) ^ 2 :=
    funext fun h ↦ csApproxResidualSq_eq_infDist_sq D s₀ h
  rw [heq]
  exact ((Metric.continuous_infDist_pt _).comp (csToEuclidean M N).continuous).pow 2

/-- Borel measurability of `h ↦ csApproxResidualSq D s₀ h`. -/
theorem measurable_csApproxResidualSq {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) :
    Measurable (csApproxResidualSq D s₀) :=
  (continuous_csApproxResidualSq D s₀).measurable

private lemma integrable_sum_norm_sq_of_memLp {ι Ω' : Type*} [Fintype ι] [MeasurableSpace Ω']
    {μ : Measure Ω'} {f : Ω' → ι → ℂ} (hMem : ∀ i : ι, MemLp (fun ω ↦ f ω i) 2 μ) :
    Integrable (fun ω ↦ ∑ i : ι, ‖f ω i‖ ^ 2) μ := by
  have hcoord : ∀ i : ι, Integrable (fun ω ↦ ‖f ω i‖ ^ 2) μ :=
    fun i ↦ (hMem i).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (ae_of_all _ fun ω ↦ by simp)
  simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord i

/-- Integrability of `csApproxResidualSq D s₀` under any channel measure `P_h` with finite
coordinate second moments. -/
theorem integrable_csApproxResidualSq_of_memLp {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    {P_h : Measure (ChannelIndex M N → ℂ)}
    (hMem : ∀ nm : ChannelIndex M N, MemLp (fun h : ChannelIndex M N → ℂ ↦ h nm) 2 P_h) :
    Integrable (csApproxResidualSq D s₀) P_h := by
  refine (integrable_sum_norm_sq_of_memLp hMem).mono'
    (measurable_csApproxResidualSq D s₀).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_of_nonneg (csApproxResidualSq_nonneg D s₀ h)]
  exact csApproxResidualSq_le_normSq D s₀ h

/-- Integrability of `csApproxResidualSq D s₀` under any proper complex Gaussian channel law
`properComplexGaussianMeasure μ SigmaH`. -/
theorem integrable_csApproxResidualSq_properComplexGaussian {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    (μ : ChannelIndex M N → ℂ) (SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ) :
    Integrable (csApproxResidualSq D s₀)
      (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH) :=
  integrable_csApproxResidualSq_of_memLp D s₀ fun nm ↦
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ SigmaH nm 2 (by simp)

/-! ### 4. Universal MSE floor and zero quality scaling exponent (`α_cs = 0`) -/

/-- **Expected MSE lower bound for any `s₀`-sparse dictionary estimator**: for any joint
channel-and-observation probability law `P` with channel marginal `P_h = P.map Prod.fst` and any
estimator `h_hat` whose outputs lie in `{D *ᵥ w | IsSparseVector s₀ w}`, the expected channel
estimation MSE is lower-bounded by `∫ h, csApproxResidualSq D s₀ h ∂P_h`. -/
theorem mse_csApproxResidualSq_le {M N : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    (P_h : Measure (ChannelIndex M N → ℂ))
    (P : Measure ((ChannelIndex M N → ℂ) × Ω)) (hMarg : P.map Prod.fst = P_h)
    (hIntRes : Integrable (csApproxResidualSq D s₀) P_h)
    (h_hat : (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hSparse : ∀ h ω, ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat h ω)
    (hIntMSE : Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm - h_hat q.1 q.2 nm‖ ^ 2) P) :
    ∫ h, csApproxResidualSq D s₀ h ∂P_h ≤
      ∫ q : (ChannelIndex M N → ℂ) × Ω, ∑ nm, ‖q.1 nm - h_hat q.1 q.2 nm‖ ^ 2 ∂P := by
  have haesm : AEStronglyMeasurable (csApproxResidualSq D s₀) (P.map Prod.fst) := by
    rw [hMarg]; exact (measurable_csApproxResidualSq D s₀).aestronglyMeasurable
  have hIntResP : Integrable (fun q : (ChannelIndex M N → ℂ) × Ω ↦ csApproxResidualSq D s₀ q.1) P :=
    (integrable_map_measure haesm measurable_fst.aemeasurable).mp (by rwa [hMarg])
  have hmap :
      ∫ h, csApproxResidualSq D s₀ h ∂P_h =
        ∫ q : (ChannelIndex M N → ℂ) × Ω, csApproxResidualSq D s₀ q.1 ∂P := by
    have h1 := integral_map measurable_fst.aemeasurable haesm
    rwa [hMarg] at h1
  rw [hmap]
  exact integral_mono_ae hIntResP hIntMSE
    (ae_of_all _ fun q ↦ csApproxResidualSq_le_of_mem_image D (hSparse q.1 q.2))

/-- Product-measure specialization of `mse_csApproxResidualSq_le` for independent channel law `P_h`
and auxiliary noise/pilot probability law `P_z`. -/
theorem mse_csApproxResidualSq_le_prod {M N : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    (P_h : Measure (ChannelIndex M N → ℂ)) (P_z : Measure Ω) [IsProbabilityMeasure P_z]
    (hIntRes : Integrable (csApproxResidualSq D s₀) P_h)
    (h_hat : (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hSparse : ∀ h ω, ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat h ω)
    (hIntMSE : Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm - h_hat q.1 q.2 nm‖ ^ 2)
      (P_h.prod P_z)) :
    ∫ h, csApproxResidualSq D s₀ h ∂P_h ≤
      ∫ q : (ChannelIndex M N → ℂ) × Ω,
        ∑ nm, ‖q.1 nm - h_hat q.1 q.2 nm‖ ^ 2 ∂(P_h.prod P_z) :=
  mse_csApproxResidualSq_le D s₀ P_h (P_h.prod P_z) (by simp) hIntRes h_hat hSparse hIntMSE

/-- Automatic `MemLp 2` version of `mse_csApproxResidualSq_le_prod` for measurable finite-variance
estimators `h_hat`. -/
theorem mse_csApproxResidualSq_le_of_memLp {M N : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    (P_h : Measure (ChannelIndex M N → ℂ)) (P_z : Measure Ω) [IsProbabilityMeasure P_z]
    (hMemH : ∀ nm : ChannelIndex M N, MemLp (fun h : ChannelIndex M N → ℂ ↦ h nm) 2 P_h)
    (h_hat : (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hSparse : ∀ h ω, ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat h ω)
    (hMemEst : ∀ nm : ChannelIndex M N,
      MemLp (fun q : (ChannelIndex M N → ℂ) × Ω ↦ h_hat q.1 q.2 nm) 2 (P_h.prod P_z)) :
    ∫ h, csApproxResidualSq D s₀ h ∂P_h ≤
      ∫ q : (ChannelIndex M N → ℂ) × Ω,
        ∑ nm, ‖q.1 nm - h_hat q.1 q.2 nm‖ ^ 2 ∂(P_h.prod P_z) :=
  mse_csApproxResidualSq_le_prod D s₀ P_h P_z (integrable_csApproxResidualSq_of_memLp D s₀ hMemH)
    h_hat hSparse (integrable_sum_norm_sq_of_memLp fun nm ↦
      ((hMemH nm).comp_measurePreserving MeasureTheory.measurePreserving_fst).sub (hMemEst nm))

private lemma properComplexGaussianMeasure_translate_submodule_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (μ : ι → ℂ) {SigmaH : Matrix ι ι ℂ} (hSigma : SigmaH.PosSemidef)
    (S₀ : Submodule ℂ (ι → ℂ)) (hnot : ¬ LinearMap.range SigmaH.mulVecLin ≤ S₀) :
    TauCeti.Probability.properComplexGaussianMeasure μ SigmaH (S₀ : Set (ι → ℂ)) = 0 := by
  classical
  let d : ι → ℝ := hSigma.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := (hSigma.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : SigmaH = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ :=
    hSigma.isHermitian.spectral_theorem
  let Ipos := {i : ι // 0 < d i}
  let Q : Matrix ι Ipos ℂ := Matrix.of fun a i ↦ U a i.1 * (Real.sqrt (d i.1) : ℂ)
  have hQQ : Q * Qᴴ = SigmaH := by
    rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hterm : ∀ i : Ipos,
        U a i.1 * (Real.sqrt (d i.1) : ℂ) * star (U b i.1 * (Real.sqrt (d i.1) : ℂ)) =
          U a i.1 * (d i.1 : ℂ) * star (U b i.1) := fun i ↦ by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (d i.1) : ℂ) * (Real.sqrt (d i.1) : ℂ) = (d i.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt i.2.le]
      calc
        U a i.1 * (Real.sqrt (d i.1) : ℂ) * ((Real.sqrt (d i.1) : ℂ) * star (U b i.1))
            = U a i.1 * ((Real.sqrt (d i.1) : ℂ) * (Real.sqrt (d i.1) : ℂ)) * star (U b i.1) := by
                ring
        _ = U a i.1 * (d i.1 : ℂ) * star (U b i.1) := by rw [hsq]
    simp_rw [hterm]
    have hsub : (∑ i : Ipos, U a i.1 * (d i.1 : ℂ) * star (U b i.1)) =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < d i), U a i * (d i : ℂ) * star (U b i) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i : ι ↦ 0 < d i))]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with hi
    · rfl
    · have hdi : d i = 0 := le_antisymm (not_lt.mp hi) (hSigma.eigenvalues_nonneg i)
      simp [hdi]
  have hmap :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Ipos → ℂ) 1).map
          (fun z : Ipos → ℂ ↦ Q *ᵥ z + μ) =
        TauCeti.Probability.properComplexGaussianMeasure μ SigmaH := by
    simpa only [Matrix.mulVec_zero, zero_add, Matrix.mul_one, hQQ] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure
        (0 : Ipos → ℂ) (Matrix.PosDef.one (n := Ipos) (R := ℂ)).posSemidef Q μ
  have hS₀_meas : MeasurableSet (S₀ : Set (ι → ℂ)) :=
    (Submodule.isClosed_of_finiteDimensional S₀).measurableSet
  let T : Submodule ℂ (Ipos → ℂ) := S₀.comap Q.mulVecLin
  have hT_ne_top : T ≠ ⊤ := by
    intro htop
    apply hnot
    rintro _ ⟨x, rfl⟩
    have hx : Qᴴ *ᵥ x ∈ T := htop ▸ Submodule.mem_top
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQQ] at hx
    exact hx
  let e : (Ipos → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Ipos ⊕ Ipos) :=
    TauCeti.complexToRealEuclidean Ipos
  let T_real : Submodule ℝ (EuclideanSpace ℝ (Ipos ⊕ Ipos)) :=
    (T.restrictScalars ℝ).map e.toLinearMap
  have hT_real_ne_top : T_real ≠ ⊤ := fun htop ↦ hT_ne_top <| Submodule.eq_top_iff'.mpr fun z ↦ by
    obtain ⟨z', hz', hzz'⟩ := Submodule.mem_map.mp (htop ▸ Submodule.mem_top : e z ∈ T_real)
    exact e.injective hzz' ▸ hz'
  let A : Set (Ipos → ℂ) := { z : Ipos → ℂ | Q *ᵥ z + μ ∈ S₀ }
  have hA_meas : MeasurableSet A :=
    hS₀_meas.preimage (by fun_prop : Continuous (fun z : Ipos → ℂ ↦ Q *ᵥ z + μ)).measurable
  have hvol_A : volume A = 0 := by
    rcases Set.eq_empty_or_nonempty A with hA_empty | ⟨z₀, hz₀⟩
    · rw [hA_empty, measure_empty]
    · have hA_eq : A = (fun z : Ipos → ℂ ↦ z - z₀) ⁻¹' (T : Set (Ipos → ℂ)) := by
        ext z
        simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]
        change Q *ᵥ z + μ ∈ S₀ ↔ Q *ᵥ (z - z₀) ∈ S₀
        rw [Matrix.mulVec_sub, show Q *ᵥ z - Q *ᵥ z₀ = (Q *ᵥ z + μ) - (Q *ᵥ z₀ + μ) by abel]
        refine ⟨fun hz ↦ S₀.sub_mem hz hz₀, fun hsub ↦ ?_⟩
        have hadd := S₀.add_mem hsub hz₀
        rwa [sub_add_cancel] at hadd
      have hpre_T :
          e ⁻¹' ((fun x ↦ x + -e z₀) ⁻¹' (T_real : Set (EuclideanSpace ℝ (Ipos ⊕ Ipos)))) = A := by
        rw [hA_eq]; ext z
        simp only [Set.mem_preimage, ← sub_eq_add_neg, ← map_sub, SetLike.mem_coe, T_real,
          Submodule.mem_map, Submodule.restrictScalars_mem]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ e.injective heq ▸ hy, fun hz ↦ ⟨z - z₀, hz, rfl⟩⟩
      have hT_real_closed : IsClosed (T_real : Set (EuclideanSpace ℝ (Ipos ⊕ Ipos))) :=
        Submodule.isClosed_of_finiteDimensional T_real
      have hshift_meas :
          Measurable (fun x : EuclideanSpace ℝ (Ipos ⊕ Ipos) ↦ x + -e z₀) := by fun_prop
      have hvol_eq :
          (volume : Measure (EuclideanSpace ℝ (Ipos ⊕ Ipos)))
              ((fun x ↦ x + -e z₀) ⁻¹' (T_real : Set _)) = 0 := by
        rw [← Measure.map_apply hshift_meas hT_real_closed.measurableSet,
          map_add_right_eq_self volume (-e z₀)]
        exact MeasureTheory.Measure.addHaar_submodule volume T_real hT_real_ne_top
      rw [← hpre_T]
      exact (TauCeti.volume_preserving_complexToRealEuclidean.measure_preimage
        (hT_real_closed.preimage
          (continuous_id.add continuous_const)).measurableSet.nullMeasurableSet).trans hvol_eq
  have hpre_eq : (fun z : Ipos → ℂ ↦ Q *ᵥ z + μ) ⁻¹' (S₀ : Set (ι → ℂ)) = A := rfl
  have hQ_meas : Measurable (fun z : Ipos → ℂ ↦ Q *ᵥ z + μ) := by fun_prop
  rw [← hmap, Measure.map_apply hQ_meas hS₀_meas,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
      (0 : Ipos → ℂ) (Matrix.PosDef.one (n := Ipos) (R := ℂ)),
    hpre_eq, withDensity_apply _ hA_meas]
  exact setLIntegral_measure_zero A _ hvol_A

/-- If `SigmaH.PosSemidef` and no `s₀`-column span `csSparseSubspace D S` contains the range of
`SigmaH`, then `0 < csApproxResidualSq D s₀ h` holds almost surely under
`properComplexGaussianMeasure μ SigmaH`. -/
theorem ae_csApproxResidualSq_pos_of_not_range_le {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (μ : ChannelIndex M N → ℂ)
    {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ} (hSigma : SigmaH.PosSemidef)
    (hnot : ∀ S : Finset κ, S.card ≤ s₀ →
      ¬ LinearMap.range SigmaH.mulVecLin ≤ csSparseSubspace D S) :
    ∀ᵐ h ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH,
      0 < csApproxResidualSq D s₀ h := by
  let P_h := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH
  let bad : Set (ChannelIndex M N → ℂ) :=
    ⋃ S ∈ Finset.univ.filter (fun S : Finset κ ↦ S.card ≤ s₀),
      (csSparseSubspace D S : Set (ChannelIndex M N → ℂ))
  have hbad_zero : P_h bad = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr
      fun S hS ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact properComplexGaussianMeasure_translate_submodule_eq_zero μ hSigma
      (csSparseSubspace D S) (hnot S hS)
  filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with h hh
  refine csApproxResidualSq_pos_of_not_mem_span D s₀ fun S hcard hmem ↦ hh ?_
  exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcard⟩) hmem

/-- Under `properComplexGaussianMeasure μ SigmaH` with `SigmaH.PosSemidef`, if no `s₀`-column
span of `D` contains the range of `SigmaH`, then the expected off-grid approximation floor
`∫ h, csApproxResidualSq D s₀ h ∂P_h` is strictly positive. -/
theorem integral_csApproxResidualSq_pos_of_not_range_le {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ) (μ : ChannelIndex M N → ℂ)
    {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ} (hSigma : SigmaH.PosSemidef)
    (hnot : ∀ S : Finset κ, S.card ≤ s₀ →
      ¬ LinearMap.range SigmaH.mulVecLin ≤ csSparseSubspace D S) :
    0 < ∫ h, csApproxResidualSq D s₀ h
      ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH := by
  let P_h := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun h ↦ csApproxResidualSq_nonneg D s₀ h)
    (integrable_csApproxResidualSq_properComplexGaussian D s₀ μ SigmaH)]
  have hcomp_eq :
      (Function.support (csApproxResidualSq D s₀))ᶜ =
        {h : ChannelIndex M N → ℂ | ¬ 0 < csApproxResidualSq D s₀ h} := by
    ext h
    simp only [Set.mem_compl_iff, Function.mem_support, ne_eq, Set.mem_ofPred_eq, not_not, not_lt]
    exact ⟨fun h0 ↦ le_of_eq h0, fun hle ↦ le_antisymm hle (csApproxResidualSq_nonneg D s₀ h)⟩
  have hcomp : P_h (Function.support (csApproxResidualSq D s₀))ᶜ = 0 := by
    rw [hcomp_eq, ← ae_iff]
    exact ae_csApproxResidualSq_pos_of_not_range_le D s₀ μ hSigma hnot
  have hadd := measure_add_measure_compl
    (measurableSet_support (measurable_csApproxResidualSq D s₀)) (μ := P_h)
  rw [measure_univ, hcomp, add_zero] at hadd
  rw [hadd]
  exact zero_lt_one

private lemma not_range_le_csSparseSubspace_of_lt_rank {M N : ℕ} {κ : Type*}
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ}
    {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ} (hs₀ : s₀ < SigmaH.rank)
    (S : Finset κ) (hcard : S.card ≤ s₀) :
    ¬ LinearMap.range SigmaH.mulVecLin ≤ csSparseSubspace D S := by
  intro hle
  have hdim : SigmaH.rank ≤ S.card :=
    (Submodule.finrank_mono hle).trans (finrank_csSparseSubspace_le D S)
  omega

/-- Whenever `SigmaH.PosSemidef` and `s₀ < SigmaH.rank`, almost every channel vector under
`properComplexGaussianMeasure μ SigmaH` has strictly positive `s₀`-sparse approximation residual
in ANY dictionary `D`. -/
theorem ae_csApproxResidualSq_pos_of_lt_rank {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ} (μ : ChannelIndex M N → ℂ)
    {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ} (hSigma : SigmaH.PosSemidef)
    (hs₀ : s₀ < SigmaH.rank) :
    ∀ᵐ h ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH,
      0 < csApproxResidualSq D s₀ h :=
  ae_csApproxResidualSq_pos_of_not_range_le D s₀ μ hSigma
    (not_range_le_csSparseSubspace_of_lt_rank D hs₀)

/-- Whenever `SigmaH.PosSemidef` and `s₀ < SigmaH.rank`, the expected off-grid approximation floor
`∫ h, csApproxResidualSq D s₀ h ∂(properComplexGaussianMeasure μ SigmaH)` is strictly positive for
ANY dictionary `D`. -/
theorem integral_csApproxResidualSq_pos_of_lt_rank {M N : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ} (μ : ChannelIndex M N → ℂ)
    {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ} (hSigma : SigmaH.PosSemidef)
    (hs₀ : s₀ < SigmaH.rank) :
    0 < ∫ h, csApproxResidualSq D s₀ h
      ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH :=
  integral_csApproxResidualSq_pos_of_not_range_le D s₀ μ hSigma
    (not_range_le_csSparseSubspace_of_lt_rank D hs₀)

/-- Spectral specialization of `integral_csApproxResidualSq_pos_of_lt_rank` for a rank-`r`
covariance `SigmaH = Uh * diagonal lam * Uhᴴ` with `Uhᴴ * Uh = 1`, `∀ i, 0 < lam i`, and
`s₀ < r`. -/
theorem integral_csApproxResidualSq_pos_of_spectral {M N r : ℕ} {κ : Type*} [Fintype κ]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ} (hs₀ : s₀ < r)
    (μ : ChannelIndex M N → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) :
    let SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ :=
      Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ
    0 < ∫ h, csApproxResidualSq D s₀ h
      ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH := by
  intro SigmaH
  let Dlam : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hSigma_psd : SigmaH.PosSemidef := by
    simpa only [SigmaH, Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.diagonal fun i ↦
        Complex.zero_le_real.mpr (hlam i).le).mul_mul_conjTranspose_same Uh
  have hUh_rank : Uh.rank = Fintype.card (Fin r) := by
    refine (Matrix.rank_eq_card_iff_mulVec_injective Uh).mpr fun x y hxy ↦ ?_
    simpa only [Matrix.mulVec_mulVec, hUh, Matrix.one_mulVec] using congrArg (Uhᴴ *ᵥ ·) hxy
  have hR_rank : (Dlam * Uhᴴ).rank = r := by
    have hsurj : Function.Surjective (Dlam * Uhᴴ).mulVec := fun y ↦ by
      refine ⟨Uh *ᵥ ((Matrix.diagonal fun i ↦ ((lam i)⁻¹ : ℂ)) *ᵥ y), ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Dlam Uhᴴ Uh, hUh, Matrix.mul_one,
        Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
      have hdiag : (Matrix.diagonal fun i : Fin r ↦ (lam i : ℂ) * ((lam i)⁻¹ : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal
          (funext fun i ↦ by exact_mod_cast mul_inv_cancel₀ (hlam i).ne')
      rw [hdiag, Matrix.one_mulVec]
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrank : SigmaH.rank = r := by
    rw [show SigmaH = Uh * (Dlam * Uhᴴ) from Matrix.mul_assoc Uh Dlam Uhᴴ,
      Matrix.rank_mul_eq_right_of_rank_eq_card Uh (Dlam * Uhᴴ) hUh_rank, hR_rank]
  exact integral_csApproxResidualSq_pos_of_lt_rank D μ hSigma_psd (hrank ▸ hs₀)

/-- **Universal high-SNR MSE floor for CS-based feedback**: for any family of `s₀`-sparse
dictionary estimators `h_hat snrDL` over joint laws `P_snr snrDL` with fixed channel marginal
`P_h`, the MSE `d_cs snrDL` satisfies `c_floor ≤ d_cs snrDL` for all `snrDL > 0`, where
`c_floor = ∫ h, csApproxResidualSq D s₀ h ∂P_h` is independent of `snrDL`. -/
theorem cs_mse_floor_of_sparse_image {M N : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (D : Matrix (ChannelIndex M N) κ ℂ) (s₀ : ℕ)
    (P_h : Measure (ChannelIndex M N → ℂ))
    (P_snr : ℝ → Measure ((ChannelIndex M N → ℂ) × Ω))
    (hMarg : ∀ snrDL > (0 : ℝ), (P_snr snrDL).map Prod.fst = P_h)
    (hIntRes : Integrable (csApproxResidualSq D s₀) P_h)
    (h_hat : ℝ → (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hSparse : ∀ snrDL > (0 : ℝ), ∀ h ω,
      ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat snrDL h ω)
    (hIntMSE : ∀ snrDL > (0 : ℝ), Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2)
      (P_snr snrDL)) :
    let c_floor : ℝ := ∫ h, csApproxResidualSq D s₀ h ∂P_h
    ∀ snrDL > (0 : ℝ),
      c_floor ≤ ∫ q : (ChannelIndex M N → ℂ) × Ω,
        ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2 ∂(P_snr snrDL) :=
  fun snrDL hsnr ↦ mse_csApproxResidualSq_le D s₀ P_h (P_snr snrDL) (hMarg snrDL hsnr) hIntRes
    (h_hat snrDL) (hSparse snrDL hsnr) (hIntMSE snrDL hsnr)

/-- Any distortion curve `d(snr)` bounded below by a positive constant `c_floor > 0` for large
`snr` cannot achieve any strictly positive quality scaling exponent `α > 0`. -/
theorem not_hasQualityScalingExponent_pos_of_eventually_ge {d : ℝ → ℝ} {c_floor : ℝ}
    (hc : 0 < c_floor) (hge : ∀ᶠ snr in Filter.atTop, c_floor ≤ d snr)
    {α : ℝ} (hα : 0 < α) :
    ¬ HasQualityScalingExponent d α := by
  intro hqse
  rw [hasQualityScalingExponent_def] at hqse
  have hupper : Filter.Tendsto (fun snr : ℝ ↦ -Real.log c_floor / Real.log snr)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hle_ev : ∀ᶠ snr in Filter.atTop,
      -Real.log (d snr) / Real.log snr ≤ -Real.log c_floor / Real.log snr := by
    filter_upwards [hge, Filter.eventually_gt_atTop (1 : ℝ)] with snr hsnr h1
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hc hsnr)) (Real.log_pos h1).le
  have hle0 : α ≤ 0 := le_of_tendsto_of_tendsto hqse hupper hle_ev
  linarith

/-- Any function `d(snr)` eventually sandwiched between two positive constants `0 < c_floor` and
`C_top` satisfies `HasAsympScaling d (fun _ ↦ 1)`. -/
theorem hasAsympScaling_one_of_bounds {d : ℝ → ℝ} {c_floor C_top : ℝ}
    (hc : 0 < c_floor) (hge : ∀ᶠ snr in Filter.atTop, c_floor ≤ d snr)
    (hle : ∀ᶠ snr in Filter.atTop, d snr ≤ C_top) :
    HasAsympScaling d (fun _ ↦ 1) := by
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hge
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hle
  refine ⟨c_floor, max C_top c_floor, max (1 : ℝ) (max x₁ x₂), hc,
    lt_of_lt_of_le hc (le_max_right _ _), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun snr hsnr ↦ ?_⟩
  have h1 := hx₁ snr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsnr)
  have h2 := hx₂ snr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsnr)
  exact ⟨by simpa using h1, by simpa using h2.trans (le_max_left _ _)⟩

/-- Any distortion curve `d(snr)` eventually sandwiched between `c_floor > 0` and `C_top` has
quality scaling exponent strictly equal to `0` (and no positive QSE). -/
theorem hasQualityScalingExponent_zero_of_bounds {d : ℝ → ℝ} {c_floor C_top : ℝ}
    (hc : 0 < c_floor) (hge : ∀ᶠ snr in Filter.atTop, c_floor ≤ d snr)
    (hle : ∀ᶠ snr in Filter.atTop, d snr ≤ C_top) :
    HasAsympScaling d (fun _ ↦ 1) ∧
      HasQualityScalingExponent d 0 ∧
      (∀ α > (0 : ℝ), ¬ HasQualityScalingExponent d α) := by
  have hasymp := hasAsympScaling_one_of_bounds hc hge hle
  exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling
    (by simpa only [neg_zero, Real.rpow_zero] using hasymp),
    fun α hα ↦ not_hasQualityScalingExponent_pos_of_eventually_ge hc hge hα⟩

/-- **Zero Quality Scaling Exponent (`α_cs = 0`) of CS-Based Feedback**: for a correlated complex
Gaussian channel `h ~ CN(μ, SigmaH)` with `SigmaH.PosSemidef` and `s₀ < SigmaH.rank`, ANY family
of `s₀`-sparse dictionary estimators `h_hat snrDL` (such as OMP followed by amplitude-phase
quantization) incurs a strictly positive SNR-independent MSE floor
`c_floor = ∫ h, csApproxResidualSq D s₀ h ∂P_h > 0`, cannot achieve any positive QSE `α > 0`, and
when eventually bounded above by `C_top`, satisfies `HasAsympScaling d_cs (fun _ ↦ 1)` and
`HasQualityScalingExponent d_cs 0`. -/
theorem cs_zero_qse_of_sparse_estimators {M N : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ}
    (μ : ChannelIndex M N → ℂ) {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ}
    (hSigma : SigmaH.PosSemidef) (hs₀ : s₀ < SigmaH.rank)
    (P_snr : ℝ → Measure ((ChannelIndex M N → ℂ) × Ω))
    (hMarg : ∀ snrDL > (0 : ℝ),
      (P_snr snrDL).map Prod.fst = TauCeti.Probability.properComplexGaussianMeasure μ SigmaH)
    (h_hat : ℝ → (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hSparse : ∀ snrDL > (0 : ℝ), ∀ h ω,
      ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat snrDL h ω)
    (hIntMSE : ∀ snrDL > (0 : ℝ), Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2)
      (P_snr snrDL)) :
    let P_h := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH
    let c_floor : ℝ := ∫ h, csApproxResidualSq D s₀ h ∂P_h
    let d_cs : ℝ → ℝ := fun snrDL ↦
      ∫ q : (ChannelIndex M N → ℂ) × Ω,
        ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2 ∂(P_snr snrDL)
    0 < c_floor ∧
      (∀ snrDL > (0 : ℝ), c_floor ≤ d_cs snrDL) ∧
      (∀ α > (0 : ℝ), ¬ HasQualityScalingExponent d_cs α) ∧
      (∀ C_top : ℝ, (∀ᶠ snrDL in Filter.atTop, d_cs snrDL ≤ C_top) →
        HasAsympScaling d_cs (fun _ ↦ 1) ∧ HasQualityScalingExponent d_cs 0) := by
  intro P_h c_floor d_cs
  have hc_pos := integral_csApproxResidualSq_pos_of_lt_rank D μ hSigma hs₀
  have hfloor := cs_mse_floor_of_sparse_image D s₀ P_h P_snr hMarg
    (integrable_csApproxResidualSq_properComplexGaussian D s₀ μ SigmaH) h_hat hSparse hIntMSE
  have hge_ev : ∀ᶠ snrDL in Filter.atTop, c_floor ≤ d_cs snrDL :=
    (Filter.eventually_gt_atTop (0 : ℝ)).mono hfloor
  exact ⟨hc_pos, hfloor,
    fun α hα ↦ not_hasQualityScalingExponent_pos_of_eventually_ge hc_pos hge_ev hα,
    fun C_top hle ↦ ⟨(hasQualityScalingExponent_zero_of_bounds hc_pos hge_ev hle).1,
      (hasQualityScalingExponent_zero_of_bounds hc_pos hge_ev hle).2.1⟩⟩

private lemma sum_norm_sub_sq_le_of_bound {ι : Type*} [Fintype ι] {B_est : ℝ}
    (u v : ι → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 ≤ B_est) :
    ∑ i, ‖u i - v i‖ ^ 2 ≤ 2 * (∑ i, ‖u i‖ ^ 2) + 2 * B_est := by
  have hpt : ∀ i : ι, ‖u i - v i‖ ^ 2 ≤ 2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2 := fun i ↦ by
    have htri : ‖u i - v i‖ ≤ ‖u i‖ + ‖v i‖ := norm_sub_le (u i) (v i)
    have hsq : ‖u i - v i‖ ^ 2 ≤ (‖u i‖ + ‖v i‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u i - v i), norm_nonneg (u i), norm_nonneg (v i)]) htri
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
  calc
    ∑ i : ι, ‖u i - v i‖ ^ 2
        ≤ ∑ i : ι, (2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hpt i
    _ = 2 * (∑ i, ‖u i‖ ^ 2) + 2 * (∑ i, ‖v i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ i, ‖u i‖ ^ 2) + 2 * B_est := by linarith

/-- Bounded-output version of `cs_zero_qse_of_sparse_estimators`: if a measurable `s₀`-sparse
dictionary estimator `h_hat snrDL` has uniformly bounded output energy
`∑ nm, ‖h_hat snrDL h ω nm‖ ^ 2 ≤ B_est` (which holds automatically for OMP followed by normalized
amplitude-phase codebook quantization), then `HasAsympScaling d_cs (fun _ ↦ 1)` and
`HasQualityScalingExponent d_cs 0` hold without an external upper bound assumption. -/
theorem cs_zero_qse_of_bounded_sparse_estimators {M N : ℕ} {κ Ω : Type*} [Fintype κ]
    [MeasurableSpace Ω] (D : Matrix (ChannelIndex M N) κ ℂ) {s₀ : ℕ}
    (μ : ChannelIndex M N → ℂ) {SigmaH : Matrix (ChannelIndex M N) (ChannelIndex M N) ℂ}
    (hSigma : SigmaH.PosSemidef) (hs₀ : s₀ < SigmaH.rank)
    (P_z : ℝ → Measure Ω) [∀ snrDL, IsProbabilityMeasure (P_z snrDL)]
    (h_hat : ℝ → (ChannelIndex M N → ℂ) → Ω → (ChannelIndex M N → ℂ))
    (hMeas : ∀ snrDL, Measurable (Function.uncurry (h_hat snrDL)))
    (hSparse : ∀ snrDL > (0 : ℝ), ∀ h ω,
      ∃ w : κ → ℂ, IsSparseVector s₀ w ∧ D *ᵥ w = h_hat snrDL h ω)
    (B_est : ℝ) (hBound : ∀ snrDL > (0 : ℝ), ∀ h ω,
      ∑ nm : ChannelIndex M N, ‖h_hat snrDL h ω nm‖ ^ 2 ≤ B_est) :
    let P_h := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH
    let c_floor : ℝ := ∫ h, csApproxResidualSq D s₀ h ∂P_h
    let d_cs : ℝ → ℝ := fun snrDL ↦
      ∫ q : (ChannelIndex M N → ℂ) × Ω,
        ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2 ∂(P_h.prod (P_z snrDL))
    0 < c_floor ∧
      (∀ snrDL > (0 : ℝ), c_floor ≤ d_cs snrDL) ∧
      HasAsympScaling d_cs (fun _ ↦ 1) ∧
      HasQualityScalingExponent d_cs 0 ∧
      (∀ α > (0 : ℝ), ¬ HasQualityScalingExponent d_cs α) := by
  intro P_h c_floor d_cs
  have hIntH : Integrable (fun h : ChannelIndex M N → ℂ ↦ ∑ nm, ‖h nm‖ ^ 2) P_h :=
    integrable_sum_norm_sq_of_memLp fun nm ↦
      TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ SigmaH nm 2 (by simp)
  have hMarg : ∀ snrDL, (P_h.prod (P_z snrDL)).map Prod.fst = P_h := fun snrDL ↦ by simp
  have haesm_fst : ∀ snrDL, AEStronglyMeasurable
      (fun h : ChannelIndex M N → ℂ ↦ ∑ nm, ‖h nm‖ ^ 2) ((P_h.prod (P_z snrDL)).map Prod.fst) :=
    fun snrDL ↦ by rw [hMarg snrDL]; exact hIntH.aestronglyMeasurable
  have hIntH_prod : ∀ snrDL, Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm‖ ^ 2) (P_h.prod (P_z snrDL)) :=
    fun snrDL ↦ (integrable_map_measure (haesm_fst snrDL)
      measurable_fst.aemeasurable).mp (by rw [hMarg snrDL]; exact hIntH)
  have hIntMSE : ∀ snrDL > (0 : ℝ), Integrable
      (fun q : (ChannelIndex M N → ℂ) × Ω ↦ ∑ nm, ‖q.1 nm - h_hat snrDL q.1 q.2 nm‖ ^ 2)
      (P_h.prod (P_z snrDL)) := fun snrDL hsnr ↦
    ((hIntH_prod snrDL).const_mul 2 |>.add (integrable_const (2 * B_est))).mono'
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun nm _ ↦
        (((measurable_pi_apply nm).comp measurable_fst |>.sub
          ((measurable_pi_apply nm).comp (hMeas snrDL))).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact sum_norm_sub_sq_le_of_bound q.1 (h_hat snrDL q.1 q.2) (hBound snrDL hsnr q.1 q.2))
  obtain ⟨hc_pos, hfloor, hnot_pos, htop_imp⟩ :=
    cs_zero_qse_of_sparse_estimators D μ hSigma hs₀
      (fun snrDL ↦ P_h.prod (P_z snrDL)) (fun snrDL _ ↦ hMarg snrDL) h_hat hSparse hIntMSE
  let C_top := 2 * (∫ h : ChannelIndex M N → ℂ, ∑ nm, ‖h nm‖ ^ 2 ∂P_h) + 2 * B_est
  have hle_ev : ∀ᶠ snrDL in Filter.atTop, d_cs snrDL ≤ C_top := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with snrDL hsnr
    have hmono := integral_mono_ae (hIntMSE snrDL hsnr)
      ((hIntH_prod snrDL).const_mul 2 |>.add (integrable_const (2 * B_est)))
      (ae_of_all _ fun q ↦
        sum_norm_sub_sq_le_of_bound q.1 (h_hat snrDL q.1 q.2) (hBound snrDL hsnr q.1 q.2))
    have hmap_fst :
        ∫ q : (ChannelIndex M N → ℂ) × Ω, ∑ nm, ‖q.1 nm‖ ^ 2 ∂(P_h.prod (P_z snrDL)) =
          ∫ h : ChannelIndex M N → ℂ, ∑ nm, ‖h nm‖ ^ 2 ∂P_h := by
      have h1 := integral_map measurable_fst.aemeasurable (haesm_fst snrDL)
      rw [hMarg snrDL] at h1
      exact h1.symm
    refine hmono.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add ((hIntH_prod snrDL).const_mul 2) (integrable_const (2 * B_est)),
      integral_const_mul, integral_const, hmap_fst]
    simp [C_top]
  obtain ⟨hasymp, hqse⟩ := htop_imp C_top hle_ev
  exact ⟨hc_pos, hfloor, hasymp, hqse, hnot_pos⟩

/-! ### 5. Concrete off-grid ULA steering and DFT dictionary witness -/

/-- Uniform linear array (ULA) spatial steering vector at normalized spatial frequency `theta`. -/
@[expose]
def ulaSteeringVec (M : ℕ) (theta : ℝ) : Fin M → ℂ :=
  fun m : Fin M ↦ Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * (theta : ℂ))

/-- Definitional expansion of `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (M : ℕ) (theta : ℝ) : ulaSteeringVec M theta =
    fun m : Fin M ↦ Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * (theta : ℂ)) := rfl

/-- Evaluation of `ulaSteeringVec M theta` at antenna `m`. -/
@[simp, grind =]
theorem ulaSteeringVec_apply (M : ℕ) (theta : ℝ) (m : Fin M) : ulaSteeringVec M theta m =
    Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) : ℂ) * (theta : ℂ)) := rfl

/-- Frequency-domain OFDM delay steering vector at normalized delay `tau`. -/
@[expose]
def delaySteeringVec (N : ℕ) (tau : ℝ) : Fin N → ℂ :=
  fun n : Fin N ↦ Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (tau : ℂ))

/-- Definitional expansion of `delaySteeringVec`. -/
theorem delaySteeringVec_def (N : ℕ) (tau : ℝ) : delaySteeringVec N tau =
    fun n : Fin N ↦ Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (tau : ℂ)) := rfl

/-- Evaluation of `delaySteeringVec N tau` at subcarrier `n`. -/
@[simp, grind =]
theorem delaySteeringVec_apply (N : ℕ) (tau : ℝ) (n : Fin N) : delaySteeringVec N tau n =
    Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (tau : ℂ)) := rfl

/-- Uniform `M × G_a` DFT angle dictionary matrix with grid frequencies `j / G_a`. -/
@[expose]
def dftAngleMatrix (M G_a : ℕ) : Matrix (Fin M) (Fin G_a) ℂ :=
  Matrix.of fun m j ↦ ulaSteeringVec M ((j : ℝ) / (G_a : ℝ)) m

/-- Uniform `N × G_d` DFT delay dictionary matrix with grid delays `i / G_d`. -/
@[expose]
def dftDelayMatrix (N G_d : ℕ) : Matrix (Fin N) (Fin G_d) ℂ :=
  Matrix.of fun n i ↦ delaySteeringVec N ((i : ℝ) / (G_d : ℝ)) n

/-- Joint `MN × (G_d G_a)` DFT angle-delay dictionary `csDictionary (dftAngleMatrix M G_a)
(dftDelayMatrix N G_d)`. -/
@[expose]
def dftDictionary (M N G_a G_d : ℕ) : Matrix (ChannelIndex M N) (Fin G_d × Fin G_a) ℂ :=
  csDictionary (dftAngleMatrix M G_a) (dftDelayMatrix N G_d)

/-- Single-path wideband channel vector `delaySteeringVec N tau ⊗ ulaSteeringVec M theta` at
continuous spatial frequency `theta` and delay `tau`. -/
@[expose]
def offGridPathChannel (M N : ℕ) (theta tau : ℝ) : ChannelIndex M N → ℂ :=
  fun nm ↦ delaySteeringVec N tau nm.1 * ulaSteeringVec M theta nm.2

/-- The half-grid spatial frequency `theta = 1 / (2 * G_a)` does not coincide modulo `1` with any
DFT grid point `j / G_a` (`j : Fin G_a`). -/
theorem offGrid_freq_ne_dft_grid {G_a : ℕ} (hGa : 0 < G_a) (j : Fin G_a) :
    Complex.exp (-2 * Real.pi * Complex.I * ((1 / (2 * (G_a : ℝ)) : ℝ) : ℂ)) ≠
      Complex.exp (-2 * Real.pi * Complex.I * (((j : ℝ) / (G_a : ℝ) : ℝ) : ℂ)) := by
  intro heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hLHS : (-2 * Real.pi * Complex.I * ((1 / (2 * (G_a : ℝ)) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (-(1 / (2 * (G_a : ℂ)))) := by push_cast; ring
  have hRHS : (-2 * Real.pi * Complex.I * (((j : ℝ) / (G_a : ℝ) : ℝ) : ℂ) +
      (k : ℂ) * (2 * Real.pi * Complex.I)) =
      (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) - (j : ℂ) / (G_a : ℂ)) := by push_cast; ring
  rw [hLHS, hRHS, mul_right_inj' hpi] at hk
  have hGa_ne : (G_a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hGa.ne'
  have hk_int : (-1 : ℤ) = 2 * ((G_a : ℤ) * k - (j : ℤ)) := by
    have hc : ((-1 : ℤ) : ℂ) = ((2 * ((G_a : ℤ) * k - (j : ℤ)) : ℤ) : ℂ) := by
      push_cast
      have hmul := congrArg (· * (2 * (G_a : ℂ))) hk
      calc
        (-1 : ℂ) = (-(1 / (2 * (G_a : ℂ)))) * (2 * (G_a : ℂ)) := by field_simp [hGa_ne]
        _ = ((k : ℂ) - (j : ℂ) / (G_a : ℂ)) * (2 * (G_a : ℂ)) := hmul
        _ = 2 * ((G_a : ℂ) * (k : ℂ) - (j : ℂ)) := by field_simp [hGa_ne]
    exact Int.cast_injective hc
  omega

/-- An off-grid single-path channel `offGridPathChannel M N (1 / (2 * G_a)) tau` cannot be
represented as `dftDictionary M N G_a G_d *ᵥ w` for any `1`-sparse vector `w`. -/
theorem offGridPathChannel_not_mem_sparse_image {M N G_a G_d : ℕ}
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hGa : 1 ≤ G_a) (hGd : 1 ≤ G_d) (tau : ℝ)
    (w : Fin G_d × Fin G_a → ℂ) (hw : IsSparseVector 1 w) :
    dftDictionary M N G_a G_d *ᵥ w ≠
      offGridPathChannel M N (1 / (2 * (G_a : ℝ))) tau := by
  intro hEq
  let theta : ℝ := 1 / (2 * (G_a : ℝ))
  let n₀ : Fin N := ⟨0, hN⟩
  let m₀ : Fin M := ⟨0, by omega⟩
  let m₁ : Fin M := ⟨1, hM⟩
  obtain ⟨S, hcard, hzero⟩ := (isSparseVector_iff_exists_finset 1 w).mp hw
  have hS_single : ∃ ij₀ : Fin G_d × Fin G_a, ∀ ij, ij ≠ ij₀ → w ij = 0 := by
    by_cases hne : S.Nonempty
    · obtain ⟨ij₀, hij₀⟩ := hne
      exact ⟨ij₀, fun ij hij ↦
        hzero ij fun hmem ↦ hij (Finset.card_le_one.mp hcard ij hmem ij₀ hij₀)⟩
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ⟨(⟨0, hGd⟩, ⟨0, hGa⟩), fun ij _ ↦ hzero ij (hempty ▸ Finset.notMem_empty ij)⟩
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hS_single
  have hmul_eval : ∀ nm : ChannelIndex M N,
      (dftDictionary M N G_a G_d *ᵥ w) nm =
        w (i₀, j₀) * (dftDelayMatrix N G_d nm.1 i₀ * dftAngleMatrix M G_a nm.2 j₀) := by
    intro nm
    simp only [Matrix.mulVec, dotProduct, dftDictionary, csDictionary_apply]
    rw [Finset.sum_eq_single (i₀, j₀) (fun ij _ hij ↦ by simp [hij₀ ij hij]) (by simp), mul_comm]
  have h00 : (dftDictionary M N G_a G_d *ᵥ w) (n₀, m₀) = w (i₀, j₀) := by
    rw [hmul_eval (n₀, m₀)]
    simp [n₀, m₀, dftDelayMatrix, dftAngleMatrix]
  have hch00 : offGridPathChannel M N theta tau (n₀, m₀) = 1 := by
    simp [offGridPathChannel, n₀, m₀]
  have hw_one : w (i₀, j₀) = 1 := by
    have h0 := congrFun hEq (n₀, m₀)
    rwa [h00, hch00] at h0
  have h01 := congrFun hEq (n₀, m₁)
  rw [hmul_eval (n₀, m₁), hw_one, one_mul] at h01
  have h_lhs :
      dftDelayMatrix N G_d n₀ i₀ * dftAngleMatrix M G_a m₁ j₀ =
        Complex.exp (-2 * Real.pi * Complex.I * (((j₀ : ℝ) / (G_a : ℝ) : ℝ) : ℂ)) := by
    simp [n₀, m₁, dftDelayMatrix, dftAngleMatrix]
  have h_rhs :
      offGridPathChannel M N theta tau (n₀, m₁) =
        Complex.exp (-2 * Real.pi * Complex.I * (theta : ℂ)) := by
    simp [offGridPathChannel, n₀, m₁]
  rw [h_lhs, h_rhs] at h01
  exact offGrid_freq_ne_dft_grid hGa j₀ h01.symm

/-- **Concrete off-grid ULA steering witness**: for any array size `M ≥ 2`, `N ≥ 1`, and DFT grid
`G_a, G_d ≥ 1`, the single-path off-grid channel at spatial frequency `1 / (2 * G_a)` has strictly
positive `1`-sparse approximation residual in `dftDictionary M N G_a G_d`. -/
theorem csApproxResidualSq_dftDictionary_offGrid_pos {M N G_a G_d : ℕ}
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hGa : 1 ≤ G_a) (hGd : 1 ≤ G_d) (tau : ℝ) :
    0 < csApproxResidualSq (dftDictionary M N G_a G_d) 1
      (offGridPathChannel M N (1 / (2 * (G_a : ℝ))) tau) :=
  csApproxResidualSq_pos_of_not_mem (dftDictionary M N G_a G_d) 1
    (offGridPathChannel_not_mem_sparse_image hM hN hGa hGd tau)

/-- Concrete non-vacuity witness for the paper's ULA/OFDM benchmark parameters `(M = 32, N = 32,
G_a = 64, G_d = 64, s₀ = 1)`: there exists an explicit single-path channel vector `h` whose best
`1`-term DFT dictionary approximation error is strictly positive. -/
theorem exists_offGrid_ula_witness :
    ∃ h : ChannelIndex 32 32 → ℂ,
      0 < csApproxResidualSq (dftDictionary 32 32 64 64) 1 h :=
  ⟨offGridPathChannel 32 32 (1 / (2 * (64 : ℝ))) 0,
    csApproxResidualSq_dftDictionary_offGrid_pos (by omega) (by omega) (by omega) (by omega) 0⟩

end Papers.arxiv_2207_10591

end
