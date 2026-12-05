module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyou Chen, Hideyuki Miyahara, Louis-S.
   Bouchard, Vwani Roychowdhury, "Quantum Approximation of Normalized Schatten Norms and
   Applications to Learning", arXiv:2206.11506, https://arxiv.org/abs/2206.11506, DOI:
   https://doi.org/10.1103/PhysRevA.106.052409. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Approximation of Normalized Schatten Norms

This module formalizes the background definitions and foundational probability tools from
Section 2 of Chen, Miyahara, Bouchard, and Roychowdhury,
*Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
(`arXiv:2206.11506`, `main.tex:195-300`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.normalizedSchattenNorm`: the normalized Schatten `p`-norm
  `‖A‖_{S_p} = (N⁻¹ ∑ᵢ σᵢ(A)^p)^{1/p}` (Definition 1, `main.tex:283-287`), built on
  `PaperLib.Matrix.OrderedSVD.schattenNorm`.
* `Papers.arxiv_2206_11506.MixedQuantumOp`: finite linear combinations
  `Ũ = ∑_κ α_κ U_κ` of unitary matrices with `∑_κ ‖α_κ‖ ≤ 1` (`main.tex:272, 447-450`).
* `Papers.arxiv_2206_11506.pureStateFidelity`: pure-state fidelity `‖⟪ψ₁, ψ₂⟫_ℂ‖²`
  (`main.tex:282`), bridged to `Cslib.Quantum.rootFidelity`.
* `Papers.arxiv_2206_11506.uniformPureStateMeasure`: the uniform probability measure on the
  complex unit sphere `∂B_{ℂ^N}(0, 1)`, built on `TauCeti.Probability.uniformSphereMeasure`.
* `Papers.arxiv_2206_11506.IsPureStateSimilar`,
  `Papers.arxiv_2206_11506.IsMixedPureStateSimilar`: pure-state `(ε, δ)`-similarity for
  unitary and mixed quantum operations (Definition 2, `main.tex:289-293, 603-604`).
* `Papers.arxiv_2206_11506.uniformPiMeasure`, `Papers.arxiv_2206_11506.iidUniformPiMeasure`:
  the uniform distribution `Uni[-π, π]` and its `m`-fold i.i.d. product measure.

## Main results

* `Papers.arxiv_2206_11506.normalizedSchattenNorm_two_eq_frobenius_div_sqrt` and
  `Papers.arxiv_2206_11506.normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div`.
* `Papers.arxiv_2206_11506.pureStateFidelity_eq_sq_rootFidelity`: equivalence with density-matrix
  fidelity on unit states.
* `Papers.arxiv_2206_11506.integral_sq_norm_toEuclideanLin_uniformPureStateMeasure`: spherical
  expectation `𝔼_{ψ} ‖A ψ‖² = ‖A‖_{S_2}²`.
* `Papers.arxiv_2206_11506.hoeffding_iid_real_abs_ge`,
  `Papers.arxiv_2206_11506.hoeffding_iid_real_lower_le`, and
  `Papers.arxiv_2206_11506.hoeffding_iid_complex_norm_ge`: i.i.d. Chernoff-Hoeffding bounds
  (`main.tex:294-300`).
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### Normalized Schatten `p`-Norm (Definition 1, `main.tex:283-287`) -/

/-- The normalized Schatten `p`-norm of `A ∈ ℂ^{N × M}`:
`‖A‖_{S_p} = ((∑_i σ_i(A)^p) / N)^{1/p}` (Definition 1, `main.tex:283-287`). -/
noncomputable def normalizedSchattenNorm {N M : ℕ} (p : ℝ) (A : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  ((∑ k : Fin (min N M), (Matrix.OrderedSVD.singVal A k) ^ p) / (N : ℝ)) ^ (1 / p)

/-- The normalized Schatten `p`-norm is nonnegative. -/
theorem normalizedSchattenNorm_nonneg {N M : ℕ} (p : ℝ) (A : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ normalizedSchattenNorm p A := by
  unfold normalizedSchattenNorm
  refine Real.rpow_nonneg (div_nonneg ?_ (Nat.cast_nonneg N)) _
  exact Finset.sum_nonneg fun k _ ↦
    Real.rpow_nonneg (Matrix.OrderedSVD.singVal_nonneg A k) p

/-- Relation between `normalizedSchattenNorm` and `PaperLib.Matrix.OrderedSVD.schattenNorm`:
`‖A‖_{S_p} = ‖A‖_p / N^{1/p}`. -/
theorem normalizedSchattenNorm_eq_schattenNorm_div {N M : ℕ} (p : ℝ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm p A =
      Matrix.OrderedSVD.schattenNorm p A / (N : ℝ) ^ (1 / p) := by
  unfold normalizedSchattenNorm
  rw [Matrix.OrderedSVD.schattenNorm_def]
  exact Real.div_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Matrix.OrderedSVD.singVal_nonneg A k) p)
    (Nat.cast_nonneg N) (1 / p)

/-- The normalized Schatten `2`-norm equals the Frobenius norm divided by `√N`
(`main.tex:286`). -/
theorem normalizedSchattenNorm_two_eq_frobenius_div_sqrt {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm 2 A = ‖A‖ / Real.sqrt (N : ℝ) := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div,
    Matrix.OrderedSVD.schattenNorm_two_eq_frobenius_norm, Real.sqrt_eq_rpow]

/-- The squared normalized Schatten `2`-norm equals `(∑_k σ_k(A)^2) / N`. -/
theorem normalizedSchattenNorm_two_sq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm 2 A ^ 2 =
      (∑ k : Fin (min N M), Matrix.OrderedSVD.singVal A k ^ 2) / (N : ℝ) := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div, div_pow,
    Matrix.OrderedSVD.schattenNorm_two_sq, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- The squared normalized Schatten `2`-norm equals `Re(Tr(Aᴴ * A)) / N`. -/
theorem normalizedSchattenNorm_two_sq_eq_re_trace_conjTranspose_mul_div {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm 2 A ^ 2 = (Aᴴ * A).trace.re / (N : ℝ) := by
  rw [normalizedSchattenNorm_two_sq,
    Matrix.OrderedSVD.sum_sq_singVal_eq_re_trace_conjTranspose_mul]
  rfl

/-- The squared normalized Schatten `2`-norm equals `Re(Tr(A * Aᴴ)) / N` (`main.tex:423`). -/
theorem normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm 2 A ^ 2 = (A * Aᴴ).trace.re / (N : ℝ) := by
  rw [normalizedSchattenNorm_two_sq_eq_re_trace_conjTranspose_mul_div, Matrix.trace_mul_comm]

/-- The normalized Schatten `2`-norm equals `√(Re(Tr(A * Aᴴ)) / N)` (`main.tex:423`). -/
theorem normalizedSchattenNorm_two_eq_sqrt_re_trace_mul_conjTranspose_div {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm 2 A = Real.sqrt ((A * Aᴴ).trace.re / (N : ℝ)) := by
  rw [← normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div,
    Real.sqrt_sq (normalizedSchattenNorm_nonneg 2 A)]

/-- For `0 < p` and `0 < N`, the normalized Schatten `p`-norm of `0` is `0`. -/
theorem normalizedSchattenNorm_zero {N M : ℕ} {p : ℝ} (hp : 0 < p) :
    normalizedSchattenNorm p (0 : Matrix (Fin N) (Fin M) ℂ) = 0 := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div, Matrix.OrderedSVD.schattenNorm_zero hp,
    zero_div]

/-- For `0 < p` and `0 < N`, `‖A‖_{S_p} = 0 ↔ A = 0`. -/
theorem normalizedSchattenNorm_eq_zero_iff {N M : ℕ} (hN : 0 < N) {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm p A = 0 ↔ A = 0 := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div, div_eq_zero_iff]
  have hNp : (N : ℝ) ^ (1 / p) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  rw [Matrix.OrderedSVD.schattenNorm_eq_zero_iff hp]
  exact ⟨fun h ↦ h.resolve_right hNp, fun h ↦ Or.inl h⟩

/-- Positive homogeneity of the normalized Schatten `p`-norm (`0 < p`). -/
theorem normalizedSchattenNorm_smul {N M : ℕ} {p : ℝ} (hp : 0 < p) (c : ℂ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm p (c • A) = ‖c‖ * normalizedSchattenNorm p A := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div, normalizedSchattenNorm_eq_schattenNorm_div,
    Matrix.OrderedSVD.schattenNorm_smul hp, mul_div_assoc]

/-- Triangle inequality for the normalized Schatten `p`-norm (`1 ≤ p`). -/
theorem normalizedSchattenNorm_add_le {N M : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B : Matrix (Fin N) (Fin M) ℂ) :
    normalizedSchattenNorm p (A + B) ≤
      normalizedSchattenNorm p A + normalizedSchattenNorm p B := by
  rw [normalizedSchattenNorm_eq_schattenNorm_div, normalizedSchattenNorm_eq_schattenNorm_div,
    normalizedSchattenNorm_eq_schattenNorm_div, ← add_div]
  exact div_le_div_of_nonneg_right (Matrix.OrderedSVD.schattenNorm_add_le hp A B)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- Every unitary matrix on a nonempty finite space has normalized Schatten `2`-norm `1`. -/
theorem normalizedSchattenNorm_two_unitary {N : ℕ} (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    normalizedSchattenNorm 2 (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  have hsq : normalizedSchattenNorm 2 (U : Matrix (Fin N) (Fin N) ℂ) ^ 2 = 1 := by
    rw [normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div]
    have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [hUU, Matrix.trace_one, Fintype.card_fin]
    simp [ne_of_gt (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hnn := normalizedSchattenNorm_nonneg 2 (U : Matrix (Fin N) (Fin N) ℂ)
  nlinarith

/-! ### Mixed Quantum Operations (`main.tex:272, 447-450`) -/

/-- A mixed quantum operation `Ũ = ∑_{κ=1}^K α_κ U_κ` where each `U_κ ∈ U(N)` is a unitary
matrix and `∑_κ ‖α_κ‖ ≤ 1` (`main.tex:272, 447-450`). -/
@[ext] structure MixedQuantumOp (N K : ℕ) where
  /-- Scalar combination weights `α_κ ∈ ℂ`. -/
  coeff : Fin K → ℂ
  /-- Constituent unitary quantum operations `U_κ ∈ U(N)`. -/
  unitary : Fin K → Matrix.unitaryGroup (Fin N) ℂ
  /-- Normalization condition `∑_κ |α_κ| ≤ 1`. -/
  sum_norm_le_one : ∑ κ : Fin K, ‖coeff κ‖ ≤ 1

namespace MixedQuantumOp

/-- Underlying `N × N` complex matrix `∑_κ α_κ U_κ` of a mixed quantum operation. -/
noncomputable def toMatrix {N K : ℕ} (U : MixedQuantumOp N K) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ κ : Fin K, U.coeff κ • (U.unitary κ : Matrix (Fin N) (Fin N) ℂ)

/-- Entrywise expansion of `U.toMatrix`. -/
theorem toMatrix_apply {N K : ℕ} (U : MixedQuantumOp N K) (i j : Fin N) :
    U.toMatrix i j = ∑ κ : Fin K, U.coeff κ * (U.unitary κ : Matrix (Fin N) (Fin N) ℂ) i j := by
  simp [toMatrix, Matrix.sum_apply]

/-- Bilinear expansion of `U.toMatrix * U.toMatrixᴴ`. -/
theorem toMatrix_mul_conjTranspose {N K : ℕ} (U : MixedQuantumOp N K) :
    U.toMatrix * U.toMatrixᴴ =
      ∑ κ₁ : Fin K, ∑ κ₂ : Fin K,
        (U.coeff κ₁ * star (U.coeff κ₂)) •
          ((U.unitary κ₁ : Matrix (Fin N) (Fin N) ℂ) *
            (U.unitary κ₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
  rw [toMatrix, Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ₂ _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- Any unitary matrix acts isometrically on `EuclideanSpace ℂ (Fin N)`. -/
theorem norm_toEuclideanLin_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have h1 :
        ((‖Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ‖ ^ 2 : ℝ) : ℂ) =
          ⟪Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ,
            Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ⟫_ℂ := by
      simp
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by
      simp
    rw [h1, h2]
    have hadj :
        ⟪Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ,
          Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ⟫_ℂ =
        ⟪ψ, Matrix.toEuclideanLin ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          (U : Matrix (Fin N) (Fin N) ℂ)) ψ⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      congr 1
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hadj, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
    simp [Matrix.toEuclideanLin]
  have h1 : 0 ≤ ‖Matrix.toEuclideanLin (U : Matrix (Fin N) (Fin N) ℂ) ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- A mixed quantum operation is a contraction on `EuclideanSpace ℂ (Fin N)`:
`‖Ũ ψ‖ ≤ ‖ψ‖`. -/
theorem norm_toEuclideanLin_le {N K : ℕ} (U : MixedQuantumOp N K)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin U.toMatrix ψ‖ ≤ ‖ψ‖ := by
  have hlin : Matrix.toEuclideanLin U.toMatrix ψ =
      ∑ κ : Fin K, U.coeff κ •
        Matrix.toEuclideanLin (U.unitary κ : Matrix (Fin N) (Fin N) ℂ) ψ := by
    simp [toMatrix, map_sum, LinearMap.sum_apply, map_smul]
  rw [hlin]
  calc
    ‖∑ κ : Fin K, U.coeff κ •
        Matrix.toEuclideanLin (U.unitary κ : Matrix (Fin N) (Fin N) ℂ) ψ‖
      ≤ ∑ κ : Fin K, ‖U.coeff κ •
          Matrix.toEuclideanLin (U.unitary κ : Matrix (Fin N) (Fin N) ℂ) ψ‖ := norm_sum_le _ _
    _ = ∑ κ : Fin K, ‖U.coeff κ‖ * ‖ψ‖ := by
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [norm_smul, norm_toEuclideanLin_unitary]
    _ = (∑ κ : Fin K, ‖U.coeff κ‖) * ‖ψ‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right U.sum_norm_le_one (norm_nonneg ψ)
    _ = ‖ψ‖ := one_mul _

/-- The conjugate transpose of a mixed quantum operation is also a contraction:
`‖Ũᴴ ψ‖ ≤ ‖ψ‖`. -/
theorem norm_conjTranspose_toEuclideanLin_le {N K : ℕ} (U : MixedQuantumOp N K)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin U.toMatrixᴴ ψ‖ ≤ ‖ψ‖ := by
  let Uadj : MixedQuantumOp N K :=
    { coeff := fun κ ↦ star (U.coeff κ)
      unitary := fun κ ↦ star (U.unitary κ)
      sum_norm_le_one := by
        simpa [norm_star] using U.sum_norm_le_one }
  have hmat : Uadj.toMatrix = U.toMatrixᴴ := by
    simp [Uadj, toMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.star_eq_conjTranspose]
  rw [← hmat]
  exact Uadj.norm_toEuclideanLin_le ψ

/-- For any unit vector `ψ` and mixed quantum operation `Ũ`,
`⟪ψ, Ũ Ũᴴ ψ⟫_ℂ = (‖Ũᴴ ψ‖² : ℂ)` and its real part lies in `[0, 1]`. -/
theorem inner_mul_conjTranspose_eq_norm_sq {N K : ℕ} (U : MixedQuantumOp N K)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ⟪ψ, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) ψ⟫_ℂ =
      (‖Matrix.toEuclideanLin U.toMatrixᴴ ψ‖ ^ 2 : ℂ) := by
  have hcomp : Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) ψ =
      Matrix.toEuclideanLin U.toMatrix (Matrix.toEuclideanLin U.toMatrixᴴ ψ) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, ← LinearMap.adjoint_inner_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp

/-- For any unit vector `ψ` (`‖ψ‖ = 1`), `Re(⟪ψ, Ũ Ũᴴ ψ⟫_ℂ) ∈ [0, 1]`. -/
theorem re_inner_mul_conjTranspose_mem_Icc {N K : ℕ} (U : MixedQuantumOp N K)
    {ψ : EuclideanSpace ℂ (Fin N)} (hψ : ‖ψ‖ = 1) :
    (⟪ψ, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) ψ⟫_ℂ).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [inner_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨sq_nonneg _, ?_⟩
  have hle : ‖Matrix.toEuclideanLin U.toMatrixᴴ ψ‖ ≤ 1 := by
    simpa [hψ] using U.norm_conjTranspose_toEuclideanLin_le ψ
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U.toMatrixᴴ ψ)]

/-- Every unitary operation embeds as a 1-term mixed quantum operation. -/
noncomputable def ofUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) : MixedQuantumOp N 1 where
  coeff := fun _ ↦ 1
  unitary := fun _ ↦ U
  sum_norm_le_one := by simp

@[simp] theorem toMatrix_ofUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (ofUnitary U).toMatrix = (U : Matrix (Fin N) (Fin N) ℂ) := by
  simp [ofUnitary, toMatrix]

/-- The scaled difference `(1 / 2) • (U₁ - U₂)` as a valid 2-term mixed quantum operation
satisfying `|1/2| + |-1/2| = 1 ≤ 1`. -/
noncomputable def halfSub {N : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) :
    MixedQuantumOp N 2 where
  coeff := ![((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ)]
  unitary := ![U₁, U₂]
  sum_norm_le_one := by
    simp [Fin.sum_univ_two]
    norm_num

theorem toMatrix_halfSub {N : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) :
    (halfSub U₁ U₂).toMatrix =
      ((1 / 2 : ℝ) : ℂ) • ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) := by
  simp [halfSub, toMatrix, Fin.sum_univ_two, sub_eq_add_neg, smul_add]

end MixedQuantumOp

/-! ### Pure-State Fidelity & Uniform Pure-State Measure (`main.tex:280-293`) -/

/-- Pure-state fidelity `ℱ(|ψ₁⟩, |ψ₂⟩) = |⟨ψ₁ | ψ₂⟩|²` (`main.tex:282`). -/
noncomputable def pureStateFidelity {N : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2

/-- Pure-state fidelity is nonnegative. -/
theorem pureStateFidelity_nonneg {N : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) :
    0 ≤ pureStateFidelity ψ₁ ψ₂ :=
  sq_nonneg _

/-- Cauchy-Schwarz upper bound `ℱ(ψ₁, ψ₂) ≤ ‖ψ₁‖² ‖ψ₂‖²`. -/
theorem pureStateFidelity_le_mul_norm_sq {N : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) :
    pureStateFidelity ψ₁ ψ₂ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 := by
  unfold pureStateFidelity
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ₁ ψ₂) 2

/-- Pure-state fidelity of vectors of norm at most `1` is at most `1`. -/
theorem pureStateFidelity_le_one {N : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)}
    (h₁ : ‖ψ₁‖ ≤ 1) (h₂ : ‖ψ₂‖ ≤ 1) :
    pureStateFidelity ψ₁ ψ₂ ≤ 1 := by
  have h := pureStateFidelity_le_mul_norm_sq ψ₁ ψ₂
  have h1sq : ‖ψ₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ψ₁]
  have h2sq : ‖ψ₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ψ₂]
  nlinarith [sq_nonneg ‖ψ₁‖, sq_nonneg ‖ψ₂‖]

/-- Pure-state fidelity is bounded below by the squared real part of the inner product. -/
theorem re_inner_sq_le_pureStateFidelity {N : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) :
    (⟪ψ₁, ψ₂⟫_ℂ).re ^ 2 ≤ pureStateFidelity ψ₁ ψ₂ := by
  unfold pureStateFidelity
  have h : |(⟪ψ₁, ψ₂⟫_ℂ).re| ≤ ‖⟪ψ₁, ψ₂⟫_ℂ‖ := Complex.abs_re_le_norm _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Any unit vector has pure-state fidelity `1` with itself. -/
theorem pureStateFidelity_self_of_norm_eq_one {N : ℕ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : ‖ψ‖ = 1) : pureStateFidelity ψ ψ = 1 := by
  unfold pureStateFidelity
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]
  simp

/-- Continuity of `pureStateFidelity` composed with continuous state-valued maps. -/
@[fun_prop]
theorem continuous_pureStateFidelity {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f g : α → EuclideanSpace ℂ (Fin N)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ pureStateFidelity (f a) (g a)) :=
  Continuous.pow (Continuous.norm (hf.inner hg)) 2

/-- For pure states `ρ₁ = |ψ₁⟩⟨ψ₁|` and `ρ₂ = |ψ₂⟩⟨ψ₂|`, `pureStateFidelity ψ₁ ψ₂` agrees with
squared `Cslib.Quantum.rootFidelity` (`main.tex:281-282`). -/
theorem pureStateFidelity_eq_sq_rootFidelity {N : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) :
    pureStateFidelity ψ₁ ψ₂ =
      Cslib.Quantum.rootFidelity (Cslib.Quantum.pureState ψ₁) (Cslib.Quantum.pureState ψ₂) ^ 2 := by
  let lift (ψ : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N × Unit) :=
    WithLp.toLp 2 (fun p ↦ ψ.ofLp p.1)
  have hpt (ψ : EuclideanSpace ℂ (Fin N)) :
      Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (lift ψ)) =
        Cslib.Quantum.pureState ψ := by
    ext i j
    simp [lift, Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.pureState_apply]
  have hcross := Cslib.Quantum.traceNorm_coefficients_cross (lift ψ₁) (lift ψ₂)
  rw [hpt ψ₁, hpt ψ₂] at hcross
  have hmat :
      (Cslib.Quantum.coefficients (lift ψ₁))ᴴ * Cslib.Quantum.coefficients (lift ψ₂) =
        Matrix.of (fun (_ _ : Unit) ↦ ⟪ψ₁, ψ₂⟫_ℂ) := by
    ext a b
    cases a; cases b
    simp [lift, Cslib.Quantum.coefficients, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hmat] at hcross
  have htn : (Matrix.of (fun (_ _ : Unit) ↦ ⟪ψ₁, ψ₂⟫_ℂ)).traceNorm = ‖⟪ψ₁, ψ₂⟫_ℂ‖ := by
    let z : ℂ := ⟪ψ₁, ψ₂⟫_ℂ
    let M : Matrix Unit Unit ℂ := Matrix.of (fun _ _ ↦ z)
    rcases Matrix.traceNorm_eq_max_re_trace M with ⟨U, hU, hmax, hle⟩
    have hU_norm : ‖U () ()‖ = 1 := by
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) ()) ()
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton] at h1
      have hnsq : ‖U () ()‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re h1
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.one_re] at hre
        exact hre
      nlinarith [norm_nonneg (U () ())]
    have hupper : M.traceNorm ≤ ‖z‖ := by
      rw [← hmax]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.univ_unique, Finset.sum_singleton, M, Matrix.of_apply]
      calc
        (star (U () ()) * z).re ≤ ‖star (U () ()) * z‖ := Complex.re_le_norm _
        _ = ‖U () ()‖ * ‖z‖ := by rw [norm_mul, norm_star]
        _ = ‖z‖ := by rw [hU_norm, one_mul]
    have hlower : ‖z‖ ≤ M.traceNorm := by
      by_cases hz : z = 0
      · have h0 := hle (1 : Matrix Unit Unit ℂ) (one_mem _)
        rw [hmax] at h0
        simpa [M, hz, Matrix.trace] using h0
      · let u : ℂ := z / (‖z‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          simp [u, div_self (norm_ne_zero_iff.mpr hz)]
        let V : Matrix Unit Unit ℂ := Matrix.of (fun _ _ ↦ u)
        have hV : V ∈ Matrix.unitaryGroup Unit ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext a b; cases a; cases b
          simp [V, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.mul_conj', hu_norm]
        have hleV := hle V hV
        rw [hmax] at hleV
        have htrV : (Vᴴ * M).trace.re = ‖z‖ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Finset.univ_unique, Finset.sum_singleton, V, M, Matrix.of_apply, u, star_div₀,
            Complex.star_def, Complex.conj_ofReal]
          have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnz,
            Complex.ofReal_re]
        linarith
    exact le_antisymm hupper hlower
  rw [← hcross, htn]
  rfl

/-- The uniform probability measure `𝒥 = Uni[∂B_{ℂ^N}(0, 1)]` on unit vectors of `ℂ^N`,
instantiating `TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def uniformPureStateMeasure (N : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))

/-- For `N > 0`, `uniformPureStateMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_uniformPureStateMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformPureStateMeasure N) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin N)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, ?_⟩
    intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v.ofLp ⟨0, NeZero.pos N⟩) h
    simp at this
  exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

/-- The real dimension of `EuclideanSpace ℂ (Fin N)` is `2 * N`. -/
theorem finrank_real_euclideanSpace_complex (N : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
  have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin N))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h
  exact h.symm

/-- For any vector `w ∈ ℂ^N` and `N > 0`,
`𝔼_{ψ ∼ 𝒥} |⟨w, ψ⟩|² = ‖w‖² / N`. -/
theorem integral_sq_norm_inner_uniformPureStateMeasure {N : ℕ} [NeZero N]
    (w : EuclideanSpace ℂ (Fin N)) :
    ∫ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      ‖⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ‖ ^ 2 ∂uniformPureStateMeasure N =
      ‖w‖ ^ 2 / (N : ℝ) := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  have hreal_inner : ∀ (u v : EuclideanSpace ℂ (Fin N)),
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
    intro u v
    simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, Complex.mul_re]
  have hdecomp :
      ∀ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
        ‖⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ‖ ^ 2 =
          ⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ * ⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ +
          ⟪Complex.I • w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ *
            ⟪Complex.I • w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ := by
    intro ψ
    have hre : ⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ = (⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ).re :=
      hreal_inner w ψ
    have him : ⟪Complex.I • w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ =
        (⟪w, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ).im := by
      rw [hreal_inner, inner_smul_left]
      simp
    rw [hre, him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp_rw [hdecomp]
  have hint (u : EuclideanSpace ℂ (Fin N)) :
      Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ⟪u, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ * ⟪u, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ)
        (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ⟪u, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ * ⟪u, (ψ : EuclideanSpace ℂ (Fin N))⟫_ℝ) :=
      (continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hint w) (hint (Complex.I • w))]
  unfold uniformPureStateMeasure
  rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure w w,
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure
      (Complex.I • w) (Complex.I • w),
    finrank_real_euclideanSpace_complex, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_smul, Complex.norm_I, one_mul]
  push_cast
  ring

/-- For any matrix `A ∈ ℂ^{N × N}` and `N > 0`,
`𝔼_{ψ ∼ 𝒥} ‖A ψ‖² = ‖A‖_{S_2}²`. -/
theorem integral_sq_norm_toEuclideanLin_uniformPureStateMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      ‖Matrix.toEuclideanLin A (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 ∂uniformPureStateMeasure N =
      normalizedSchattenNorm 2 A ^ 2 := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  have hexpand :
      ∀ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
        ‖Matrix.toEuclideanLin A (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
          ∑ i : Fin N, ‖⟪WithLp.toLp 2 (fun j ↦ star (A i j)),
            (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ‖ ^ 2 := by
    intro ψ
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp [Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec,
      dotProduct, mul_comm]
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp_rw [integral_sq_norm_inner_uniformPureStateMeasure]
    rw [← Finset.sum_div, normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_conj', ← Complex.ofReal_pow]
  · intro i _
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ‖⟪WithLp.toLp 2 (fun j ↦ star (A i j)),
          (ψ : EuclideanSpace ℂ (Fin N))⟫_ℂ‖ ^ 2) :=
      ((continuous_const.inner continuous_subtype_val).norm).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pure-state `(ε, δ)`-similarity for unitary quantum operations
(Definition 2, `main.tex:289-293, 565-567`):
`ℙ_{ψ ∼ 𝒥}(ℱ(U₁ ψ, U₂ ψ) ≥ 1 - ε) ≥ 1 - δ`. -/
def IsPureStateSimilar {N : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) (ε δ : ℝ) : Prop :=
  1 - δ ≤ (uniformPureStateMeasure N).real
    {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      1 - ε ≤ pureStateFidelity
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)}

/-- Characterization of `IsPureStateSimilar` as a lower probability bound on the unit sphere. -/
theorem isPureStateSimilar_iff {N : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) (ε δ : ℝ) :
    IsPureStateSimilar U₁ U₂ ε δ ↔
      1 - δ ≤ (uniformPureStateMeasure N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          1 - ε ≤ pureStateFidelity
            (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
            (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)} := by
  unfold IsPureStateSimilar
  rfl

/-- The mean squared output norm `τ = 𝔼_{ψ ∼ 𝒥} ((‖Ũ₁ ψ‖² + ‖Ũ₂ ψ‖²) / 2)` for two mixed
quantum operations (`main.tex:604, 607`). -/
noncomputable def mixedSizeParam {N K₁ K₂ : ℕ}
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) : ℝ :=
  ∫ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
    (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
      ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2
    ∂uniformPureStateMeasure N

/-- Integral representation of `mixedSizeParam`. -/
theorem integral_avg_sq_norm_eq_mixedSizeParam {N K₁ K₂ : ℕ}
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) :
    ∫ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2
      ∂uniformPureStateMeasure N = mixedSizeParam U₁ U₂ := by
  unfold mixedSizeParam
  rfl

/-- Closed form `τ = (‖Ũ₁‖_{S_2}² + ‖Ũ₂‖_{S_2}²) / 2` for `mixedSizeParam`. -/
theorem mixedSizeParam_eq_avg_schatten_sq {N K₁ K₂ : ℕ} [NeZero N]
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) :
    mixedSizeParam U₁ U₂ =
      (normalizedSchattenNorm 2 U₁.toMatrix ^ 2 +
        normalizedSchattenNorm 2 U₂.toMatrix ^ 2) / 2 := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  unfold mixedSizeParam
  have hint (A : Matrix (Fin N) (Fin N) ℂ) :
      Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ‖Matrix.toEuclideanLin A (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2)
        (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ‖Matrix.toEuclideanLin A (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) :=
      (((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
        continuous_subtype_val).norm).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_div, integral_add (hint U₁.toMatrix) (hint U₂.toMatrix),
    integral_sq_norm_toEuclideanLin_uniformPureStateMeasure,
    integral_sq_norm_toEuclideanLin_uniformPureStateMeasure]

/-- `mixedSizeParam` lies in `[0, 1]` for mixed quantum operations. -/
theorem mixedSizeParam_mem_Icc {N K₁ K₂ : ℕ} [NeZero N]
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) :
    mixedSizeParam U₁ U₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  unfold mixedSizeParam
  have hle : ∀ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2 ∈
        Set.Icc (0 : ℝ) 1 := by
    intro ψ
    have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
    have h1 := U₁.norm_toEuclideanLin_le ψ
    have h2 := U₂.norm_toEuclideanLin_le ψ
    rw [hψ] at h1 h2
    refine ⟨by positivity, ?_⟩
    have h1sq : ‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N)))]
    have h2sq : ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N)))]
    linarith
  have hint : Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2)
      (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
          ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2) :=
      (((((Matrix.toEuclideanLin U₁.toMatrix).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2).add
        ((((Matrix.toEuclideanLin U₂.toMatrix).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2)).div_const 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_nonneg fun ψ ↦ (hle ψ).1, ?_⟩
  calc
    ∫ ψ, (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2
      ∂uniformPureStateMeasure N
      ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1, (1 : ℝ)
        ∂uniformPureStateMeasure N :=
        integral_mono hint (integrable_const 1) fun ψ ↦ (hle ψ).2
    _ = 1 := by simp

/-- Pure-state `(ε, δ)`-similarity for mixed quantum operations (`main.tex:603-604`):
`ℙ_{ψ ∼ 𝒥}(ℱ(Ũ₁ ψ, Ũ₂ ψ) ≥ τ² - ε) ≥ 1 - δ`. -/
def IsMixedPureStateSimilar {N K₁ K₂ : ℕ}
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) (ε δ : ℝ) : Prop :=
  1 - δ ≤ (uniformPureStateMeasure N).real
    {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      mixedSizeParam U₁ U₂ ^ 2 - ε ≤ pureStateFidelity
        (Matrix.toEuclideanLin U₁.toMatrix ψ)
        (Matrix.toEuclideanLin U₂.toMatrix ψ)}

/-- Characterization of `IsMixedPureStateSimilar` as a lower probability bound on the sphere. -/
theorem isMixedPureStateSimilar_iff {N K₁ K₂ : ℕ}
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) (ε δ : ℝ) :
    IsMixedPureStateSimilar U₁ U₂ ε δ ↔
      1 - δ ≤ (uniformPureStateMeasure N).real
        {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          mixedSizeParam U₁ U₂ ^ 2 - ε ≤ pureStateFidelity
            (Matrix.toEuclideanLin U₁.toMatrix ψ)
            (Matrix.toEuclideanLin U₂.toMatrix ψ)} := by
  unfold IsMixedPureStateSimilar
  rfl

/-! ### Uniform Measure `Uni[-π, π]` and Chernoff-Hoeffding Inequalities (`main.tex:294-300`) -/

/-- The uniform probability distribution `𝒟 = Uni[-π, π]` on `ℝ`. -/
noncomputable def uniformPiMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (-Real.pi) Real.pi)

/-- The `m`-fold i.i.d. product measure `𝒟^{⊗ m}` on `Fin m → ℝ`. -/
noncomputable def iidUniformPiMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ uniformPiMeasure

/-- `uniformPiMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformPiMeasure : IsProbabilityMeasure uniformPiMeasure := by
  unfold uniformPiMeasure
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]
    simp [ENNReal.ofReal_eq_zero, Real.pi_pos]
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- `iidUniformPiMeasure m` is a probability measure. -/
instance isProbabilityMeasure_iidUniformPiMeasure (m : ℕ) :
    IsProbabilityMeasure (iidUniformPiMeasure m) := by
  unfold iidUniformPiMeasure
  infer_instance

/-- Expectation under `uniformPiMeasure` is `(2π)⁻¹ ∫_{-π}^{π} f(θ) dθ`. -/
theorem integral_uniformPiMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ θ, f θ ∂uniformPiMeasure = (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f θ := by
  unfold uniformPiMeasure ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Icc]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo]

/-- One-sided upper Chernoff-Hoeffding inequality for i.i.d. bounded real random variables. -/
theorem hoeffding_iid_real_upper_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {f : Ω → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab : a < b) (hbound : ∀ ω, f ω ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {ω | ε ≤ (∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let P : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  let X : Fin m → (Fin m → Ω) → ℝ := fun i ω ↦ f (ω i) - ∫ x, f x ∂μ
  have hindep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ (hf.sub_const _).aemeasurable)
  have hsub1 : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) ((‖b - a‖₊ / 2) ^ 2) μ :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf.aemeasurable
      (Filter.Eventually.of_forall hbound)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (X i) ((‖b - a‖₊ / 2) ^ 2) P := by
    intro i _
    have hmp : MeasurePreserving (Function.eval i) P μ :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i
    have hid : IdentDistrib (fun x ↦ f x - ∫ y, f y ∂μ) (X i) μ P :=
      { aemeasurable_fst := (hf.sub_const _).aemeasurable
        aemeasurable_snd := ((hf.sub_const _).comp (measurable_pi_apply i)).aemeasurable
        map_eq := by
          change μ.map (fun x ↦ f x - ∫ y, f y ∂μ) =
            P.map ((fun x ↦ f x - ∫ y, f y ∂μ) ∘ Function.eval i)
          rw [← Measure.map_map (hf.sub_const _) (measurable_pi_apply i), hmp.map_eq] }
    exact hsub1.congr_identDistrib hid
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hset : {ω : Fin m → Ω | ε ≤ (∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ} =
      {ω : Fin m → Ω | (m : ℝ) * ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_left h hm_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne'] at this
      exact this
    · rw [le_sub_iff_add_le, le_div_iff₀' hm_pos]
      linarith
  rw [hset]
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep hsub (mul_nonneg hm_pos.le hε)
  refine htail.trans_eq ?_
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnn : (‖b - a‖₊ : ℝ) = b - a := by
    simp [Real.norm_of_nonneg hba.le]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn]
  field_simp [hba.ne', hm_pos.ne']

/-- One-sided lower Chernoff-Hoeffding inequality for i.i.d. bounded real random variables. -/
theorem hoeffding_iid_real_lower_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {f : Ω → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab : a < b) (hbound : ∀ ω, f ω ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {ω | (∑ i : Fin m, f (ω i)) / (m : ℝ) ≤ (∫ x, f x ∂μ) - ε} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hneg_bound : ∀ ω, (-f ω) ∈ Set.Icc (-b) (-a) := fun ω ↦ by
    have h := hbound ω
    exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩
  have hup := hoeffding_iid_real_upper_le μ hm hf.neg (neg_lt_neg hab) hneg_bound hε
  have hset : {ω : Fin m → Ω | (∑ i : Fin m, f (ω i)) / (m : ℝ) ≤ (∫ x, f x ∂μ) - ε} =
      {ω : Fin m → Ω | ε ≤ (∑ i : Fin m, -f (ω i)) / (m : ℝ) - ∫ x, -f x ∂μ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, neg_div, integral_neg, sub_neg_eq_add]
    constructor <;> intro h <;> linarith
  rw [hset]
  convert hup using 2
  ring

/-- Two-sided Chernoff-Hoeffding inequality for i.i.d. bounded real random variables
(`main.tex:294-299`). -/
theorem hoeffding_iid_real_abs_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {f : Ω → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab : a < b) (hbound : ∀ ω, f ω ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {ω | ε ≤ |(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let P : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  let S₁ := {ω : Fin m → Ω | ε ≤ (∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ}
  let S₂ := {ω : Fin m → Ω | (∑ i : Fin m, f (ω i)) / (m : ℝ) ≤ (∫ x, f x ∂μ) - ε}
  have hsub : {ω : Fin m → Ω | ε ≤ |(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ|} ⊆
      S₁ ∪ S₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have h1 := hoeffding_iid_real_upper_le μ hm hf hab hbound hε
  have h2 := hoeffding_iid_real_lower_le μ hm hf hab hbound hε
  calc
    P.real {ω | ε ≤ |(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ|}
      ≤ P.real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ P.real S₁ + P.real S₂ := measureReal_union_le S₁ S₂
    _ ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- Two-sided Chernoff-Hoeffding inequality for i.i.d. bounded complex random variables
via the `ε / √2` real/imaginary split (`main.tex:419`). -/
theorem hoeffding_iid_complex_norm_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {f : Ω → ℂ} (hf : Measurable f)
    {a b : ℝ} (hab : a < b)
    (hre : ∀ ω, (f ω).re ∈ Set.Icc a b) (him : ∀ ω, (f ω).im ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {ω | ε ≤ ‖(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ‖} ≤
      4 * Real.exp (-(m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let P : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  have hint : Integrable f μ := by
    have hbd : ∀ ω, ‖f ω‖ ≤ max |a| |b| + max |a| |b| := by
      intro ω
      have h1 : |(f ω).re| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [(hre ω).1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [(hre ω).2, le_abs_self b, le_max_right |a| |b|]⟩
      have h2 : |(f ω).im| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [(him ω).1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [(him ω).2, le_abs_self b, le_max_right |a| |b|]⟩
      exact (Complex.norm_le_abs_re_add_abs_im (f ω)).trans (add_le_add h1 h2)
    exact Integrable.of_bound hf.aestronglyMeasurable (max |a| |b| + max |a| |b|)
      (Filter.Eventually.of_forall hbd)
  have hre_int : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  have him_int : (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
    (Complex.imCLM.integral_comp_comm hint).symm
  let S_re := {ω : Fin m → Ω | ε / Real.sqrt 2 ≤
    |(∑ i : Fin m, (f (ω i)).re) / (m : ℝ) - ∫ x, (f x).re ∂μ|}
  let S_im := {ω : Fin m → Ω | ε / Real.sqrt 2 ≤
    |(∑ i : Fin m, (f (ω i)).im) / (m : ℝ) - ∫ x, (f x).im ∂μ|}
  have hsub : {ω : Fin m → Ω | ε ≤ ‖(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ‖} ⊆
      S_re ∪ S_im := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, S_re, S_im] at hnot
    rcases hnot with ⟨h1, h2⟩
    let z : ℂ := (∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ
    have hzre : z.re = (∑ i : Fin m, (f (ω i)).re) / (m : ℝ) - ∫ x, (f x).re ∂μ := by
      simp [z, hre_int]
    have hzim : z.im = (∑ i : Fin m, (f (ω i)).im) / (m : ℝ) - ∫ x, (f x).im ∂μ := by
      simp [z, him_int]
    have hsq1 : z.re ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs, hzre]
      exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide)
    have hsq2 : z.im ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs, hzim]
      exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by decide)
    have hnsq : ‖z‖ ^ 2 < ε ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsum : z.re * z.re + z.im * z.im < (ε / Real.sqrt 2) ^ 2 + (ε / Real.sqrt 2) ^ 2 := by
        nlinarith
      have hrhs : (ε / Real.sqrt 2) ^ 2 + (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        ring
      linarith
    have hge : ε ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hε hω 2
    linarith
  have h1 := hoeffding_iid_real_abs_ge μ hm (Complex.continuous_re.measurable.comp hf)
    hab hre (div_nonneg hε (Real.sqrt_nonneg 2))
  have h2 := hoeffding_iid_real_abs_ge μ hm (Complex.continuous_im.measurable.comp hf)
    hab him (div_nonneg hε (Real.sqrt_nonneg 2))
  have hexp :
      -2 * (m : ℝ) * (ε / Real.sqrt 2) ^ 2 / (b - a) ^ 2 =
        -(m : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hexp] at h1 h2
  calc
    P.real {ω | ε ≤ ‖(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∫ x, f x ∂μ‖}
      ≤ P.real (S_re ∪ S_im) := measureReal_mono hsub
    _ ≤ P.real S_re + P.real S_im := measureReal_union_le S_re S_im
    _ ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          2 * Real.exp (-(m : ℝ) * ε ^ 2 / (b - a) ^ 2) := add_le_add h1 h2
    _ = 4 * Real.exp (-(m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- `uniformPiMeasure` is supported almost everywhere on `[-π, π]`. -/
theorem ae_uniformPiMeasure_mem_Icc :
    ∀ᵐ θ ∂uniformPiMeasure, θ ∈ Set.Icc (-Real.pi) Real.pi :=
  ProbabilityTheory.ae_cond_mem measurableSet_Icc

/-- Every continuous function on `ℝ` is integrable with respect to `uniformPiMeasure`. -/
theorem integrable_uniformPiMeasure_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    Integrable f uniformPiMeasure := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn with ⟨C, hC⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_uniformPiMeasure_mem_Icc.mono fun θ hθ ↦ hC θ hθ)

/-- Coordinate evaluation `θ ↦ θ i` is measure-preserving from `iidUniformPiMeasure m` to
`uniformPiMeasure`. -/
theorem measurePreserving_eval_iidUniformPiMeasure (m : ℕ) (i : Fin m) :
    MeasurePreserving (Function.eval i) (iidUniformPiMeasure m) uniformPiMeasure :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ uniformPiMeasure) i

/-- Real measure of a subset `E ⊆ [-π, π]` under `uniformPiMeasure` is `volume.real E / (2π)`. -/
theorem measureReal_uniformPiMeasure_of_subset {E : Set ℝ}
    (hE : E ⊆ Set.Icc (-Real.pi) Real.pi) :
    uniformPiMeasure.real E = volume.real E / (2 * Real.pi) := by
  unfold Measure.real uniformPiMeasure
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_eq_right.mpr hE,
    Real.volume_Icc]
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]

/-- Real measure of a rectangular box `E^m` under `iidUniformPiMeasure m`. -/
theorem measureReal_iidUniformPiMeasure_pi (m : ℕ) (E : Set ℝ) :
    (iidUniformPiMeasure m).real (Set.pi Set.univ fun _ : Fin m ↦ E) =
      (uniformPiMeasure.real E) ^ m := by
  unfold Measure.real iidUniformPiMeasure
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]

/-- `iidUniformPiMeasure m` assigns measure `1` to `Set.univ`. -/
theorem measureReal_univ_iidUniformPiMeasure (m : ℕ) :
    (iidUniformPiMeasure m).real Set.univ = 1 := by
  simp [Measure.real]

/-- `uniformPiMeasure`-specialized two-sided real Chernoff-Hoeffding bound. -/
theorem hoeffding_iidUniformPi_real_abs_ge {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab : a < b) (hbound : ∀ θ, f θ ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    (iidUniformPiMeasure m).real
      {θ | ε ≤ |(∑ i : Fin m, f (θ i)) / (m : ℝ) - ∫ x, f x ∂uniformPiMeasure|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  hoeffding_iid_real_abs_ge uniformPiMeasure hm hf hab hbound hε

/-- `uniformPiMeasure`-specialized two-sided complex Chernoff-Hoeffding bound. -/
theorem hoeffding_iidUniformPi_complex_norm_ge {m : ℕ} (hm : 0 < m) {f : ℝ → ℂ}
    (hf : Measurable f) {a b : ℝ} (hab : a < b)
    (hre : ∀ θ, (f θ).re ∈ Set.Icc a b) (him : ∀ θ, (f θ).im ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (iidUniformPiMeasure m).real
      {θ | ε ≤ ‖(∑ i : Fin m, f (θ i)) / (m : ℝ) - ∫ x, f x ∂uniformPiMeasure‖} ≤
      4 * Real.exp (-(m : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  hoeffding_iid_complex_norm_ge uniformPiMeasure hm hf hab hre him hε

end Papers.arxiv_2206_11506
