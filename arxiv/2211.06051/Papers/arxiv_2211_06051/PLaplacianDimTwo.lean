module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06051.Defs

import PaperLib.Topology.Circle.MapDegree
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two-Dimensional Generalized Matrix `p`-Laplacian Spectrum (`arXiv:2211.06051`)

This module formalizes Corollary 3.7 (`folded.tex:959-1033`) and documents the associated
Erratum 3 discrepancies for the two-dimensional generalized matrix `p`-Laplacian eigenvalue
problem
$$M^* (|M_2 z|^{p-2} \circ M z) = \lambda |z|^{p-2} \circ z$$
on `ℂ²`, proved under standard Lean axioms using `PaperLib.Topology.Circle.MapDegree`.

## Main results

* `dimTwo_eigenvector_of_eq_zero`: algebraic reduction on `z = (1, w)` (`folded.tex:968-992`),
  showing that every root `w : ℂ` of the scalar elimination equation `dimTwoElimEq p M M₂ w = 0`
  produces a genuine eigenvector `z = (1, w)` with eigenvalue `λ = a(w) + b(w) w`.
* `genPLaplacian_dimTwo_nonempty_spectrum`: non-emptiness of the finite spectrum for `n = 2`
  and all `p ≥ 2` and all `M, M₂ ∈ ℂ^{2×2}` (using the Hermitian spectral theorem at `p = 2`
  and a rigorous circle-degree winding-number argument for `p > 2`).
* `cor3_7_diagonal_unitary_transform` and `cor3_7_diag_one_alpha_elimEq`: the exact unitary
  diagonal congruence identity (`folded.tex:993-995`) and its action on the scalar elimination
  equation for `D₁ = diag(1, α)`, showing that the constant term scales by `α` rather than
  `conj α` (correcting the conjugation slip at `folded.tex:1003`).
* `erratum_cor3_7_domain_empty_lt_two` and `erratum_cor3_7_p_eq_two_singular_M₂`: counterexamples
  to the proof's claim at `folded.tex:963-966` that any nonzero `z ∈ ker M₂` is an eigenvector
  for `λ = 0` (the domain of `|M₂ z|^{p-2}` can be empty for `1 < p < 2`, and `0` need not be
  an eigenvalue when `p = 2`).
-/

namespace Papers.arxiv_2211_06051

open Complex Matrix
open scoped ComplexConjugate Topology unitInterval

public section

/-! ### Algebraic reduction for `z = (1, w)` (`folded.tex:968-992`) -/

/-- The two-dimensional ansatz vector `(1, w) ∈ ℂ²`. -/
noncomputable def dimTwoZVec (w : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, w]

lemma dimTwoZVec_def (w : ℂ) : dimTwoZVec w = WithLp.toLp 2 ![1, w] := by rfl

@[simp]
lemma dimTwoZVec_zero (w : ℂ) : dimTwoZVec w 0 = 1 := by rfl

@[simp]
lemma dimTwoZVec_one (w : ℂ) : dimTwoZVec w 1 = w := by rfl

lemma dimTwoZVec_ne_zero (w : ℂ) : dimTwoZVec w ≠ 0 := by
  intro h
  have h0 : dimTwoZVec w 0 = 0 := by simp [h]
  simp at h0

/-- Diagonal weight `dᵢ(w) = |(M₂ (1, w))ᵢ|^{p-2}` appearing in the two-dimensional reduction. -/
noncomputable def dimTwoWeight (p : ℝ) (M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) (i : Fin 2) : ℝ :=
  ‖matMul M₂ (dimTwoZVec w) i‖ ^ (p - 2)

lemma dimTwoWeight_def (p : ℝ) (M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) (i : Fin 2) :
    dimTwoWeight p M₂ w i = ‖matMul M₂ (dimTwoZVec w) i‖ ^ (p - 2) := by rfl

/-- The `(0, 0)`-entry `a(w)` of `Mᴴ D_{|M₂ z|^{p-2}} M` evaluated at `z = (1, w)`. -/
noncomputable def dimTwoCoeffA (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℝ :=
  ‖Mᴴ 0 0‖ ^ 2 * dimTwoWeight p M₂ w 0 + ‖Mᴴ 0 1‖ ^ 2 * dimTwoWeight p M₂ w 1

lemma dimTwoCoeffA_def (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    dimTwoCoeffA p M M₂ w =
      ‖Mᴴ 0 0‖ ^ 2 * dimTwoWeight p M₂ w 0 + ‖Mᴴ 0 1‖ ^ 2 * dimTwoWeight p M₂ w 1 := by rfl

/-- The `(1, 1)`-entry `c(w)` of `Mᴴ D_{|M₂ z|^{p-2}} M` evaluated at `z = (1, w)`. -/
noncomputable def dimTwoCoeffC (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℝ :=
  ‖Mᴴ 1 0‖ ^ 2 * dimTwoWeight p M₂ w 0 + ‖Mᴴ 1 1‖ ^ 2 * dimTwoWeight p M₂ w 1

lemma dimTwoCoeffC_def (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    dimTwoCoeffC p M M₂ w =
      ‖Mᴴ 1 0‖ ^ 2 * dimTwoWeight p M₂ w 0 + ‖Mᴴ 1 1‖ ^ 2 * dimTwoWeight p M₂ w 1 := by rfl

/-- The `(0, 1)`-entry `b(w)` of `Mᴴ D_{|M₂ z|^{p-2}} M` evaluated at `z = (1, w)`. -/
noncomputable def dimTwoCoeffB (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ :=
  Mᴴ 0 0 * conj (Mᴴ 1 0) * (dimTwoWeight p M₂ w 0 : ℂ) +
    Mᴴ 0 1 * conj (Mᴴ 1 1) * (dimTwoWeight p M₂ w 1 : ℂ)

lemma dimTwoCoeffB_def (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    dimTwoCoeffB p M M₂ w =
      Mᴴ 0 0 * conj (Mᴴ 1 0) * (dimTwoWeight p M₂ w 0 : ℂ) +
        Mᴴ 0 1 * conj (Mᴴ 1 1) * (dimTwoWeight p M₂ w 1 : ℂ) := by rfl

/-- Scalar elimination function obtained by eliminating `λ` from the two-dimensional generalized
matrix `p`-Laplacian eigenvalue system at `z = (1, w)`. -/
noncomputable def dimTwoElimEq (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ :=
  dimTwoCoeffB p M M₂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * w ^ 2 +
    ((dimTwoCoeffA p M M₂ w * ‖w‖ ^ (p - 2) - dimTwoCoeffC p M M₂ w : ℝ) : ℂ) * w -
    conj (dimTwoCoeffB p M M₂ w)

lemma dimTwoElimEq_def (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    dimTwoElimEq p M M₂ w =
      dimTwoCoeffB p M M₂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * w ^ 2 +
        ((dimTwoCoeffA p M M₂ w * ‖w‖ ^ (p - 2) - dimTwoCoeffC p M M₂ w : ℝ) : ℂ) * w -
        conj (dimTwoCoeffB p M M₂ w) := by rfl

private lemma complex_mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma genPLaplacianA_dimTwoZVec_zero (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    genPLaplacianA p Mᴴ M₂ M (dimTwoZVec w) 0 =
      (dimTwoCoeffA p M M₂ w : ℂ) + dimTwoCoeffB p M M₂ w * w := by
  rw [genPLaplacianA_def, matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [pPowerVec_apply, ← dimTwoWeight_def]
  simp only [matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dimTwoZVec_zero,
    dimTwoZVec_one, mul_one]
  rw [dimTwoCoeffA_def, dimTwoCoeffB_def]
  have hM00 : M 0 0 = conj (Mᴴ 0 0) := by simp [Matrix.conjTranspose_apply]
  have hM01 : M 0 1 = conj (Mᴴ 1 0) := by simp [Matrix.conjTranspose_apply]
  have hM10 : M 1 0 = conj (Mᴴ 0 1) := by simp [Matrix.conjTranspose_apply]
  have hM11 : M 1 1 = conj (Mᴴ 1 1) := by simp [Matrix.conjTranspose_apply]
  rw [hM00, hM01, hM10, hM11]
  push_cast
  have hsq0 : Mᴴ 0 0 * conj (Mᴴ 0 0) = ((‖Mᴴ 0 0‖ ^ 2 : ℝ) : ℂ) :=
    complex_mul_conj_eq_norm_sq (Mᴴ 0 0)
  have hsq1 : Mᴴ 0 1 * conj (Mᴴ 0 1) = ((‖Mᴴ 0 1‖ ^ 2 : ℝ) : ℂ) :=
    complex_mul_conj_eq_norm_sq (Mᴴ 0 1)
  push_cast at hsq0 hsq1
  linear_combination
    (dimTwoWeight p M₂ w 0 : ℂ) * hsq0 + (dimTwoWeight p M₂ w 1 : ℂ) * hsq1

private lemma genPLaplacianA_dimTwoZVec_one (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    genPLaplacianA p Mᴴ M₂ M (dimTwoZVec w) 1 =
      conj (dimTwoCoeffB p M M₂ w) + (dimTwoCoeffC p M M₂ w : ℂ) * w := by
  rw [genPLaplacianA_def, matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [pPowerVec_apply, ← dimTwoWeight_def]
  simp only [matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dimTwoZVec_zero,
    dimTwoZVec_one, mul_one]
  rw [dimTwoCoeffB_def, dimTwoCoeffC_def]
  have hM00 : M 0 0 = conj (Mᴴ 0 0) := by simp [Matrix.conjTranspose_apply]
  have hM01 : M 0 1 = conj (Mᴴ 1 0) := by simp [Matrix.conjTranspose_apply]
  have hM10 : M 1 0 = conj (Mᴴ 0 1) := by simp [Matrix.conjTranspose_apply]
  have hM11 : M 1 1 = conj (Mᴴ 1 1) := by simp [Matrix.conjTranspose_apply]
  rw [hM00, hM01, hM10, hM11]
  simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_ofReal]
  push_cast
  have hsq0 : Mᴴ 1 0 * conj (Mᴴ 1 0) = ((‖Mᴴ 1 0‖ ^ 2 : ℝ) : ℂ) :=
    complex_mul_conj_eq_norm_sq (Mᴴ 1 0)
  have hsq1 : Mᴴ 1 1 * conj (Mᴴ 1 1) = ((‖Mᴴ 1 1‖ ^ 2 : ℝ) : ℂ) :=
    complex_mul_conj_eq_norm_sq (Mᴴ 1 1)
  push_cast at hsq0 hsq1
  linear_combination
    ((dimTwoWeight p M₂ w 0 : ℂ) * w) * hsq0 + ((dimTwoWeight p M₂ w 1 : ℂ) * w) * hsq1

/-- Every root `w : ℂ` of the scalar elimination equation `dimTwoElimEq p M M₂ w = 0` yields an
eigenvector `z = (1, w)` of the two-dimensional generalized matrix `p`-Laplacian problem with
eigenvalue `λ = a(w) + b(w) w`. -/
theorem dimTwo_eigenvector_of_eq_zero {p : ℝ} {M M₂ : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (hF : dimTwoElimEq p M M₂ w = 0) :
    IsEigenvector (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)
      ((dimTwoCoeffA p M M₂ w : ℂ) + dimTwoCoeffB p M M₂ w * w) (dimTwoZVec w) := by
  refine isEigenvector_iff.mpr ⟨dimTwoZVec_ne_zero w, ?_⟩
  ext i
  fin_cases i
  · dsimp only
    rw [Fin.zero_eta, genPLaplacianA_dimTwoZVec_zero]
    simp [pLaplacianB_def]
  · dsimp only
    rw [Fin.mk_one, genPLaplacianA_dimTwoZVec_one]
    simp only [PiLp.smul_apply, smul_eq_mul, pLaplacianB_def, pPowerVec_apply, dimTwoZVec_one]
    rw [dimTwoElimEq_def] at hF
    push_cast at hF
    linear_combination -hF

/-! ### Special cases: `p = 2` and singular matrices -/

private lemma genPLaplacianA_two (M M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    genPLaplacianA 2 Mᴴ M₂ M z = matMul (Mᴴ * M) z := by
  rw [genPLaplacianA_def, matMul_mul]
  congr 1
  ext i
  simp [pPowerVec_apply]

private lemma pLaplacianB_two (z : EuclideanSpace ℂ (Fin 2)) :
    pLaplacianB 2 z = z := by
  ext i
  simp [pLaplacianB_def, pPowerVec_apply]

private lemma genPLaplacian_p_eq_two_nonempty_spectrum (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (finiteSpectrum (genPLaplacianA 2 Mᴴ M₂ M) (pLaplacianB 2)).Nonempty := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let v : EuclideanSpace ℂ (Fin 2) := hH.eigenvectorBasis 0
  let lam : ℂ := (hH.eigenvalues 0 : ℂ)
  refine ⟨lam, mem_finiteSpectrum_iff.mpr ⟨v, ?_, ?_⟩⟩
  · intro hv0
    have hnorm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 0
    simp [hv0] at hnorm
  · rw [genPLaplacianA_two, pLaplacianB_two]
    ext i
    rw [matMul_apply, PiLp.smul_apply, smul_eq_mul]
    have heig := congrFun (hH.mulVec_eigenvectorBasis 0) i
    simpa [v, lam, Complex.real_smul] using heig

private lemma genPLaplacian_zero_mem_of_not_isUnit_right {p : ℝ}
    {M M₂ : Matrix (Fin 2) (Fin 2) ℂ} (hM : ¬ IsUnit M) :
    (0 : ℂ) ∈ finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p) := by
  have hdet : M.det = 0 := by
    by_contra hne
    exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine mem_finiteSpectrum_iff.mpr ⟨WithLp.toLp 2 v, ?_, ?_⟩
  · intro h0
    apply hv_ne
    funext i
    have hi := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x i) h0
    simpa using hi
  · rw [genPLaplacianA_def, zero_smul]
    have hMz : matMul M (WithLp.toLp 2 v) = 0 := by
      ext i
      simpa [matMul_apply] using congrFun hMv i
    rw [hMz]
    have hpv : pPowerVec p (matMul M₂ (WithLp.toLp 2 v)) 0 = 0 := by
      ext i
      simp [pPowerVec_apply]
    rw [hpv, matMul_zero]

private lemma genPLaplacian_zero_mem_of_not_isUnit_mid {p : ℝ} (hp : 2 < p)
    {M M₂ : Matrix (Fin 2) (Fin 2) ℂ} (hM₂ : ¬ IsUnit M₂) :
    (0 : ℂ) ∈ finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p) := by
  have hdet : M₂.det = 0 := by
    by_contra hne
    exact hM₂ ((Matrix.isUnit_iff_isUnit_det M₂).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv_ne, hM₂v⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine mem_finiteSpectrum_iff.mpr ⟨WithLp.toLp 2 v, ?_, ?_⟩
  · intro h0
    apply hv_ne
    funext i
    have hi := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x i) h0
    simpa using hi
  · rw [genPLaplacianA_def, zero_smul]
    have hM₂z : matMul M₂ (WithLp.toLp 2 v) = 0 := by
      ext i
      simpa [matMul_apply] using congrFun hM₂v i
    rw [hM₂z]
    have hpv : pPowerVec p 0 (matMul M (WithLp.toLp 2 v)) = 0 := by
      ext i
      simp [pPowerVec_apply, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    rw [hpv, matMul_zero]

/-! ### Winding-number proof for `p > 2` via `ContinuousMap.circleDegree` -/

private noncomputable def dimTwoInfVec (u : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![u, 1]

private lemma dimTwoInfVec_zero (u : ℂ) : dimTwoInfVec u 0 = u := by rfl

private lemma dimTwoInfVec_one (u : ℂ) : dimTwoInfVec u 1 = 1 := by rfl

private noncomputable def dimTwoInfWeight (p : ℝ) (M₂ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ)
    (i : Fin 2) : ℝ :=
  ‖matMul M₂ (dimTwoInfVec u) i‖ ^ (p - 2)

private noncomputable def dimTwoInfA (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) : ℝ :=
  ‖Mᴴ 0 0‖ ^ 2 * dimTwoInfWeight p M₂ u 0 + ‖Mᴴ 0 1‖ ^ 2 * dimTwoInfWeight p M₂ u 1

private noncomputable def dimTwoInfC (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) : ℝ :=
  ‖Mᴴ 1 0‖ ^ 2 * dimTwoInfWeight p M₂ u 0 + ‖Mᴴ 1 1‖ ^ 2 * dimTwoInfWeight p M₂ u 1

private noncomputable def dimTwoInfB (p : ℝ) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) : ℂ :=
  Mᴴ 0 0 * conj (Mᴴ 1 0) * (dimTwoInfWeight p M₂ u 0 : ℂ) +
    Mᴴ 0 1 * conj (Mᴴ 1 1) * (dimTwoInfWeight p M₂ u 1 : ℂ)

private lemma dimTwo_eigenvector_inf_of_eq_zero {p : ℝ} {M M₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hb : dimTwoInfB p M M₂ 0 = 0) :
    IsEigenvector (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)
      (dimTwoInfC p M M₂ 0 : ℂ) (dimTwoInfVec 0) := by
  refine isEigenvector_iff.mpr ⟨?_, ?_⟩
  · intro h0
    have h1 : dimTwoInfVec 0 1 = 0 := by simp [h0]
    simp [dimTwoInfVec_one] at h1
  · ext i
    rw [genPLaplacianA_def, matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [pPowerVec_apply, matMul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, dimTwoInfVec_zero, dimTwoInfVec_one, mul_zero, zero_add, mul_one,
      PiLp.smul_apply, smul_eq_mul, pLaplacianB_def]
    have hM01 : M 0 1 = conj (Mᴴ 1 0) := by simp [Matrix.conjTranspose_apply]
    have hM11 : M 1 1 = conj (Mᴴ 1 1) := by simp [Matrix.conjTranspose_apply]
    fin_cases i
    · rw [hM01, hM11]
      simp only [Fin.zero_eta, dimTwoInfVec_zero, mul_zero]
      have h0 : Mᴴ 0 0 * ((‖M₂ 0 1‖ ^ (p - 2) : ℝ) : ℂ) * conj (Mᴴ 1 0) +
          Mᴴ 0 1 * ((‖M₂ 1 1‖ ^ (p - 2) : ℝ) : ℂ) * conj (Mᴴ 1 1) = dimTwoInfB p M M₂ 0 := by
        simp only [dimTwoInfB, dimTwoInfWeight, matMul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, dimTwoInfVec_zero, dimTwoInfVec_one, mul_zero, zero_add, mul_one]
        ring
      simpa [mul_assoc] using h0.trans hb
    · rw [hM01, hM11]
      simp only [Fin.mk_one, dimTwoInfVec_one, norm_one, Real.one_rpow, Complex.ofReal_one,
        mul_one]
      have hsq0 : Mᴴ 1 0 * conj (Mᴴ 1 0) = ((‖Mᴴ 1 0‖ ^ 2 : ℝ) : ℂ) :=
        complex_mul_conj_eq_norm_sq (Mᴴ 1 0)
      have hsq1 : Mᴴ 1 1 * conj (Mᴴ 1 1) = ((‖Mᴴ 1 1‖ ^ 2 : ℝ) : ℂ) :=
        complex_mul_conj_eq_norm_sq (Mᴴ 1 1)
      simp only [dimTwoInfC, dimTwoInfWeight, matMul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, dimTwoInfVec_zero, dimTwoInfVec_one, mul_zero, zero_add, mul_one]
      push_cast at hsq0 hsq1 ⊢
      linear_combination
        ((‖M₂ 0 1‖ ^ (p - 2) : ℝ) : ℂ) * hsq0 + ((‖M₂ 1 1‖ ^ (p - 2) : ℝ) : ℂ) * hsq1

private lemma continuous_dimTwoWeight {p : ℝ} (hp : 2 < p)
    (M₂ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Continuous fun w : ℂ ↦ dimTwoWeight p M₂ w i := by
  have hlin : Continuous fun w : ℂ ↦ matMul M₂ (dimTwoZVec w) i := by
    have heq : (fun w : ℂ ↦ matMul M₂ (dimTwoZVec w) i) =
        fun w : ℂ ↦ M₂ i 0 + M₂ i 1 * w := by
      ext w
      simp [matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    fun_prop
  simpa only [dimTwoWeight_def] using
    hlin.norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)

private lemma continuous_dimTwoElimEq {p : ℝ} (hp : 2 < p)
    (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (dimTwoElimEq p M M₂) := by
  have hw0 := continuous_dimTwoWeight hp M₂ 0
  have hw1 := continuous_dimTwoWeight hp M₂ 1
  have hA : Continuous (dimTwoCoeffA p M M₂) := by
    rw [funext (dimTwoCoeffA_def p M M₂)]
    exact (continuous_const.mul hw0).add (continuous_const.mul hw1)
  have hC : Continuous (dimTwoCoeffC p M M₂) := by
    rw [funext (dimTwoCoeffC_def p M M₂)]
    exact (continuous_const.mul hw0).add (continuous_const.mul hw1)
  have hB : Continuous (dimTwoCoeffB p M M₂) := by
    rw [funext (dimTwoCoeffB_def p M M₂)]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hw0)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hw1))
  have hwp : Continuous fun w : ℂ ↦ ‖w‖ ^ (p - 2) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)
  have heq : dimTwoElimEq p M M₂ = fun w : ℂ ↦
      dimTwoCoeffB p M M₂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * w ^ 2 +
        ((dimTwoCoeffA p M M₂ w * ‖w‖ ^ (p - 2) - dimTwoCoeffC p M M₂ w : ℝ) : ℂ) * w -
        conj (dimTwoCoeffB p M M₂ w) := funext (dimTwoElimEq_def p M M₂)
  rw [heq]
  exact (((hB.mul (Complex.continuous_ofReal.comp hwp)).mul (continuous_id.pow 2)).add
    ((Complex.continuous_ofReal.comp ((hA.mul hwp).sub hC)).mul continuous_id)).sub
    (Complex.continuous_conj.comp hB)

private lemma continuous_dimTwoInfWeight {p : ℝ} (hp : 2 < p)
    (M₂ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Continuous fun u : ℂ ↦ dimTwoInfWeight p M₂ u i := by
  have hlin : Continuous fun u : ℂ ↦ matMul M₂ (dimTwoInfVec u) i := by
    have heq : (fun u : ℂ ↦ matMul M₂ (dimTwoInfVec u) i) =
        fun u : ℂ ↦ M₂ i 0 * u + M₂ i 1 := by
      ext u
      simp [matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dimTwoInfVec_zero,
        dimTwoInfVec_one]
    rw [heq]
    fun_prop
  simpa only [dimTwoInfWeight] using
    hlin.norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)

private lemma continuous_dimTwoInfA {p : ℝ} (hp : 2 < p) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (dimTwoInfA p M M₂) :=
  (continuous_const.mul (continuous_dimTwoInfWeight hp M₂ 0)).add
    (continuous_const.mul (continuous_dimTwoInfWeight hp M₂ 1))

private lemma continuous_dimTwoInfC {p : ℝ} (hp : 2 < p) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (dimTwoInfC p M M₂) :=
  (continuous_const.mul (continuous_dimTwoInfWeight hp M₂ 0)).add
    (continuous_const.mul (continuous_dimTwoInfWeight hp M₂ 1))

private lemma continuous_dimTwoInfB {p : ℝ} (hp : 2 < p) (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (dimTwoInfB p M M₂) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dimTwoInfWeight hp M₂ 0))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dimTwoInfWeight hp M₂ 1)))

private lemma dimTwoWeight_scale {p : ℝ} (M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    {R : ℝ} (hR : 0 < R) (ζ : Circle) (i : Fin 2) :
    dimTwoWeight p M₂ ((R : ℂ) * (ζ : ℂ)) i =
      R ^ (p - 2) * dimTwoInfWeight p M₂ (((R⁻¹ : ℝ) : ℂ) * (ζ : ℂ)⁻¹) i := by
  have hζ_norm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hζ_ne : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hz : dimTwoZVec ((R : ℂ) * (ζ : ℂ)) =
      ((R : ℂ) * (ζ : ℂ)) • dimTwoInfVec (((R⁻¹ : ℝ) : ℂ) * (ζ : ℂ)⁻¹) := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, dimTwoZVec_zero, PiLp.smul_apply, smul_eq_mul, dimTwoInfVec_zero,
        Complex.ofReal_inv]
      field_simp [hR_ne, hζ_ne]
    · simp [dimTwoZVec_one, dimTwoInfVec_one]
  rw [dimTwoWeight_def, hz, matMul_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hR.le, hζ_norm, mul_one,
    Real.mul_rpow hR.le (norm_nonneg _), dimTwoInfWeight]

private lemma dimTwoElimEq_div_scale {p : ℝ} (M M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    {R : ℝ} (hR : 0 < R) (ζ : Circle) :
    let u : ℂ := ((R⁻¹ : ℝ) : ℂ) * (ζ : ℂ)⁻¹
    dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) =
      dimTwoInfB p M M₂ u * (ζ : ℂ) ^ 2 +
        ((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
        conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ) := by
  intro u
  have hζ_norm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hR_pos : 0 < R ^ (2 * p - 2) := Real.rpow_pos_of_pos hR _
  have hRpow_ne : ((R ^ (2 * p - 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hnorm_w : ‖(R : ℂ) * (ζ : ℂ)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hζ_norm, mul_one]
  have hA : dimTwoCoeffA p M M₂ ((R : ℂ) * (ζ : ℂ)) = R ^ (p - 2) * dimTwoInfA p M M₂ u := by
    rw [dimTwoCoeffA_def, dimTwoWeight_scale M₂ hR ζ 0, dimTwoWeight_scale M₂ hR ζ 1, dimTwoInfA]
    dsimp only [u]
    ring
  have hC : dimTwoCoeffC p M M₂ ((R : ℂ) * (ζ : ℂ)) = R ^ (p - 2) * dimTwoInfC p M M₂ u := by
    rw [dimTwoCoeffC_def, dimTwoWeight_scale M₂ hR ζ 0, dimTwoWeight_scale M₂ hR ζ 1, dimTwoInfC]
    dsimp only [u]
    ring
  have hB : dimTwoCoeffB p M M₂ ((R : ℂ) * (ζ : ℂ)) =
      ((R ^ (p - 2) : ℝ) : ℂ) * dimTwoInfB p M M₂ u := by
    rw [dimTwoCoeffB_def, dimTwoWeight_scale M₂ hR ζ 0, dimTwoWeight_scale M₂ hR ζ 1, dimTwoInfB]
    dsimp only [u]
    push_cast
    ring
  have hr1 : R ^ (p - 2) * R ^ (p - 2) * R ^ 2 = R ^ (2 * p - 2) := by
    rw [← Real.rpow_add hR, ← Real.rpow_two, ← Real.rpow_add hR]
    congr 1
    ring
  have hr2 : R ^ (p - 2) * R ^ (p - 2) * R = R⁻¹ * R ^ (2 * p - 2) := by
    rw [← Real.rpow_add hR, ← Real.rpow_add_one hR.ne', ← Real.rpow_neg_one R, ← Real.rpow_add hR]
    congr 1
    ring
  have hr3 : R ^ (p - 2) * R = R ^ (1 - p) * R ^ (2 * p - 2) := by
    rw [← Real.rpow_add_one hR.ne', ← Real.rpow_add hR]
    congr 1
    ring
  have hr4 : R ^ (p - 2) = R ^ (-p) * R ^ (2 * p - 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hc1 : ((R ^ (p - 2) : ℝ) : ℂ) * ((R ^ (p - 2) : ℝ) : ℂ) * (R : ℂ) ^ 2 =
      ((R ^ (2 * p - 2) : ℝ) : ℂ) := by exact_mod_cast hr1
  have hc2 : ((R ^ (p - 2) : ℝ) : ℂ) * ((R ^ (p - 2) : ℝ) : ℂ) * (R : ℂ) =
      ((R⁻¹ : ℝ) : ℂ) * ((R ^ (2 * p - 2) : ℝ) : ℂ) := by exact_mod_cast hr2
  have hc3 : ((R ^ (p - 2) : ℝ) : ℂ) * (R : ℂ) =
      ((R ^ (1 - p) : ℝ) : ℂ) * ((R ^ (2 * p - 2) : ℝ) : ℂ) := by exact_mod_cast hr3
  have hc4 : ((R ^ (p - 2) : ℝ) : ℂ) =
      ((R ^ (-p) : ℝ) : ℂ) * ((R ^ (2 * p - 2) : ℝ) : ℂ) := by exact_mod_cast hr4
  rw [div_eq_iff hRpow_ne, dimTwoElimEq_def, hnorm_w, hA, hC, hB]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast at hc2 ⊢
  linear_combination
    (dimTwoInfB p M M₂ u * (ζ : ℂ) ^ 2) * hc1 +
    ((dimTwoInfA p M M₂ u : ℂ) * (ζ : ℂ)) * hc2 -
    ((dimTwoInfC p M M₂ u : ℂ) * (ζ : ℂ)) * hc3 -
    conj (dimTwoInfB p M M₂ u) * hc4

private lemma exists_large_radius_approx {p : ℝ} (hp : 2 < p)
    (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (hb : dimTwoInfB p M M₂ 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ζ : Circle,
      ‖dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) -
        dimTwoInfB p M M₂ 0 * (ζ : ℂ) ^ 2‖ < ‖dimTwoInfB p M M₂ 0‖ := by
  set b0 : ℂ := dimTwoInfB p M M₂ 0
  have hb0_pos : 0 < ‖b0‖ := norm_pos_iff.mpr hb
  have hB_cont := (continuous_dimTwoInfB hp M M₂).continuousAt (x := (0 : ℂ))
  have hA_cont := (continuous_dimTwoInfA hp M M₂).continuousAt (x := (0 : ℂ))
  have hC_cont := (continuous_dimTwoInfC hp M M₂).continuousAt (x := (0 : ℂ))
  obtain ⟨δ₁, hδ₁, hB_close⟩ :=
    Metric.continuousAt_iff.mp hB_cont (‖b0‖ / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hA_close⟩ :=
    Metric.continuousAt_iff.mp hA_cont 1 zero_lt_one
  obtain ⟨δ₃, hδ₃, hC_close⟩ :=
    Metric.continuousAt_iff.mp hC_cont 1 zero_lt_one
  set K : ℝ := (|dimTwoInfA p M M₂ 0| + 1) + (|dimTwoInfC p M M₂ 0| + 1) +
      (‖b0‖ + ‖b0‖ / 2) + 1
  have hK_pos : 0 < K := by positivity
  set R : ℝ := max 1 (max (2 / δ₁) (max (2 / δ₂) (max (2 / δ₃) (4 * K / ‖b0‖))))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_d1 : 2 / δ₁ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_d2 : 2 / δ₂ ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hR_d3 : 2 / δ₃ ≤ R :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hR_K : 4 * K / ‖b0‖ ≤ R :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨R, hR_pos, fun ζ ↦ ?_⟩
  set u : ℂ := ((R⁻¹ : ℝ) : ℂ) * (ζ : ℂ)⁻¹
  have hζ_norm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hu_norm : ‖u‖ = R⁻¹ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      norm_inv, hζ_norm, inv_one, mul_one]
  have hu_d1 : dist u 0 < δ₁ := by
    rw [dist_zero_right, hu_norm]
    have h1 : 2 ≤ R * δ₁ := (div_le_iff₀ hδ₁).mp hR_d1
    have h2 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    nlinarith [inv_pos.mpr hR_pos]
  have hu_d2 : dist u 0 < δ₂ := by
    rw [dist_zero_right, hu_norm]
    have h1 : 2 ≤ R * δ₂ := (div_le_iff₀ hδ₂).mp hR_d2
    have h2 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    nlinarith [inv_pos.mpr hR_pos]
  have hu_d3 : dist u 0 < δ₃ := by
    rw [dist_zero_right, hu_norm]
    have h1 : 2 ≤ R * δ₃ := (div_le_iff₀ hδ₃).mp hR_d3
    have h2 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    nlinarith [inv_pos.mpr hR_pos]
  have hB_diff : ‖dimTwoInfB p M M₂ u - b0‖ < ‖b0‖ / 2 := by
    simpa [dist_eq_norm, b0] using hB_close hu_d1
  have hB_bound : ‖dimTwoInfB p M M₂ u‖ ≤ ‖b0‖ + ‖b0‖ / 2 := by
    have htri := norm_sub_norm_le (dimTwoInfB p M M₂ u) b0
    linarith
  have hA_bound : |dimTwoInfA p M M₂ u| ≤ |dimTwoInfA p M M₂ 0| + 1 := by
    have hdist : |dimTwoInfA p M M₂ u - dimTwoInfA p M M₂ 0| < 1 := by
      simpa [Real.dist_eq] using hA_close hu_d2
    have htri := abs_sub_abs_le_abs_sub (dimTwoInfA p M M₂ u) (dimTwoInfA p M M₂ 0)
    linarith
  have hC_bound : |dimTwoInfC p M M₂ u| ≤ |dimTwoInfC p M M₂ 0| + 1 := by
    have hdist : |dimTwoInfC p M M₂ u - dimTwoInfC p M M₂ 0| < 1 := by
      simpa [Real.dist_eq] using hC_close hu_d3
    have htri := abs_sub_abs_le_abs_sub (dimTwoInfC p M M₂ u) (dimTwoInfC p M M₂ 0)
    linarith
  have hrpow1 : R ^ (1 - p) ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR_ge_one (by linarith)
  have hrpow2 : R ^ (-p) ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR_ge_one (by linarith)
  have hR_inv_bound : K * R⁻¹ ≤ ‖b0‖ / 4 := by
    have h1 : 4 * K ≤ R * ‖b0‖ := (div_le_iff₀ hb0_pos).mp hR_K
    have h2 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    nlinarith [inv_pos.mpr hR_pos]
  rw [dimTwoElimEq_div_scale M M₂ hR_pos ζ]
  have hsplit :
      dimTwoInfB p M M₂ u * (ζ : ℂ) ^ 2 +
          ((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
          conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ) - b0 * (ζ : ℂ) ^ 2 =
        (dimTwoInfB p M M₂ u - b0) * (ζ : ℂ) ^ 2 +
          (((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
            conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ)) := by ring
  rw [hsplit]
  have hmain : ‖(dimTwoInfB p M M₂ u - b0) * (ζ : ℂ) ^ 2‖ < ‖b0‖ / 2 := by
    rw [norm_mul, norm_pow, hζ_norm, one_pow, mul_one]
    exact hB_diff
  have herr :
      ‖((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
          conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ)‖ ≤ K * R⁻¹ := by
    calc
      ‖((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
          conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ)‖
        ≤ ‖((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ)‖ +
            ‖conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p)| +
            ‖dimTwoInfB p M M₂ u‖ * R ^ (-p) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ_norm, mul_one,
            norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
      _ ≤ (|dimTwoInfA p M M₂ u| * R⁻¹ + |dimTwoInfC p M M₂ u| * R ^ (1 - p)) +
            ‖dimTwoInfB p M M₂ u‖ * R ^ (-p) := by
          gcongr
          calc |dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p)|
              ≤ |dimTwoInfA p M M₂ u * R⁻¹| + |dimTwoInfC p M M₂ u * R ^ (1 - p)| := abs_sub _ _
            _ = |dimTwoInfA p M M₂ u| * R⁻¹ + |dimTwoInfC p M M₂ u| * R ^ (1 - p) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR_pos.le),
                  abs_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
      _ ≤ (|dimTwoInfA p M M₂ 0| + 1) * R⁻¹ + (|dimTwoInfC p M M₂ 0| + 1) * R⁻¹ +
            (‖b0‖ + ‖b0‖ / 2) * R⁻¹ := by
          gcongr
      _ ≤ K * R⁻¹ := by
          have hR_inv_nonneg : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
          dsimp only [K]
          nlinarith
  calc
    ‖(dimTwoInfB p M M₂ u - b0) * (ζ : ℂ) ^ 2 +
        (((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
          conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ))‖
      ≤ ‖(dimTwoInfB p M M₂ u - b0) * (ζ : ℂ) ^ 2‖ +
          ‖((dimTwoInfA p M M₂ u * R⁻¹ - dimTwoInfC p M M₂ u * R ^ (1 - p) : ℝ) : ℂ) * (ζ : ℂ) -
            conj (dimTwoInfB p M M₂ u) * ((R ^ (-p) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ < ‖b0‖ / 2 + ‖b0‖ / 2 := by linarith
    _ = ‖b0‖ := by ring

private noncomputable def circleNormalize (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

private lemma circleNormalize_div_pos (z : ℂ) (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    circleNormalize (z / (c : ℂ)) (div_ne_zero hz (Complex.ofReal_ne_zero.mpr hc.ne')) =
      circleNormalize z hz := by
  ext
  simp only [circleNormalize, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Complex.ofReal_div]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hc', hz']

private lemma exists_dimTwoElimEq_zero {p : ℝ} (hp : 2 < p)
    (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) (hb : dimTwoInfB p M M₂ 0 ≠ 0) :
    ∃ w : ℂ, dimTwoElimEq p M M₂ w = 0 := by
  by_contra hno
  push Not at hno
  have hF_cont : Continuous (dimTwoElimEq p M M₂) := continuous_dimTwoElimEq hp M M₂
  obtain ⟨R, hR_pos, happrox⟩ := exists_large_radius_approx hp M M₂ hb
  set b0 : ℂ := dimTwoInfB p M M₂ 0
  have hRpow_pos : 0 < R ^ (2 * p - 2) := Real.rpow_pos_of_pos hR_pos _
  have hRpow_ne : ((R ^ (2 * p - 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpow_pos.ne'
  -- Normalized circle map `g_R(ζ) = F(R ζ) / ‖F(R ζ)‖`.
  let gR : C(Circle, Circle) :=
    ⟨fun ζ ↦ circleNormalize (dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ))) (hno _), by
      refine Continuous.subtype_mk ?_ _
      have hFR : Continuous fun ζ : Circle ↦ dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ)) :=
        hF_cont.comp (continuous_const.mul continuous_subtype_val)
      exact hFR.div (Complex.continuous_ofReal.comp hFR.norm) fun ζ ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hno _))⟩
  -- Homotopy 1: radial contraction from `const (normalize (F 0))` to `gR`, showing degree `0`.
  have hdeg0 : gR.circleDegree = 0 := by
    let H₁ : ContinuousMap.Homotopy
        (ContinuousMap.const Circle (circleNormalize (dimTwoElimEq p M M₂ 0) (hno 0))) gR :=
      { toFun := fun q ↦
          circleNormalize (dimTwoElimEq p M M₂ ((((q.1 : ℝ) * R : ℝ) : ℂ) * (q.2 : ℂ))) (hno _)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have harg : Continuous fun x : I × Circle ↦
              dimTwoElimEq p M M₂ ((((x.1 : ℝ) * R : ℝ) : ℂ) * (x.2 : ℂ)) :=
            hF_cont.comp ((Complex.continuous_ofReal.comp
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
              (continuous_subtype_val.comp continuous_snd))
          exact harg.div (Complex.continuous_ofReal.comp harg.norm) fun x ↦
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hno _))
        map_zero_left := fun ζ ↦ by
          ext
          simp [circleNormalize]
          rfl
        map_one_left := fun ζ ↦ by
          ext
          simp [gR, circleNormalize]
          rfl }
    have hhom : (ContinuousMap.const Circle
        (circleNormalize (dimTwoElimEq p M M₂ 0) (hno 0))).Homotopic gR := ⟨H₁⟩
    rw [← ContinuousMap.circleDegree_eq_of_homotopic hhom, ContinuousMap.circleDegree_const]
  -- Homotopy 2: straight-line homotopy from `normalize(b0) * ζ^2` to `gR`, showing degree `2`.
  let L : I × Circle → ℂ := fun x ↦
    ((1 - (x.1 : ℝ) : ℝ) : ℂ) * (b0 * (x.2 : ℂ) ^ 2) +
      ((x.1 : ℝ) : ℂ) * (dimTwoElimEq p M M₂ ((R : ℂ) * (x.2 : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ))
  have hL_ne : ∀ x : I × Circle, L x ≠ 0 := by
    intro x hzero
    have hdiff : L x - b0 * (x.2 : ℂ) ^ 2 =
        ((x.1 : ℝ) : ℂ) *
          (dimTwoElimEq p M M₂ ((R : ℂ) * (x.2 : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) -
            b0 * (x.2 : ℂ) ^ 2) := by
      simp only [L, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hlt : ‖L x - b0 * (x.2 : ℂ) ^ 2‖ < ‖b0‖ := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]
      calc (x.1 : ℝ) *
            ‖dimTwoElimEq p M M₂ ((R : ℂ) * (x.2 : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) -
              b0 * (x.2 : ℂ) ^ 2‖
          ≤ 1 * ‖dimTwoElimEq p M M₂ ((R : ℂ) * (x.2 : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) -
              b0 * (x.2 : ℂ) ^ 2‖ := by
            gcongr
            exact x.1.2.2
        _ < ‖b0‖ := by simpa using happrox x.2
    rw [hzero, zero_sub, norm_neg, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one] at hlt
    exact lt_irrefl _ hlt
  let f2 : C(Circle, Circle) :=
    ContinuousMap.const Circle (circleNormalize b0 hb) * Circle.zpowContinuousMap 2
  have hdeg2 : gR.circleDegree = 2 := by
    let H₂ : ContinuousMap.Homotopy f2 gR :=
      { toFun := fun x ↦ circleNormalize (L x) (hL_ne x)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hL_cont : Continuous L := by
            have h1 : Continuous fun x : I × Circle ↦
                ((1 - (x.1 : ℝ) : ℝ) : ℂ) * (b0 * (x.2 : ℂ) ^ 2) :=
              (Complex.continuous_ofReal.comp
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
                (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).pow 2))
            have h2 : Continuous fun x : I × Circle ↦
                ((x.1 : ℝ) : ℂ) *
                  (dimTwoElimEq p M M₂ ((R : ℂ) * (x.2 : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ)) :=
              (Complex.continuous_ofReal.comp
                (continuous_subtype_val.comp continuous_fst)).mul
                ((hF_cont.comp (continuous_const.mul
                  (continuous_subtype_val.comp continuous_snd))).div_const _)
            exact h1.add h2
          exact hL_cont.div (Complex.continuous_ofReal.comp hL_cont.norm) fun x ↦
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hL_ne x))
        map_zero_left := fun ζ ↦ by
          ext
          simp only [f2, L, ContinuousMap.mul_apply, Circle.zpowContinuousMap_apply,
            Circle.coe_mul, zpow_two, Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul,
            Complex.ofReal_zero, zero_mul, add_zero, circleNormalize]
          rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, mul_div_right_comm, sq]
          rfl
        map_one_left := fun ζ ↦ by
          have hL1 : L (1, ζ) =
              dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ)) / ((R ^ (2 * p - 2) : ℝ) : ℂ) := by
            simp [L]
          have hnorm_eq : circleNormalize (L (1, ζ)) (hL_ne (1, ζ)) =
              circleNormalize (dimTwoElimEq p M M₂ ((R : ℂ) * (ζ : ℂ)) /
                ((R ^ (2 * p - 2) : ℝ) : ℂ))
                (div_ne_zero (hno _) hRpow_ne) := by
            ext
            simp [circleNormalize, hL1]
          rw [hnorm_eq, circleNormalize_div_pos _ (hno _) hRpow_pos]
          rfl }
    have hhom : f2.Homotopic gR := ⟨H₂⟩
    rw [← ContinuousMap.circleDegree_eq_of_homotopic hhom]
    simp only [f2, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
      ContinuousMap.circleDegree_zpowContinuousMap, zero_add]
  omega

/-- Non-emptiness of the finite spectrum of the two-dimensional generalized matrix `p`-Laplacian
eigenvalue problem `Mᴴ (|M₂ z|^{p-2} ∘ M z) = λ |z|^{p-2} ∘ z` for all `p ≥ 2` and arbitrary
matrices `M, M₂ ∈ ℂ^{2×2}` (Corollary 3.7 of the paper). -/
theorem genPLaplacian_dimTwo_nonempty_spectrum {p : ℝ} (hp : 2 ≤ p)
    (M M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)).Nonempty := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact genPLaplacian_p_eq_two_nonempty_spectrum M M₂
  · by_cases hM : IsUnit M
    · by_cases hM₂ : IsUnit M₂
      · by_cases hb : dimTwoInfB p M M₂ 0 = 0
        · exact ⟨(dimTwoInfC p M M₂ 0 : ℂ), mem_finiteSpectrum_iff.mpr ⟨dimTwoInfVec 0,
            isEigenvector_iff.mp (dimTwo_eigenvector_inf_of_eq_zero hb)⟩⟩
        · obtain ⟨w, hw⟩ := exists_dimTwoElimEq_zero hgt M M₂ hb
          exact ⟨(dimTwoCoeffA p M M₂ w : ℂ) + dimTwoCoeffB p M M₂ w * w,
            mem_finiteSpectrum_iff.mpr ⟨dimTwoZVec w,
              isEigenvector_iff.mp (dimTwo_eigenvector_of_eq_zero hw)⟩⟩
      · exact ⟨0, genPLaplacian_zero_mem_of_not_isUnit_mid hgt hM₂⟩
    · exact ⟨0, genPLaplacian_zero_mem_of_not_isUnit_right hM⟩

/-! ### Diagonal unitary congruence and Erratum 3 discrepancies (`folded.tex:959-1033`) -/

private lemma diagonal_conjTranspose_mul_diagonal {n : ℕ} {u : Fin n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) :
    (Matrix.diagonal u)ᴴ * Matrix.diagonal u = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Complex.star_def]
      rw [mul_comm, complex_mul_conj_eq_norm_sq, hu i]
      simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro k _
      by_cases hik : k = i
      · subst hik
        simp [hij]
      · simp [hik]

private lemma diagonal_mul_diagonal_conjTranspose {n : ℕ} {u : Fin n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) :
    Matrix.diagonal u * (Matrix.diagonal u)ᴴ = 1 := by
  have hconj : ∀ i, ‖conj (u i)‖ = 1 := fun i ↦ by simpa using hu i
  have hdiag : (Matrix.diagonal u)ᴴ = Matrix.diagonal (fun i ↦ conj (u i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [hdiag]
  have h1 := diagonal_conjTranspose_mul_diagonal hconj
  have h2 : (Matrix.diagonal fun i ↦ conj (u i))ᴴ = Matrix.diagonal u := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rwa [h2] at h1

private lemma matMul_diagonal_apply {n : ℕ} (u : Fin n → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    matMul (Matrix.diagonal u) z i = u i * z i := by
  simp [matMul_apply, Matrix.mulVec_diagonal]

private lemma matMul_diagonal_conjTranspose_apply {n : ℕ} (u : Fin n → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    matMul (Matrix.diagonal u)ᴴ z i = conj (u i) * z i := by
  have hdiag : (Matrix.diagonal u)ᴴ = Matrix.diagonal (fun k ↦ conj (u k)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
  rw [hdiag, matMul_diagonal_apply]

private lemma matMul_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    matMul M (x - y) = matMul M x - matMul M y := by
  ext i
  simp [matMul_apply, Matrix.mulVec_sub]

/-- Unitary diagonal congruence identity for the generalized matrix `p`-Laplacian operator:
for unitary diagonal matrices `D₁ = diag(u)` and `D₂ = diag(v)`, replacing `(M, M₂, z)` by
`(D₂ᴴ M D₁ᴴ, D₂ᴴ M₂ D₁ᴴ, D₁ z)` conjugates the residual `A(z) - λ B(z)` by `D₁`. -/
theorem cor3_7_diagonal_unitary_transform {n : ℕ} {p : ℝ}
    (M M₂ : Matrix (Fin n) (Fin n) ℂ) {u v : Fin n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (lam : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    matMul (Matrix.diagonal u)ᴴ
        (genPLaplacianA p ((Matrix.diagonal v)ᴴ * M * (Matrix.diagonal u)ᴴ)ᴴ
            ((Matrix.diagonal v)ᴴ * M₂ * (Matrix.diagonal u)ᴴ)
            ((Matrix.diagonal v)ᴴ * M * (Matrix.diagonal u)ᴴ)
            (matMul (Matrix.diagonal u) z) -
          lam • pLaplacianB p (matMul (Matrix.diagonal u) z)) =
      genPLaplacianA p Mᴴ M₂ M z - lam • pLaplacianB p z := by
  set D₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal u
  set D₂ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal v
  have hD₁_hu : D₁ᴴ * D₁ = 1 := diagonal_conjTranspose_mul_diagonal hu
  have hD₂_uh : D₂ * D₂ᴴ = 1 := diagonal_mul_diagonal_conjTranspose hv
  have hM' : matMul (D₂ᴴ * M * D₁ᴴ) (matMul D₁ z) = matMul D₂ᴴ (matMul M z) := by
    rw [← matMul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hD₁_hu, Matrix.mul_one, matMul_mul]
  have hM₂' : matMul (D₂ᴴ * M₂ * D₁ᴴ) (matMul D₁ z) = matMul D₂ᴴ (matMul M₂ z) := by
    rw [← matMul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hD₁_hu, Matrix.mul_one, matMul_mul]
  have hpv : pPowerVec p (matMul D₂ᴴ (matMul M₂ z)) (matMul D₂ᴴ (matMul M z)) =
      matMul D₂ᴴ (pPowerVec p (matMul M₂ z) (matMul M z)) := by
    ext i
    simp only [D₂, pPowerVec_apply, matMul_diagonal_conjTranspose_apply, norm_mul,
      Complex.norm_conj, hv i, one_mul]
    ring
  have hA : genPLaplacianA p (D₂ᴴ * M * D₁ᴴ)ᴴ (D₂ᴴ * M₂ * D₁ᴴ) (D₂ᴴ * M * D₁ᴴ) (matMul D₁ z) =
      matMul D₁ (genPLaplacianA p Mᴴ M₂ M z) := by
    rw [genPLaplacianA_def, genPLaplacianA_def, hM', hM₂', hpv]
    have hct : (D₂ᴴ * M * D₁ᴴ)ᴴ = D₁ * Mᴴ * D₂ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hct, ← matMul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hD₂_uh, Matrix.mul_one, matMul_mul]
  have hB : pLaplacianB p (matMul D₁ z) = matMul D₁ (pLaplacianB p z) := by
    ext i
    simp only [D₁, pLaplacianB_def, pPowerVec_apply, matMul_diagonal_apply, norm_mul, hu i,
      one_mul]
    ring
  rw [hA, hB, ← matMul_smul, ← matMul_sub, ← matMul_mul, hD₁_hu, one_matMul]

/-- Under the unitary diagonal transformation `D₁ = diag(1, α)` (`‖α‖ = 1`) and `D₂ = I`, the
scalar elimination equation `dimTwoElimEq` scales uniformly by `α`:
`F_{M D₁ᴴ, M₂ D₁ᴴ}(α w) = α F_{M, M₂}(w)`. In particular, the constant term also picks up the
factor `α`, rather than `conj α` as written in the paper's proof of Corollary 3.7. -/
theorem cor3_7_diag_one_alpha_elimEq {p : ℝ} (M M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    {α : ℂ} (hα : ‖α‖ = 1) (w : ℂ) :
    let D₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, α]
    dimTwoElimEq p (M * D₁ᴴ) (M₂ * D₁ᴴ) (α * w) = α * dimTwoElimEq p M M₂ w := by
  intro D₁
  have hα_mul : α * conj α = 1 := by
    rw [complex_mul_conj_eq_norm_sq, hα]
    simp
  have hD₁_hu : D₁ᴴ * D₁ = 1 := by
    refine diagonal_conjTranspose_mul_diagonal fun i ↦ ?_
    fin_cases i <;> simp [hα]
  have hz : dimTwoZVec (α * w) = matMul D₁ (dimTwoZVec w) := by
    ext i
    rw [matMul_diagonal_apply]
    fin_cases i <;> simp
  have hw_eq : ∀ i : Fin 2, dimTwoWeight p (M₂ * D₁ᴴ) (α * w) i = dimTwoWeight p M₂ w i := by
    intro i
    rw [dimTwoWeight_def, dimTwoWeight_def, hz, ← matMul_mul, Matrix.mul_assoc, hD₁_hu,
      Matrix.mul_one]
  have hM'_row0 : ∀ j : Fin 2, (M * D₁ᴴ)ᴴ 0 j = Mᴴ 0 j := by
    intro j
    simp [D₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hM'_row1 : ∀ j : Fin 2, (M * D₁ᴴ)ᴴ 1 j = α * Mᴴ 1 j := by
    intro j
    simp [D₁, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hA : dimTwoCoeffA p (M * D₁ᴴ) (M₂ * D₁ᴴ) (α * w) = dimTwoCoeffA p M M₂ w := by
    rw [dimTwoCoeffA_def, dimTwoCoeffA_def, hw_eq 0, hw_eq 1, hM'_row0 0, hM'_row0 1]
  have hC : dimTwoCoeffC p (M * D₁ᴴ) (M₂ * D₁ᴴ) (α * w) = dimTwoCoeffC p M M₂ w := by
    rw [dimTwoCoeffC_def, dimTwoCoeffC_def, hw_eq 0, hw_eq 1, hM'_row1 0, hM'_row1 1]
    simp [hα]
  have hB : dimTwoCoeffB p (M * D₁ᴴ) (M₂ * D₁ᴴ) (α * w) = conj α * dimTwoCoeffB p M M₂ w := by
    rw [dimTwoCoeffB_def, dimTwoCoeffB_def, hw_eq 0, hw_eq 1, hM'_row0 0, hM'_row0 1,
      hM'_row1 0, hM'_row1 1]
    simp only [map_mul]
    ring
  rw [dimTwoElimEq_def, dimTwoElimEq_def, hA, hC, hB, norm_mul, hα, one_mul]
  simp only [map_mul, starRingEnd_self_apply]
  linear_combination
    (dimTwoCoeffB p M M₂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * α * w ^ 2) * hα_mul

/-- Counterexample for `1 < p < 2` with singular `M₂`: with `M = ![![1, 1], ![0, 1]]` invertible
and `M₂ = ![![1, 0], ![0, 0]]` singular, every `z ∈ ℂ²` satisfies `(M₂ z)₁ = 0`. Since
`t ↦ t^{p-2}` diverges to `+∞` as `t → 0⁺` for `p < 2`, the natural domain
`{z ≠ 0 | ∀ i, (M₂ z)ᵢ ≠ 0}` of `|M₂ z|^{p-2}` is empty, refuting the proof's claim that any
nonzero vector in `ker M₂` is an eigenvector with eigenvalue `λ = 0` on the domain of
definition. -/
theorem erratum_cor3_7_domain_empty_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![0, 1]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
    IsUnit M ∧ ¬ IsUnit M₂ ∧
      Filter.Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), matMul M₂ z 1 = 0) ∧
      ({z : EuclideanSpace ℂ (Fin 2) | z ≠ 0 ∧ ∀ i : Fin 2, matMul M₂ z i ≠ 0} = ∅) := by
  intro M M₂
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [M]
  have hM₂ : ¬ IsUnit M₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [M₂]
  have hrow1 : ∀ z : EuclideanSpace ℂ (Fin 2), matMul M₂ z 1 = 0 := by
    intro z
    rw [matMul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [M₂]
  have hempty :
      {z : EuclideanSpace ℂ (Fin 2) | z ≠ 0 ∧ ∀ i : Fin 2, matMul M₂ z i ≠ 0} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hne
    exact hne 1 (hrow1 z)
  have hblowup :
      Filter.Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hcomp :
        (fun t : ℝ ↦ t ^ (p - 2)) = (fun s : ℝ ↦ s ^ (-(2 - p))) := by
      ext t
      congr 1
      ring
    rw [hcomp]
    have hpos : 0 < 2 - p := by linarith
    have hinv : Filter.Tendsto (fun t : ℝ ↦ t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero
    have hrpow : Filter.Tendsto (fun s : ℝ ↦ s ^ (2 - p)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hpos
    refine (hrpow.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [Function.comp_apply, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
  have hzero :
      Filter.Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (p - 1)) :=
      Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)
    have h0 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith : p - 1 ≠ 0)
    have htend := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at htend
  exact ⟨hM, hM₂, hblowup, hzero, hrow1, hempty⟩

/-- Counterexample at `p = 2` with singular `M₂`: for `M = I` (invertible) and `M₂ = 0`
(singular), the generalized `2`-Laplacian reduces to `z = λ z`, whose finite spectrum is `{1}`
and does not contain `0`. This refutes the proof's claim that any nonzero vector in `ker M₂` is
an eigenvector with eigenvalue `λ = 0`. -/
theorem erratum_cor3_7_p_eq_two_singular_M₂ :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := 0
    IsUnit M ∧ ¬ IsUnit M₂ ∧
      finiteSpectrum (genPLaplacianA 2 Mᴴ M₂ M) (pLaplacianB 2) = {1} ∧
      (0 : ℂ) ∉ finiteSpectrum (genPLaplacianA 2 Mᴴ M₂ M) (pLaplacianB 2) := by
  intro M M₂
  have hM : IsUnit M := isUnit_one
  have hM₂ : ¬ IsUnit M₂ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [M₂]
  have hspec : finiteSpectrum (genPLaplacianA 2 Mᴴ M₂ M) (pLaplacianB 2) = {1} := by
    ext lam
    simp only [mem_finiteSpectrum_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, heq⟩
      rw [genPLaplacianA_two, pLaplacianB_two] at heq
      simp only [M, Matrix.conjTranspose_one, one_mul, one_matMul] at heq
      have hsub : ((1 : ℂ) - lam) • z = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact heq
      rcases smul_eq_zero.mp hsub with hlam | hz0
      · exact (sub_eq_zero.mp hlam).symm
      · exact absurd hz0 hz
    · rintro rfl
      refine ⟨dimTwoZVec 0, dimTwoZVec_ne_zero 0, ?_⟩
      rw [genPLaplacianA_two, pLaplacianB_two]
      simp [M]
  refine ⟨hM, hM₂, hspec, ?_⟩
  rw [hspec]
  simp

end

end Papers.arxiv_2211_06051
