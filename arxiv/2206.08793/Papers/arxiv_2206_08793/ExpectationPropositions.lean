module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v1.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.Deterministic
public import Papers.arxiv_2206_08793.GaussianPreparatory

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# Expectation Propositions for General Non-Standard Gaussian Matrices

Formalizes Propositions 1 and 2 of Section `\label{sec:2:sub:2:sub:2}` of Diouane, Gürol,
Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v1`), together with spectral and concave
Frobenius identities for `sineMatrix`, mean-centering pushforwards for `matrixNormalMeasure`,
and integrability helpers used in Theorems 3, 4, and 5.

## Main declarations

* `Papers.arxiv_2206_08793.spectralNorm_sineMatrix_eq_phi`,
  `Papers.arxiv_2206_08793.frobNorm_sineMatrix_sq_le_card`, and
  `Papers.arxiv_2206_08793.frobNorm_sineMatrix_sq_le_phi_sq`: spectral and concave Frobenius
  identities relating `sineMatrix T` and `T`.
* `Papers.arxiv_2206_08793.prop_1`: Proposition 1 expectation bounds for
  `‖S_k‖₂`, `‖S_k‖_F²`, and `‖S_k‖_F`.
* `Papers.arxiv_2206_08793.prop_2`: Proposition 2 mean-shift perturbation
  bound in both Frobenius and spectral norms (with the `p < CovZ.rank` guard for nonzero `Zhat`).

## Source correspondence

* `main.tex`, Section `\label{sec:2:sub:2:sub:2}`:
  `\label{eq:relation_sigma_sin_tan}`, and `\label{prop:2}`.

## Formalization Notes

* `\label{prop:2}` (`main.tex:676, 680`) states `p ≤ min(rank(A), rank(Cov(Z)))` while dividing
  by `r - p` (`r = rank(Cov(Z))`). When `p = r` and `Zhat ≠ 0`, `r - p = 0` invalidates the
  stated bound; `prop_2` requires `p < CovZ.rank`. See `README.md#formalization-notes` and
  `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2206_08793

/-! ### 1. Matrix Measurability, Centering, and Projector Integrability Helpers -/

section Helpers

private lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {m n : Type*}
    {f g : α → Matrix m n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x + g x := by
  rw [Matrix.measurable_iff]; intro i j
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hf).add
    ((Matrix.measurable_apply (i := i) (j := j)).comp hg)

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : Type*}
    {f g : α → Matrix m n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x - g x := by
  rw [Matrix.measurable_iff]; intro i j
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hf).sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp hg)

private lemma measurable_matrix_const_mul {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) :
    Measurable fun X : Matrix (Fin m) (Fin n) ℝ ↦ M * X := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ ↦
    measurable_const.mul (Matrix.measurable_apply (i := a) (j := j))

private lemma measurable_matrix_mul_sub {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun X : Matrix (Fin m) (Fin n) ℝ ↦ M * (X - C) :=
  (measurable_matrix_const_mul M).comp (measurable_matrix_sub measurable_id measurable_const)

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {l m n : ℕ}
    {f : α → Matrix (Fin l) (Fin m) ℝ} {g : α → Matrix (Fin m) (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x * g x := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ ↦
    ((Matrix.measurable_apply (i := i) (j := a)).comp hf).mul
      ((Matrix.measurable_apply (i := a) (j := j)).comp hg)

private lemma measurable_matrix_transpose {α : Type*} [MeasurableSpace α] {m n : Type*}
    {f : α → Matrix m n ℝ} (hf : Measurable f) : Measurable fun x ↦ (f x)ᵀ := by
  rw [Matrix.measurable_iff]; intro i j
  exact (Matrix.measurable_apply (i := j) (j := i)).comp hf

private lemma measurable_matrix_det {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.det) := by
  have hdet : (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M (σ i) i := by
    funext M
    simp only [Matrix.det_apply']
  rw [hdet]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
  exact Finset.measurable_prod _ fun i _ ↦ Matrix.measurable_apply (i := σ i) (j := i)

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹) := by
  rw [Matrix.measurable_iff]; intro i j
  have hinv : (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹ i j) =
      fun M ↦ M.det⁻¹ * M.adjugate i j := by
    funext M
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [hinv]
  refine measurable_matrix_det.inv.mul ?_
  have hadj : (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.adjugate i j) =
      fun M ↦ (M.updateRow j (Pi.single i (1 : ℝ))).det := by
    funext M; exact Matrix.adjugate_apply M i j
  rw [hadj]
  refine measurable_matrix_det.comp ?_
  rw [Matrix.measurable_iff]; intro a b
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact measurable_const
  · simp only [Matrix.updateRow_ne ha]; exact Matrix.measurable_apply (i := a) (j := b)

private lemma measurable_matrix_trace {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.trace) :=
  Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply (i := i) (j := i)

/-- Measurability of `Z ↦ frobNorm ((Z - Zhat).complRangeProjector * M)`. -/
theorem measurable_complRangeProjector_mul_frob {n m p : ℕ}
    (Zhat : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      frobNorm ((Z - Zhat).complRangeProjector * M) :=
  continuous_frobNorm.measurable.comp
    (measurable_matrix_mul
      ((Matrix.measurable_complRangeProjector (m := n) (n := p)).comp
        (measurable_matrix_sub measurable_id measurable_const))
      measurable_const)

/-- Measurability of `Z ↦ Matrix.spectralNorm ((Z - Zhat).complRangeProjector * M)`. -/
theorem measurable_complRangeProjector_mul_spectral {n m p : ℕ}
    (Zhat : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      Matrix.spectralNorm ((Z - Zhat).complRangeProjector * M) :=
  continuous_spectralNorm.measurable.comp
    (measurable_matrix_mul
      ((Matrix.measurable_complRangeProjector (m := n) (n := p)).comp
        (measurable_matrix_sub measurable_id measurable_const))
      measurable_const)

/-- Integrability of `Z ↦ frobNorm ((Z - Zhat).complRangeProjector * M)` under any probability
measure. -/
theorem integrable_complRangeProjector_frob {n m p : ℕ}
    (μ : Measure (Matrix (Fin n) (Fin p) ℝ)) [IsProbabilityMeasure μ]
    (Zhat : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Integrable (fun Z ↦ frobNorm ((Z - Zhat).complRangeProjector * M)) μ := by
  refine Integrable.of_bound
    (measurable_complRangeProjector_mul_frob Zhat M).aestronglyMeasurable
    (frobNorm M) (ae_of_all _ fun Z ↦ ?_)
  rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
  exact frobNorm_complRangeProjector_mul_le (Z - Zhat) M

/-- Integrability of `Z ↦ frobNorm ((Z - Zhat).complRangeProjector * M) ^ 2` under any
probability measure. -/
theorem integrable_complRangeProjector_frob_sq {n m p : ℕ}
    (μ : Measure (Matrix (Fin n) (Fin p) ℝ)) [IsProbabilityMeasure μ]
    (Zhat : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Integrable (fun Z ↦ frobNorm ((Z - Zhat).complRangeProjector * M) ^ 2) μ := by
  refine Integrable.of_bound
    ((measurable_complRangeProjector_mul_frob Zhat M).pow_const 2).aestronglyMeasurable
    (frobNorm M ^ 2) (ae_of_all _ fun Z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_complRangeProjector_mul_le (Z - Zhat) M) 2

/-- Integrability of `Z ↦ Matrix.spectralNorm ((Z - Zhat).complRangeProjector * M)` under any
probability measure. -/
theorem integrable_complRangeProjector_spectral {n m p : ℕ}
    (μ : Measure (Matrix (Fin n) (Fin p) ℝ)) [IsProbabilityMeasure μ]
    (Zhat : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Integrable (fun Z ↦ Matrix.spectralNorm ((Z - Zhat).complRangeProjector * M)) μ := by
  refine Integrable.of_bound
    (measurable_complRangeProjector_mul_spectral Zhat M).aestronglyMeasurable
    (Matrix.spectralNorm M) (ae_of_all _ fun Z ↦ ?_)
  rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _)]
  exact spectralNorm_complRangeProjector_mul_le (Z - Zhat) M

/-- Centering pushforward of `matrixNormalMeasure Zhat CovZ 1` by subtraction of `Zhat`. -/
theorem map_sub_matrixNormalMeasure {n p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef) :
    (matrixNormalMeasure Zhat CovZ 1).map (fun Z ↦ Z - Zhat) =
      matrixNormalMeasure 0 CovZ 1 := by
  have hfn : (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat) =
      fun Z ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * Z * (1 : Matrix (Fin p) (Fin p) ℝ) + (-Zhat) := by
    funext Z; simp [sub_eq_add_neg]
  rw [hfn, map_mul_mul_add_matrixNormalMeasure Zhat hCov Matrix.PosSemidef.one 1 1 (-Zhat)]
  simp

/-- Frobenius expectation reduction of `(Z - Zhat).complRangeProjector * M` to centered
`matrixNormalMeasure 0 CovZ 1`. -/
theorem integral_sub_complRangeProjector_frob {n m p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    ∫ Z : Matrix (Fin n) (Fin p) ℝ,
        frobNorm ((Z - Zhat).complRangeProjector * M) ∂matrixNormalMeasure Zhat CovZ 1 =
      ∫ W : Matrix (Fin n) (Fin p) ℝ,
        frobNorm (W.complRangeProjector * M) ∂matrixNormalMeasure 0 CovZ 1 := by
  have hm_sub : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat :=
    measurable_matrix_sub measurable_id measurable_const
  have hm_fW : Measurable fun W : Matrix (Fin n) (Fin p) ℝ ↦
      frobNorm (W.complRangeProjector * M) := by
    simpa only [sub_zero] using
      measurable_complRangeProjector_mul_frob (0 : Matrix (Fin n) (Fin p) ℝ) M
  rw [← map_sub_matrixNormalMeasure Zhat hCov,
    integral_map hm_sub.aemeasurable hm_fW.aestronglyMeasurable]

/-- Spectral-norm expectation reduction of `(Z - Zhat).complRangeProjector * M` to centered
`matrixNormalMeasure 0 CovZ 1`. -/
theorem integral_sub_complRangeProjector_spectral {n m p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    ∫ Z : Matrix (Fin n) (Fin p) ℝ,
        Matrix.spectralNorm ((Z - Zhat).complRangeProjector * M)
          ∂matrixNormalMeasure Zhat CovZ 1 =
      ∫ W : Matrix (Fin n) (Fin p) ℝ,
        Matrix.spectralNorm (W.complRangeProjector * M) ∂matrixNormalMeasure 0 CovZ 1 := by
  have hm_sub : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat :=
    measurable_matrix_sub measurable_id measurable_const
  have hm_sW : Measurable fun W : Matrix (Fin n) (Fin p) ℝ ↦
      Matrix.spectralNorm (W.complRangeProjector * M) := by
    simpa only [sub_zero] using
      measurable_complRangeProjector_mul_spectral (0 : Matrix (Fin n) (Fin p) ℝ) M
  rw [← map_sub_matrixNormalMeasure Zhat hCov,
    integral_map hm_sub.aemeasurable hm_sW.aestronglyMeasurable]

end Helpers

/-! ### 2. Spectral and Frobenius Identities for `sineMatrix` and Proposition 1 -/

section Proposition1

private lemma sineMatrix_transpose_mul_self_eq {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    (sineMatrix T)ᵀ * sineMatrix T = 1 - (1 + Tᵀ * T)⁻¹ := by
  have h1 : (1 + T * Tᵀ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose T)
  have h2 : (1 + Tᵀ * T).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self T)
  have hinv_psd : ((1 + T * Tᵀ)⁻¹).PosSemidef := h1.inv.posSemidef
  have hH_symm : (CFC.sqrt (1 + T * Tᵀ)⁻¹)ᵀ = CFC.sqrt (1 + T * Tᵀ)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + T * Tᵀ)⁻¹)).isHermitian.eq
  have hH_sq : CFC.sqrt (1 + T * Tᵀ)⁻¹ * CFC.sqrt (1 + T * Tᵀ)⁻¹ = (1 + T * Tᵀ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hinv_psd.nonneg
  have hdet1 : IsUnit (1 + T * Tᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit
  have hdet2 : IsUnit (1 + Tᵀ * T).det := (Matrix.isUnit_iff_isUnit_det _).mp h2.isUnit
  have hinter : Tᵀ * (1 + T * Tᵀ) = (1 + Tᵀ * T) * Tᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hpush : (1 + Tᵀ * T)⁻¹ * Tᵀ = Tᵀ * (1 + T * Tᵀ)⁻¹ := by
    calc (1 + Tᵀ * T)⁻¹ * Tᵀ
        = (1 + Tᵀ * T)⁻¹ * (Tᵀ * (1 + T * Tᵀ)) * (1 + T * Tᵀ)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet1, Matrix.mul_one]
      _ = ((1 + Tᵀ * T)⁻¹ * (1 + Tᵀ * T)) * Tᵀ * (1 + T * Tᵀ)⁻¹ := by
            rw [hinter, ← Matrix.mul_assoc]
      _ = Tᵀ * (1 + T * Tᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mul]
  rw [sineMatrix_def, Matrix.transpose_mul, hH_symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt (1 + T * Tᵀ)⁻¹), hH_sq, ← Matrix.mul_assoc,
    ← hpush, Matrix.mul_assoc]
  calc (1 + Tᵀ * T)⁻¹ * (Tᵀ * T)
      = (1 + Tᵀ * T)⁻¹ * ((1 + Tᵀ * T) - 1) := by rw [add_sub_cancel_left]
    _ = 1 - (1 + Tᵀ * T)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet2, Matrix.mul_one]

private lemma sineMatrix_eigen_decomp {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    ∃ (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      Tᵀ * T = U * Matrix.diagonal lam * Uᵀ ∧
      (sineMatrix T)ᵀ * sineMatrix T =
        U * Matrix.diagonal (fun i ↦ lam i / (1 + lam i)) * Uᵀ := by
  have hM : (Tᵀ * T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T
  let hH := hM.isHermitian
  let U : Matrix (Fin k) (Fin k) ℝ := hH.eigenvectorUnitary
  let lam : Fin k → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.2
  have hU_left : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mem.1
  have hU_right : U * Uᵀ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mem.2
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ hM.eigenvalues_nonneg i
  have hM_eq : Tᵀ * T = U * Matrix.diagonal lam * Uᵀ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp, Matrix.mul_assoc] using hH.spectral_theorem
  have h1M_eq : 1 + Tᵀ * T = U * Matrix.diagonal (fun i ↦ 1 + lam i) * Uᵀ := by
    calc 1 + Tᵀ * T
        = U * (1 : Matrix (Fin k) (Fin k) ℝ) * Uᵀ + U * Matrix.diagonal lam * Uᵀ := by
            rw [Matrix.mul_one, hU_right, hM_eq]
      _ = U * (1 + Matrix.diagonal lam) * Uᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i ↦ 1 + lam i) * Uᵀ := by
            rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  have h1M_inv : (1 + Tᵀ * T)⁻¹ = U * Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1M_eq]
    calc (U * Matrix.diagonal (fun i ↦ 1 + lam i) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ 1 + lam i) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ 1 + lam i) *
            Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹)) * Uᵀ := by
            rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag1 : Matrix.diagonal (fun i ↦ (1 + lam i) * (1 + lam i)⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]
              congr 1; funext i
              exact mul_inv_cancel₀ (by linarith [hlam_nn i])
            rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hU_right]
  refine ⟨U, lam, hU_left, hU_right, hlam_nn, hM_eq, ?_⟩
  rw [sineMatrix_transpose_mul_self_eq, h1M_inv]
  calc 1 - U * Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹) * Uᵀ
      = U * (1 : Matrix (Fin k) (Fin k) ℝ) * Uᵀ -
          U * Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹) * Uᵀ := by
          rw [Matrix.mul_one, hU_right]
    _ = U * (1 - Matrix.diagonal (fun i ↦ (1 + lam i)⁻¹)) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = U * Matrix.diagonal (fun i ↦ lam i / (1 + lam i)) * Uᵀ := by
          rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
          refine congrArg (fun d ↦ U * Matrix.diagonal d * Uᵀ) (funext fun i ↦ ?_)
          have hpos : 1 + lam i ≠ 0 := by linarith [hlam_nn i]
          field_simp [hpos]; ring

private lemma spectralNorm_orthogonal_conj {k : ℕ} {U D : Matrix (Fin k) (Fin k) ℝ}
    (hU_left : Uᵀ * U = 1) :
    Matrix.spectralNorm (U * D * Uᵀ) = Matrix.spectralNorm D := by
  have hU_orth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU_left
  rw [hU_orth.spectralNorm_mul_transpose_right, hU_orth.spectralNorm_mul_left]

/-- Spectral norm of a nonnegative diagonal matrix equals its maximum entry. -/
theorem spectralNorm_diagonal_eq_max {k : ℕ} {d : Fin k → ℝ}
    (hd : ∀ i, 0 ≤ d i) (i₀ : Fin k) (hi₀ : ∀ i, d i ≤ d i₀) :
    Matrix.spectralNorm (Matrix.diagonal d) = d i₀ := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (hd i₀)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hd i₀) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
      change ((Matrix.diagonal d) *ᵥ x.ofLp) i = _; rw [Matrix.mulVec_diagonal]
    change ‖((Matrix.diagonal d).toEuclideanLin x).ofLp i‖ ^ 2 ≤ d i₀ ^ 2 * ‖x.ofLp i‖ ^ 2
    rw [happ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i) (hi₀ i) 2) (sq_nonneg _)
  · let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal d) e0
    rw [he0, mul_one] at hnorm
    have happ : ((Matrix.diagonal d).toEuclideanLin e0).ofLp i₀ = d i₀ := by
      change ((Matrix.diagonal d) *ᵥ e0.ofLp) i₀ = _
      rw [Matrix.mulVec_diagonal]; simp [e0]
    have hge := PiLp.norm_apply_le ((Matrix.diagonal d).toEuclideanLin e0) i₀
    change |((Matrix.diagonal d).toEuclideanLin e0).ofLp i₀| ≤ _ at hge
    rw [happ, abs_of_nonneg (hd i₀)] at hge
    exact hge.trans hnorm

/-- Exact spectral-norm identity relating `sineMatrix T` and `T`:
`‖sineMatrix T‖₂ = φ(‖T‖₂)`. -/
theorem spectralNorm_sineMatrix_eq_phi {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    Matrix.spectralNorm (sineMatrix T) = phi (Matrix.spectralNorm T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hT0 : T = 0 := Subsingleton.elim _ _
    have hS0 : sineMatrix T = 0 := Subsingleton.elim _ _
    rw [hS0, hT0, Matrix.spectralNorm_zero, phi_zero]
  · obtain ⟨U, lam, hU_left, _, hlam_nn, hM_eq, hS_eq⟩ := sineMatrix_eigen_decomp T
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hT_sq : Matrix.spectralNorm T ^ 2 = lam i₀ := by
      rw [← Matrix.spectralNorm_transpose_mul_self, hM_eq,
        spectralNorm_orthogonal_conj hU_left,
        spectralNorm_diagonal_eq_max hlam_nn i₀ fun i ↦ hi₀ i (Finset.mem_univ i)]
    have hdiv_nn : ∀ i, 0 ≤ lam i / (1 + lam i) := fun i ↦
      div_nonneg (hlam_nn i) (by linarith [hlam_nn i])
    have hdiv_max : ∀ i, lam i / (1 + lam i) ≤ lam i₀ / (1 + lam i₀) := fun i ↦ by
      have h1 : 0 < 1 + lam i := by linarith [hlam_nn i]
      have h2 : 0 < 1 + lam i₀ := by linarith [hlam_nn i₀]
      have hlam := hi₀ i (Finset.mem_univ i)
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
    have hS_sq : Matrix.spectralNorm (sineMatrix T) ^ 2 =
        phi (Matrix.spectralNorm T) ^ 2 := by
      rw [← Matrix.spectralNorm_transpose_mul_self, hS_eq,
        spectralNorm_orthogonal_conj hU_left,
        spectralNorm_diagonal_eq_max hdiv_nn i₀ hdiv_max, phi_sq, hT_sq]
    exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _)
      (phi_nonneg (Matrix.spectralNorm_nonneg _))).mp hS_sq

/-- Deterministic bound `‖sineMatrix T‖_F² ≤ k`. -/
theorem frobNorm_sineMatrix_sq_le_card {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    frobNorm (sineMatrix T) ^ 2 ≤ k := by
  obtain ⟨U, lam, hU_left, _, hlam_nn, _, hS_eq⟩ := sineMatrix_eigen_decomp T
  rw [frobNorm_sq_eq_trace_transpose_mul, hS_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hU_left, Matrix.one_mul, Matrix.trace_diagonal]
  calc ∑ i : Fin k, lam i / (1 + lam i)
      ≤ ∑ _i : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpos : 0 < 1 + lam i := by linarith [hlam_nn i]
          exact (div_le_one hpos).mpr (by linarith)
    _ = k := by simp

/-- Concave Frobenius bound on `sineMatrix T` (`1 ≤ k`):
`‖sineMatrix T‖_F² ≤ k * φ(‖T‖_F / √k)²`. -/
theorem frobNorm_sineMatrix_sq_le_phi_sq {r k : ℕ} (hk : 1 ≤ k) (T : Matrix (Fin r) (Fin k) ℝ) :
    frobNorm (sineMatrix T) ^ 2 ≤ (k : ℝ) * phi (frobNorm T / Real.sqrt k) ^ 2 := by
  obtain ⟨U, lam, hU_left, _, hlam_nn, hM_eq, hS_eq⟩ := sineMatrix_eigen_decomp T
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hT_tr : frobNorm T ^ 2 = ∑ i : Fin k, lam i := by
    rw [frobNorm_sq_eq_trace_transpose_mul, hM_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hU_left, Matrix.one_mul, Matrix.trace_diagonal]
  have hS_tr : frobNorm (sineMatrix T) ^ 2 = ∑ i : Fin k, lam i / (1 + lam i) := by
    rw [frobNorm_sq_eq_trace_transpose_mul, hS_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hU_left, Matrix.one_mul, Matrix.trace_diagonal]
  let mu : ℝ := frobNorm T ^ 2 / k
  have hmu_nn : 0 ≤ mu := div_nonneg (sq_nonneg _) hk_pos.le
  have hphi_eq : phi (frobNorm T / Real.sqrt k) ^ 2 = mu / (1 + mu) := by
    rw [phi_sq, div_pow, Real.sq_sqrt hk_pos.le]
  rw [hS_tr, hphi_eq]
  have hsum_lam : ∑ i : Fin k, (lam i - mu) = 0 := by
    rw [Finset.sum_sub_distrib, ← hT_tr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [mu]; field_simp [hk_pos.ne']; ring
  calc ∑ i : Fin k, lam i / (1 + lam i)
      ≤ ∑ i : Fin k, (mu / (1 + mu) + (lam i - mu) / (1 + mu) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ div_one_add_le_tangent (hlam_nn i) hmu_nn
    _ = (∑ _i : Fin k, mu / (1 + mu)) + (∑ i : Fin k, (lam i - mu)) / (1 + mu) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact (Finset.sum_div _ _ _).symm
    _ = (k : ℝ) * (mu / (1 + mu)) := by
          rw [hsum_lam, zero_div, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma measurable_tangentMatrix_of_svd {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) :
    Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      tangentMatrix ((svdLeftTop D k hkn)ᵀ * (Z - Zhat))
        ((svdLeftBot D k hkn)ᵀ * (Z - Zhat)) := by
  have hm_top : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      (svdLeftTop D k hkn)ᵀ * (Z - Zhat) := measurable_matrix_mul_sub _ Zhat
  have hm_bot : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      (svdLeftBot D k hkn)ᵀ * (Z - Zhat) := measurable_matrix_mul_sub _ Zhat
  simp_rw [tangentMatrix_def]
  exact measurable_matrix_mul hm_bot (Matrix.measurable_pinv.comp hm_top)

/-- **Proposition 1**: for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef`,
`Cov_k` invertible, `1 ≤ k`, and `k + 1 < p`, setting
`T_k = (U_⊥ᵀ (Z - Zhat)) (U_kᵀ (Z - Zhat))†` and `S_k = (I + T_k T_kᵀ)^{-1/2} T_k`:
1. `𝔼[‖S_k‖₂] ≤ φ(c_2^{tot}(CovZ, I_k))`,
2. `𝔼[‖S_k‖_F²] ≤ k · φ(√(c_F^{tot}(CovZ, I_k)) / √k)²`, and
3. `𝔼[‖S_k‖_F] ≤ √k · φ(√(c_F^{tot}(CovZ, I_k)) / √k)`. -/
theorem prop_1 {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let T_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
      tangentMatrix ((svdLeftTop D k hkn)ᵀ * (Z - Zhat)) ((svdLeftBot D k hkn)ᵀ * (Z - Zhat))
    let S_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
      sineMatrix (T_k Z)
    Integrable (fun Z ↦ Matrix.spectralNorm (S_k Z)) μ ∧
      (∫ Z, Matrix.spectralNorm (S_k Z) ∂μ ≤ phi (cTotSp D hkn p CovZ 1)) ∧
      Integrable (fun Z ↦ frobNorm (S_k Z) ^ 2) μ ∧
      (∫ Z, frobNorm (S_k Z) ^ 2 ∂μ ≤
        (k : ℝ) * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k) ^ 2) ∧
      Integrable (fun Z ↦ frobNorm (S_k Z)) μ ∧
      (∫ Z, frobNorm (S_k Z) ∂μ ≤
        Real.sqrt k * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k)) := by
  intro μ T_k S_k
  have hm_T : Measurable T_k := measurable_tangentMatrix_of_svd D hkn Zhat
  have hm_phi : Measurable phi :=
    measurable_id.div ((measurable_const.add (measurable_id.pow_const 2)).sqrt)
  have hm_spec_S : Measurable fun Z ↦ Matrix.spectralNorm (S_k Z) := by
    have heq : (fun Z ↦ Matrix.spectralNorm (S_k Z)) =
        fun Z ↦ phi (Matrix.spectralNorm (T_k Z)) :=
      funext fun Z ↦ spectralNorm_sineMatrix_eq_phi (T_k Z)
    rw [heq]
    exact hm_phi.comp (continuous_spectralNorm.measurable.comp hm_T)
  have hm_frob_sq_S : Measurable fun Z ↦ frobNorm (S_k Z) ^ 2 := by
    have heq : (fun Z ↦ frobNorm (S_k Z) ^ 2) =
        fun Z ↦ ((1 : Matrix (Fin k) (Fin k) ℝ) - (1 + (T_k Z)ᵀ * T_k Z)⁻¹).trace := by
      funext Z
      rw [frobNorm_sq_eq_trace_transpose_mul, sineMatrix_transpose_mul_self_eq]
    rw [heq]
    refine measurable_matrix_trace.comp (measurable_matrix_sub measurable_const ?_)
    exact measurable_matrix_inv.comp
      (measurable_matrix_add measurable_const
        (measurable_matrix_mul (measurable_matrix_transpose hm_T) hm_T))
  have hm_frob_S : Measurable fun Z ↦ frobNorm (S_k Z) := by
    have heq : (fun Z ↦ frobNorm (S_k Z)) = fun Z ↦ Real.sqrt (frobNorm (S_k Z) ^ 2) :=
      funext fun Z ↦ (Real.sqrt_sq (frobNorm_nonneg _)).symm
    rw [heq]
    exact hm_frob_sq_S.sqrt
  have hint_spec_S : Integrable (fun Z ↦ Matrix.spectralNorm (S_k Z)) μ := by
    refine Integrable.of_bound hm_spec_S.aestronglyMeasurable 1 (ae_of_all _ fun Z ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _), spectralNorm_sineMatrix_eq_phi]
    exact phi_le_one _
  have hint_frob_sq_S : Integrable (fun Z ↦ frobNorm (S_k Z) ^ 2) μ := by
    refine Integrable.of_bound hm_frob_sq_S.aestronglyMeasurable (k : ℝ) (ae_of_all _ fun Z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact frobNorm_sineMatrix_sq_le_card (T_k Z)
  have hint_frob_S : Integrable (fun Z ↦ frobNorm (S_k Z)) μ := by
    refine Integrable.of_bound hm_frob_S.aestronglyMeasurable (Real.sqrt k)
      (ae_of_all _ fun Z ↦ ?_)
    rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
    exact Real.le_sqrt_of_sq_le (frobNorm_sineMatrix_sq_le_card (T_k Z))
  obtain ⟨hint_L6_sp, hL6_sp, hint_L6_frob, hL6_frob⟩ :=
    lemma_6 D hkn hkp Zhat hCov hunit (1 : Matrix (Fin k) (Fin k) ℝ)
  have hT_sp_eq : (fun Z ↦ Matrix.spectralNorm (T_k Z * (1 : Matrix (Fin k) (Fin k) ℝ))) =
      fun Z ↦ Matrix.spectralNorm (T_k Z) := funext fun Z ↦ by rw [Matrix.mul_one]
  have hT_frob_eq : (fun Z ↦ frobNorm (T_k Z * (1 : Matrix (Fin k) (Fin k) ℝ)) ^ 2) =
      fun Z ↦ frobNorm (T_k Z) ^ 2 := funext fun Z ↦ by rw [Matrix.mul_one]
  rw [hT_sp_eq] at hint_L6_sp hL6_sp
  rw [hT_frob_eq] at hint_L6_frob hL6_frob
  have hspec_bound : ∫ Z, Matrix.spectralNorm (S_k Z) ∂μ ≤ phi (cTotSp D hkn p CovZ 1) := by
    let mu0 : ℝ := ∫ Z, Matrix.spectralNorm (T_k Z) ∂μ
    have hmu0_nn : 0 ≤ mu0 := integral_nonneg fun _ ↦ Matrix.spectralNorm_nonneg _
    let d0 : ℝ := (1 + mu0 ^ 2) * Real.sqrt (1 + mu0 ^ 2)
    have hpt : ∀ Z, Matrix.spectralNorm (S_k Z) ≤
        phi mu0 + (Matrix.spectralNorm (T_k Z) - mu0) / d0 := fun Z ↦ by
      rw [spectralNorm_sineMatrix_eq_phi]
      exact phi_le_tangent (Matrix.spectralNorm_nonneg _) hmu0_nn
    have hint_lin : Integrable (fun Z ↦ (Matrix.spectralNorm (T_k Z) - mu0) / d0) μ :=
      (hint_L6_sp.sub (integrable_const _)).div_const d0
    have hint_rhs : Integrable (fun Z ↦ phi mu0 + (Matrix.spectralNorm (T_k Z) - mu0) / d0) μ :=
      (integrable_const _).add hint_lin
    have hzero : ∫ Z, (Matrix.spectralNorm (T_k Z) - mu0) / d0 ∂μ = 0 := by
      rw [integral_div, integral_sub hint_L6_sp (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self, zero_div]
    calc ∫ Z, Matrix.spectralNorm (S_k Z) ∂μ
        ≤ ∫ Z, (phi mu0 + (Matrix.spectralNorm (T_k Z) - mu0) / d0) ∂μ :=
            integral_mono hint_spec_S hint_rhs hpt
      _ = phi mu0 + ∫ Z, (Matrix.spectralNorm (T_k Z) - mu0) / d0 ∂μ := by
            rw [integral_add (integrable_const _) hint_lin, integral_const, probReal_univ, one_smul]
      _ = phi mu0 := by rw [hzero, add_zero]
      _ ≤ phi (cTotSp D hkn p CovZ 1) := phi_mono hmu0_nn hL6_sp
  have hfrob_sq_bound : ∫ Z, frobNorm (S_k Z) ^ 2 ∂μ ≤
      (k : ℝ) * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k) ^ 2 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    let mu1 : ℝ := (∫ Z, frobNorm (T_k Z) ^ 2 ∂μ) / k
    have hmu1_nn : 0 ≤ mu1 := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hk_pos.le
    have hpt : ∀ Z, frobNorm (S_k Z) ^ 2 ≤
        (k : ℝ) * (mu1 / (1 + mu1) + (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2) :=
      fun Z ↦ by
        refine (frobNorm_sineMatrix_sq_le_phi_sq hk1 (T_k Z)).trans_eq' ?_ |>.trans ?_
        · rfl
        · rw [phi_sq, div_pow, Real.sq_sqrt hk_pos.le]
          refine mul_le_mul_of_nonneg_left
            (div_one_add_le_tangent (div_nonneg (sq_nonneg _) hk_pos.le) hmu1_nn) hk_pos.le
    have hint_lin : Integrable (fun Z ↦ (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2) μ :=
      ((hint_L6_frob.div_const (k : ℝ)).sub (integrable_const _)).div_const _
    have hint_rhs : Integrable (fun Z ↦ (k : ℝ) *
        (mu1 / (1 + mu1) + (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2)) μ :=
      ((integrable_const _).add hint_lin).const_mul _
    have hzero : ∫ Z, (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2 ∂μ = 0 := by
      rw [integral_div, integral_sub (hint_L6_frob.div_const _) (integrable_const _),
        integral_div, integral_const, probReal_univ, one_smul, sub_self, zero_div]
    calc ∫ Z, frobNorm (S_k Z) ^ 2 ∂μ
        ≤ ∫ Z, (k : ℝ) *
            (mu1 / (1 + mu1) + (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2) ∂μ :=
            integral_mono hint_frob_sq_S hint_rhs hpt
      _ = (k : ℝ) * (mu1 / (1 + mu1) +
            ∫ Z, (frobNorm (T_k Z) ^ 2 / k - mu1) / (1 + mu1) ^ 2 ∂μ) := by
            rw [integral_const_mul, integral_add (integrable_const _) hint_lin, integral_const,
              probReal_univ, one_smul]
      _ = (k : ℝ) * (mu1 / (1 + mu1)) := by rw [hzero, add_zero]
      _ = (k : ℝ) * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k) ^ 2 := by
            rw [phi_sq, div_pow, Real.sq_sqrt hk_pos.le,
              Real.sq_sqrt (cTotF_nonneg D hkn p CovZ 1), show mu1 = cTotF D hkn p CovZ 1 / k by
                dsimp [mu1]; rw [hL6_frob]]
  have hfrob_bound : ∫ Z, frobNorm (S_k Z) ∂μ ≤
      Real.sqrt k * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k) := by
    have hmem : MemLp (fun Z ↦ frobNorm (S_k Z)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hm_frob_S.aestronglyMeasurable).mpr
        (hint_frob_sq_S.congr (ae_of_all _ fun _ ↦ by
          simp [Real.norm_of_nonneg (frobNorm_nonneg _)]))
    have hv := variance_nonneg (fun Z ↦ frobNorm (S_k Z)) μ
    rw [variance_eq_sub hmem] at hv
    simp only [Pi.pow_apply] at hv
    have hsq : (∫ Z, frobNorm (S_k Z) ∂μ) ^ 2 ≤
        (Real.sqrt k * phi (Real.sqrt (cTotF D hkn p CovZ 1) / Real.sqrt k)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact (le_of_sub_nonneg hv).trans hfrob_sq_bound
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ frobNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (phi_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))))).mp hsq
  exact ⟨hint_spec_S, hspec_bound, hint_frob_sq_S, hfrob_sq_bound, hint_frob_S, hfrob_bound⟩

end Proposition1

/-! ### 3. Mean-Shift Perturbation Bound (Proposition 2) -/

section Proposition2

/-- Expected spectral norm of `(Z - Zhat)†` for `Z ~ N(Zhat, CovZ)` with `1 ≤ p < CovZ.rank`. -/
theorem integral_spectralNorm_pinv_sub_le {n p : ℕ} (hp1 : 1 ≤ p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ}
    (hCov : CovZ.PosSemidef) (hpr : p < CovZ.rank) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    Integrable (fun Z ↦ Matrix.spectralNorm (Z - Zhat).pinv) μ ∧
      (∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ ≤
        (Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) /
          Real.sqrt (covMinNonzeroEig CovZ hCov)) := by
  intro μ
  set r := CovZ.rank
  have hr_pos : 0 < r := by omega
  obtain ⟨Q_r, Λ_r, hQ_orth, hΛ_ge, hCov_eq⟩ := exists_thin_eig_posSemidef hCov
  set lam_r := covMinNonzeroEig CovZ hCov
  have hlam_pos : 0 < lam_r := covMinNonzeroEig_pos hCov hr_pos
  let B : Matrix (Fin n) (Fin r) ℝ := Q_r * Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j))
  have hB_tr : B * Bᵀ = CovZ := by
    have hΛ_nn : ∀ j, 0 ≤ Λ_r j := fun j ↦ hlam_pos.le.trans (hΛ_ge j)
    have hdiag : Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)) *
        (Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)))ᵀ = Matrix.diagonal Λ_r := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact Real.mul_self_sqrt (hΛ_nn j)
    calc (Q_r * Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j))) *
          (Q_r * Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)))ᵀ
        = Q_r * (Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)) *
            (Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)))ᵀ) * Q_rᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q_r * Matrix.diagonal Λ_r * Q_rᵀ := by rw [hdiag]
      _ = CovZ := hCov_eq.symm
  have hBB_gram : Bᵀ * B = Matrix.diagonal Λ_r := by
    have hQ_gram : Q_rᵀ * Q_r = 1 := Matrix.isOrthonormalCols_iff.mp hQ_orth
    have hΛ_nn : ∀ j, 0 ≤ Λ_r j := fun j ↦ hlam_pos.le.trans (hΛ_ge j)
    calc (Q_r * Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)))ᵀ *
          (Q_r * Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)))
        = Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)) * (Q_rᵀ * Q_r) *
            Matrix.diagonal (fun j ↦ Real.sqrt (Λ_r j)) := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal Λ_r := by
            rw [hQ_gram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 1; funext j; exact Real.mul_self_sqrt (hΛ_nn j)
  have hmap_sub := map_sub_matrixNormalMeasure Zhat hCov
  have hmap_BY : (stdGaussianMatrix r p).map (fun Y ↦ B * Y) = matrixNormalMeasure 0 CovZ 1 := by
    have hfn : (fun Y : Matrix (Fin r) (Fin p) ℝ ↦ B * Y) =
        fun Y ↦ B * Y * (1 : Matrix (Fin p) (Fin p) ℝ) + 0 := by funext Y; simp
    rw [stdGaussianMatrix_def, hfn,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one B 1 0]
    simp [hB_tr]
  have hae_YtY : ∀ᵐ Y ∂stdGaussianMatrix r p, (Yᵀ * Y).PosDef := by
    have hae := ae_posDef_mul_transpose_stdGaussianMatrix (k := p) (n := r) hpr.le
    rw [← map_transpose_stdGaussianMatrix] at hae
    have hs : MeasurableSet {G : Matrix (Fin p) (Fin r) ℝ | (G * Gᵀ).PosDef} := by
      simpa only [Set.preimage_ofPred_eq, coe_gramSym] using
        (isOpen_posDefMatrix p).measurableSet.preimage (measurable_gramSym p r)
    exact ((ae_map_iff (measurable_matrix_transpose measurable_id).aemeasurable hs).mp hae).mono
      fun Y hY ↦ by simpa only [Matrix.transpose_transpose, id_eq] using hY
  have hpt_le : ∀ᵐ Y ∂stdGaussianMatrix r p,
      Matrix.spectralNorm (B * Y).pinv ≤ (Real.sqrt lam_r)⁻¹ * Matrix.spectralNorm (Yᵀ).pinv := by
    filter_upwards [hae_YtY] with Y hYtY
    have hloew_diag : lam_r • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ Matrix.diagonal Λ_r := by
      rw [Matrix.le_iff, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      exact Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (hΛ_ge j)
    have hloew_BY : lam_r • (Yᵀ * Y) ≤ (B * Y)ᵀ * (B * Y) := by
      have hdiff : (B * Y)ᵀ * (B * Y) - lam_r • (Yᵀ * Y) =
          Yᴴ * (Matrix.diagonal Λ_r - lam_r • (1 : Matrix (Fin r) (Fin r) ℝ)) * Y := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hBB_gram, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [Matrix.le_iff, hdiff]
      exact (Matrix.le_iff.mp hloew_diag).conjTranspose_mul_mul_same Y
    have hlam_pd : (lam_r • (Yᵀ * Y)).PosDef := hYtY.smul hlam_pos
    have hBY_pd : ((B * Y)ᵀ * (B * Y)).PosDef := by
      rw [show (B * Y)ᵀ * (B * Y) = lam_r • (Yᵀ * Y) + ((B * Y)ᵀ * (B * Y) - lam_r • (Yᵀ * Y))
        by abel]
      exact hlam_pd.add_posSemidef (Matrix.le_iff.mp hloew_BY)
    have hBY_inj : Function.Injective (B * Y).mulVec :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (B * Y)).mp
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBY_pd.isUnit)
    have hBY_pinv : (B * Y).pinv * (B * Y).pinvᵀ = ((B * Y)ᵀ * (B * Y))⁻¹ := by
      let M := B * Y
      have hp1_eq : M.pinv = (Mᵀ * M)⁻¹ * Mᵀ := by
        simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.pinv_eq_of_mulVec_injective hBY_inj
      have hdet : IsUnit (Mᵀ * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hBY_pd.isUnit
      have hinv_symm : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      change M.pinv * M.pinvᵀ = (Mᵀ * M)⁻¹
      rw [hp1_eq, Matrix.transpose_mul ((Mᵀ * M)⁻¹) Mᵀ, Matrix.transpose_transpose, hinv_symm,
        Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    have hYt_pinv : (Yᵀ).pinvᵀ * (Yᵀ).pinv = (Yᵀ * Y)⁻¹ := by
      have h := (pinv_eq_of_posDef_mul_transpose (A := Yᵀ) (by simpa)).2.2.2
      simpa only [Matrix.transpose_transpose] using h
    have hinv_le : ((B * Y)ᵀ * (B * Y))⁻¹ ≤ (lam_r • (Yᵀ * Y))⁻¹ := hlam_pd.inv_le_inv hloew_BY
    have hinv_smul : (lam_r • (Yᵀ * Y))⁻¹ = lam_r⁻¹ • (Yᵀ * Y)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      have hdet : IsUnit (Yᵀ * Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hYtY.isUnit
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet, smul_smul,
        mul_inv_cancel₀ hlam_pos.ne', one_smul]
    rw [hinv_smul] at hinv_le
    have h1_psd : ((B * Y).pinv * (B * Y).pinvᵀ).PosSemidef := by
      rw [hBY_pinv]; exact hBY_pd.inv.posSemidef
    have h2_psd : (lam_r⁻¹ • (Yᵀ * Y)⁻¹).PosSemidef :=
      hYtY.inv.posSemidef.smul (inv_nonneg.mpr hlam_pos.le)
    have hmax := Matrix.IsSymm.maxEigenvalue_le_of_le h1_psd.isHermitian.isSymm
      h2_psd.isHermitian.isSymm (by rwa [← hBY_pinv] at hinv_le)
    rw [h1_psd.maxEigenvalue_eq_l2_opNorm, h2_psd.maxEigenvalue_eq_l2_opNorm,
      ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def, Matrix.spectralNorm_mul_transpose_self,
      Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hlam_pos.le),
      ← hYt_pinv, Matrix.spectralNorm_transpose_mul_self] at hmax
    have hsq : Matrix.spectralNorm (B * Y).pinv ^ 2 ≤
        ((Real.sqrt lam_r)⁻¹ * Matrix.spectralNorm (Yᵀ).pinv) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le]
      exact hmax
    exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Matrix.spectralNorm_nonneg _))).mp hsq
  obtain ⟨hint_Yt, hbound_Yt⟩ := integral_spectralNorm_pinv_stdGaussianMatrix_le hp1 hpr
  have hm_tr : Measurable (fun Y : Matrix (Fin r) (Fin p) ℝ ↦ Yᵀ) :=
    measurable_matrix_transpose measurable_id
  have hint_Yt' : Integrable (fun Y : Matrix (Fin r) (Fin p) ℝ ↦ Matrix.spectralNorm (Yᵀ).pinv)
      (stdGaussianMatrix r p) := by
    rw [← map_transpose_stdGaussianMatrix] at hint_Yt
    exact (integrable_map_measure (continuous_spectralNorm.measurable.comp
      Matrix.measurable_pinv).aestronglyMeasurable hm_tr.aemeasurable).mp hint_Yt
  have hbound_Yt' : ∫ Y : Matrix (Fin r) (Fin p) ℝ, Matrix.spectralNorm (Yᵀ).pinv
      ∂(stdGaussianMatrix r p) ≤ Real.exp 1 * Real.sqrt r / ((r : ℝ) - p) := by
    have heq := integral_map (f := fun G : Matrix (Fin p) (Fin r) ℝ ↦ Matrix.spectralNorm G.pinv)
      hm_tr.aemeasurable
      (continuous_spectralNorm.measurable.comp Matrix.measurable_pinv).aestronglyMeasurable
      (μ := stdGaussianMatrix r p)
    rw [map_transpose_stdGaussianMatrix] at heq
    exact heq.symm.trans_le hbound_Yt
  have hm_pinv : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Matrix.spectralNorm Z.pinv :=
    continuous_spectralNorm.measurable.comp Matrix.measurable_pinv
  have hm_BY : Measurable fun Y : Matrix (Fin r) (Fin p) ℝ ↦ B * Y :=
    measurable_matrix_const_mul B
  have hint_BY : Integrable (fun Y : Matrix (Fin r) (Fin p) ℝ ↦
      Matrix.spectralNorm (B * Y).pinv) (stdGaussianMatrix r p) := by
    refine (hint_Yt'.const_mul (Real.sqrt lam_r)⁻¹).mono'
      (hm_pinv.comp hm_BY).aestronglyMeasurable ?_
    filter_upwards [hpt_le] with Y hY
    rwa [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _)]
  have hint_0 : Integrable (fun W : Matrix (Fin n) (Fin p) ℝ ↦ Matrix.spectralNorm W.pinv)
      (matrixNormalMeasure 0 CovZ 1) := by
    rw [← hmap_BY]
    exact (integrable_map_measure hm_pinv.aestronglyMeasurable hm_BY.aemeasurable).mpr hint_BY
  have hm_sub : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat :=
    measurable_matrix_sub measurable_id measurable_const
  have hint_sub : Integrable (fun Z ↦ Matrix.spectralNorm (Z - Zhat).pinv) μ := by
    rw [← hmap_sub] at hint_0
    exact (integrable_map_measure hm_pinv.aestronglyMeasurable hm_sub.aemeasurable).mp hint_0
  have hbound : ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ ≤
      (Real.exp 1 * Real.sqrt r / ((r : ℝ) - p)) / Real.sqrt lam_r := by
    calc ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ
        = ∫ W, Matrix.spectralNorm W.pinv ∂(matrixNormalMeasure 0 CovZ 1) := by
            rw [← hmap_sub, integral_map hm_sub.aemeasurable hm_pinv.aestronglyMeasurable]
      _ = ∫ Y, Matrix.spectralNorm (B * Y).pinv ∂(stdGaussianMatrix r p) := by
            rw [← hmap_BY, integral_map hm_BY.aemeasurable hm_pinv.aestronglyMeasurable]
      _ ≤ ∫ Y, (Real.sqrt lam_r)⁻¹ * Matrix.spectralNorm (Yᵀ).pinv ∂(stdGaussianMatrix r p) :=
            integral_mono_ae hint_BY (hint_Yt'.const_mul _) hpt_le
      _ = (Real.sqrt lam_r)⁻¹ * ∫ Y, Matrix.spectralNorm (Yᵀ).pinv ∂(stdGaussianMatrix r p) :=
            integral_const_mul _ _
      _ ≤ (Real.sqrt lam_r)⁻¹ * (Real.exp 1 * Real.sqrt r / ((r : ℝ) - p)) :=
            mul_le_mul_of_nonneg_left hbound_Yt' (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.exp 1 * Real.sqrt r / ((r : ℝ) - p)) / Real.sqrt lam_r := by ring
  exact ⟨hint_sub, hbound⟩

/-- **Proposition 2**: for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef` and
`1 ≤ p < CovZ.rank`, letting `r = CovZ.rank` and `λ_r = covMinNonzeroEig CovZ hCov`:
1. `𝔼[‖(I - π(Z)) A‖_F - ‖(I - π(Z)) A_⊥‖_F] ≤`
   `(e √r / (r - p)) (‖Zhat‖₂ / √λ_r) ‖A_k‖_F + 𝔼[‖(I - π(Z - Zhat)) A_k‖_F]`,
2. `𝔼[‖(I - π(Z)) A‖₂ - ‖(I - π(Z)) A_⊥‖₂] ≤`
   `(e √r / (r - p)) (‖Zhat‖₂ / √λ_r) ‖A_k‖₂ + 𝔼[‖(I - π(Z - Zhat)) A_k‖₂]`. -/
theorem prop_2 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hp1 : 1 ≤ p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hpr : p < CovZ.rank) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let shift := (Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) *
      (Matrix.spectralNorm Zhat / Real.sqrt (covMinNonzeroEig CovZ hCov))
    (∫ Z, (frobNorm (Z.complRangeProjector * A) - frobNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
        shift * frobNorm A_k + ∫ Z, frobNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ) ∧
      (∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
          Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
        shift * Matrix.spectralNorm A_k +
          ∫ Z, Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ) := by
  intro μ A_k A_perp shift
  obtain ⟨hint_pinv, hpinv⟩ := integral_spectralNorm_pinv_sub_le hp1 Zhat hCov hpr
  have hae_Z : ∀ᵐ Z ∂μ, Z.rank = p := ae_rank_matrixNormalMeasure_of_posSemidef Zhat hCov hpr.le
  have hae_W : ∀ᵐ Z ∂μ, (Z - Zhat).rank = p :=
    ae_rank_sub_matrixNormalMeasure_of_posSemidef Zhat hCov hpr.le
  have hae_gap : ∀ᵐ Z ∂μ,
      Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) ≤
        Matrix.spectralNorm Zhat * Matrix.spectralNorm (Z - Zhat).pinv := by
    filter_upwards [hae_Z, hae_W] with Z hZ hW
    have hgap := spectralNorm_rangeProjector_sub_le (hW.trans hZ.symm)
    have hdiff : (Z - Zhat) - Z = -Zhat := by abel
    rwa [hdiff, Matrix.spectralNorm_neg] at hgap
  have hAA : A * Aᵀ = A_k * A_kᵀ + A_perp * A_perpᵀ :=
    mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm
  have hAsum : A_k + A_perp = A := svdTrunc_add_svdResidual_eq hD hkm hnm
  have hint_fA := integrable_complRangeProjector_frob μ 0 A
  have hint_fAp := integrable_complRangeProjector_frob μ 0 A_perp
  have hint_fAk := integrable_complRangeProjector_frob μ Zhat A_k
  have hint_sA := integrable_complRangeProjector_spectral μ 0 A
  have hint_sAp := integrable_complRangeProjector_spectral μ 0 A_perp
  have hint_sAk := integrable_complRangeProjector_spectral μ Zhat A_k
  simp only [sub_zero] at hint_fA hint_fAp hint_sA hint_sAp
  have hfrob_ae : ∀ᵐ Z ∂μ,
      frobNorm (Z.complRangeProjector * A) - frobNorm (Z.complRangeProjector * A_perp) ≤
        frobNorm ((Z - Zhat).complRangeProjector * A_k) +
          (Matrix.spectralNorm Zhat * frobNorm A_k) * Matrix.spectralNorm (Z - Zhat).pinv := by
    filter_upwards [hae_gap] with Z hgap
    set P := Z.complRangeProjector
    have hP_symm : Pᵀ = P := Matrix.transpose_complRangeProjector Z
    have hsq_eq : frobNorm (P * A) ^ 2 = frobNorm (P * A_k) ^ 2 + frobNorm (P * A_perp) ^ 2 := by
      calc frobNorm (P * A) ^ 2
          = ((P * A) * (P * A)ᵀ).trace := frobNorm_sq_eq_trace_mul_transpose _
        _ = (P * (A * Aᵀ) * P).trace := by
              rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
        _ = (P * A_k * A_kᵀ * P + P * A_perp * A_perpᵀ * P).trace := by
              rw [hAA, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = ((P * A_k) * (P * A_k)ᵀ).trace + ((P * A_perp) * (P * A_perp)ᵀ).trace := by
              rw [Matrix.trace_add]; simp only [Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
        _ = frobNorm (P * A_k) ^ 2 + frobNorm (P * A_perp) ^ 2 := by
              rw [frobNorm_sq_eq_trace_mul_transpose, frobNorm_sq_eq_trace_mul_transpose]
    have hle_PAk : frobNorm (P * A) - frobNorm (P * A_perp) ≤ frobNorm (P * A_k) := by
      have hsq : frobNorm (P * A) ^ 2 ≤ (frobNorm (P * A_perp) + frobNorm (P * A_k)) ^ 2 := by
        nlinarith [frobNorm_nonneg (P * A_perp), frobNorm_nonneg (P * A_k)]
      have h1 := (sq_le_sq₀ (frobNorm_nonneg _)
        (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).mp hsq
      linarith
    have hdecomp : P * A_k = (Z - Zhat).complRangeProjector * A_k +
        ((Z - Zhat).rangeProjector - Z.rangeProjector) * A_k := by
      dsimp only [P]
      rw [Matrix.complRangeProjector_eq_one_sub, Matrix.complRangeProjector_eq_one_sub]
      simp only [Matrix.sub_mul, Matrix.one_mul]; abel
    have htri : frobNorm (P * A_k) ≤ frobNorm ((Z - Zhat).complRangeProjector * A_k) +
        Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) * frobNorm A_k := by
      rw [hdecomp]
      exact (frobNorm_add_le _ _).trans (add_le_add le_rfl (frobNorm_mul_le_spectralNorm_mul _ _))
    calc frobNorm (P * A) - frobNorm (P * A_perp)
        ≤ frobNorm (P * A_k) := hle_PAk
      _ ≤ frobNorm ((Z - Zhat).complRangeProjector * A_k) +
            Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
              frobNorm A_k := htri
      _ ≤ frobNorm ((Z - Zhat).complRangeProjector * A_k) +
            (Matrix.spectralNorm Zhat * Matrix.spectralNorm (Z - Zhat).pinv) * frobNorm A_k :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hgap (frobNorm_nonneg _))
      _ = frobNorm ((Z - Zhat).complRangeProjector * A_k) +
            (Matrix.spectralNorm Zhat * frobNorm A_k) * Matrix.spectralNorm (Z - Zhat).pinv := by
            ring
  have hspec_ae : ∀ᵐ Z ∂μ,
      Matrix.spectralNorm (Z.complRangeProjector * A) -
          Matrix.spectralNorm (Z.complRangeProjector * A_perp) ≤
        Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
          (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
            Matrix.spectralNorm (Z - Zhat).pinv := by
    filter_upwards [hae_gap] with Z hgap
    set P := Z.complRangeProjector
    have hle_PAk : Matrix.spectralNorm (P * A) - Matrix.spectralNorm (P * A_perp) ≤
        Matrix.spectralNorm (P * A_k) := by
      have h1 : P * A = P * A_k + P * A_perp := by rw [← Matrix.mul_add, hAsum]
      have htri := (congrArg Matrix.spectralNorm h1).le.trans (Matrix.spectralNorm_add_le _ _)
      linarith
    have hdecomp : P * A_k = (Z - Zhat).complRangeProjector * A_k +
        ((Z - Zhat).rangeProjector - Z.rangeProjector) * A_k := by
      dsimp only [P]
      rw [Matrix.complRangeProjector_eq_one_sub, Matrix.complRangeProjector_eq_one_sub]
      simp only [Matrix.sub_mul, Matrix.one_mul]; abel
    have htri : Matrix.spectralNorm (P * A_k) ≤
        Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
          Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
            Matrix.spectralNorm A_k := by
      rw [hdecomp]
      exact (Matrix.spectralNorm_add_le _ _).trans
        (add_le_add le_rfl (Matrix.spectralNorm_mul_le _ _))
    calc Matrix.spectralNorm (P * A) - Matrix.spectralNorm (P * A_perp)
        ≤ Matrix.spectralNorm (P * A_k) := hle_PAk
      _ ≤ Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
            Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
              Matrix.spectralNorm A_k := htri
      _ ≤ Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
            (Matrix.spectralNorm Zhat * Matrix.spectralNorm (Z - Zhat).pinv) *
              Matrix.spectralNorm A_k :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hgap (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
            (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
              Matrix.spectralNorm (Z - Zhat).pinv := by ring
  refine ⟨?_, ?_⟩
  · have hmul : (Matrix.spectralNorm Zhat * frobNorm A_k) *
        ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ ≤ shift * frobNorm A_k := by
      have hnn : 0 ≤ Matrix.spectralNorm Zhat * frobNorm A_k :=
        mul_nonneg (Matrix.spectralNorm_nonneg _) (frobNorm_nonneg _)
      calc (Matrix.spectralNorm Zhat * frobNorm A_k) *
            ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ
          ≤ (Matrix.spectralNorm Zhat * frobNorm A_k) *
              ((Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) /
                Real.sqrt (covMinNonzeroEig CovZ hCov)) :=
              mul_le_mul_of_nonneg_left hpinv hnn
        _ = shift * frobNorm A_k := by dsimp [shift]; ring
    calc ∫ Z, (frobNorm (Z.complRangeProjector * A) -
              frobNorm (Z.complRangeProjector * A_perp)) ∂μ
        ≤ ∫ Z, (frobNorm ((Z - Zhat).complRangeProjector * A_k) +
              (Matrix.spectralNorm Zhat * frobNorm A_k) *
                Matrix.spectralNorm (Z - Zhat).pinv) ∂μ :=
            integral_mono_ae (hint_fA.sub hint_fAp) (hint_fAk.add (hint_pinv.const_mul _)) hfrob_ae
      _ = (∫ Z, frobNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ) +
            (Matrix.spectralNorm Zhat * frobNorm A_k) *
              ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ := by
            rw [integral_add hint_fAk (hint_pinv.const_mul _), integral_const_mul]
      _ ≤ shift * frobNorm A_k + ∫ Z, frobNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ := by
            linarith
  · have hmul : (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
        ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ ≤ shift * Matrix.spectralNorm A_k := by
      have hnn : 0 ≤ Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k :=
        mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
      calc (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
            ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ
          ≤ (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
              ((Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) /
                Real.sqrt (covMinNonzeroEig CovZ hCov)) :=
              mul_le_mul_of_nonneg_left hpinv hnn
        _ = shift * Matrix.spectralNorm A_k := by dsimp [shift]; ring
    calc ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
              Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ
        ≤ ∫ Z, (Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) +
              (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
                Matrix.spectralNorm (Z - Zhat).pinv) ∂μ :=
            integral_mono_ae (hint_sA.sub hint_sAp) (hint_sAk.add (hint_pinv.const_mul _)) hspec_ae
      _ = (∫ Z, Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ) +
            (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
              ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ := by
            rw [integral_add hint_sAk (hint_pinv.const_mul _), integral_const_mul]
      _ ≤ shift * Matrix.spectralNorm A_k +
            ∫ Z, Matrix.spectralNorm ((Z - Zhat).complRangeProjector * A_k) ∂μ := by
            linarith

end Proposition2

end Papers.arxiv_2206_08793
