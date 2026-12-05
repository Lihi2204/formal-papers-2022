module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.HighamGamma
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2205_13355.NystromApprox

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Frangella–Tropp–Udell Expected Gaussian Nyström Error Bounds and Heuristics

Formalization of the Frangella–Tropp–Udell expected spectral error bound for the single-pass
Nyström approximation under standard Gaussian and QR-orthonormalized Gaussian sketching, the
relative eigenvalue-ratio heuristic, and the Higham finite-precision sketch-product error scale
from Sections 2 and 4.1 of Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation in
Mixed Precision* (`arXiv:2205.13355v3`, `main_arxiv.tex`).

## Main declarations & source correspondence (`arXiv:2205.13355v3`)

- **Section 2 — Frangella–Tropp–Udell expected Gaussian error bound eq. (2.4)** (1-based
  `λ_{k - p + 1}` and `∑_{j = k - p + 1}^n λ_j` correspond to 0-based `singularValues (k - p)` and
  `∑ j ∈ Finset.Ico (k - p) n, singularValues j`): `measurable_psdNystromApprox`,
  `measurable_psdNystromError`, `measurable_l2_opNorm_psdNystromError`,
  `integrable_l2_opNorm_psdNystromError_stdGaussianMatrix`,
  `integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le`,
  `integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_inf`,
  `integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_eigenvalues₀`,
  `integral_l2_opNorm_psdNystromError_qr_eq`, `integral_l2_opNorm_psdNystromError_qr_le_inf`.
- **Section 4.1 & companion spectral heuristics**:
  `nystromHeuristicRatio` (`_nonneg`, `_le_one`, `_antitone`, `_le_relError`,
  `_eq_eigenvalues₀_div_maxEigenvalue`), `nystromFinPrecEstimate` (`_one`, `_nonneg`, `_pos`,
  `_strictMono_roundoff`, `_binary64_lt_binary32`, `_binary32_lt_binary16`),
  `l2_opNorm_sub_flMatMul_le_nystromFinPrecEstimate`,
  `exists_nystromHeuristicRatio_witness_fin_two`, `exists_ftu_expected_error_witness_fin_four`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma norm_toCLM_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ‖LinearMap.toContinuousLinearMap (toEuclideanLin M)‖ = ‖M‖ := rfl
private lemma maxEigenvalue_eq_norm {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : hM.isHermitian.isSymm.maxEigenvalue = ‖M‖ :=
  hM.maxEigenvalue_eq_l2_opNorm
private lemma posSemidef_l2_opNorm_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {B A : Matrix n n ℝ} (hB : B.PosSemidef) (hA : A.PosSemidef) (hBA : B ≤ A) : ‖B‖ ≤ ‖A‖ := by
  rw [← maxEigenvalue_eq_norm hB, ← maxEigenvalue_eq_norm hA]
  exact IsSymm.maxEigenvalue_le_of_le _ _ hBA

/-! ### 1. Frangella–Tropp–Udell Expected Gaussian Nyström Error Bound -/

section GaussianExpectedError
/-- Borel measurability of `G ↦ psdNystromApprox A G` on `Matrix (Fin n) (Fin k) ℝ`. -/
@[fun_prop] theorem measurable_psdNystromApprox {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦ psdNystromApprox A G := by
  rw [show (fun G : Matrix (Fin n) (Fin k) ℝ ↦ psdNystromApprox A G) =
      fun G ↦ (A * G) * (Gᵀ * A * G).pinv * (A * G)ᵀ from funext (psdNystromApprox_def A)]
  exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
    ((continuous_const.matrix_mul continuous_id).measurable.prodMk
      (measurable_pinv.comp (((continuous_id.matrix_transpose.matrix_mul
        continuous_const).matrix_mul continuous_id).measurable)))).prodMk
    (continuous_const.matrix_mul continuous_id).matrix_transpose.measurable)

/-- Borel measurability of `G ↦ psdNystromError A G` on `Matrix (Fin n) (Fin k) ℝ`. -/
@[fun_prop] theorem measurable_psdNystromError {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦ psdNystromError A G := by
  rw [show (fun G : Matrix (Fin n) (Fin k) ℝ ↦ psdNystromError A G) =
      fun G ↦ A - psdNystromApprox A G from funext (psdNystromError_def A)]
  exact Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.sub (Matrix.measurable_apply.comp (measurable_psdNystromApprox A))

private lemma continuous_l2_opNorm_fin (n : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖ := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  rw [show (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) = fun M ↦ ‖L M‖ from
    funext fun M ↦ (norm_toCLM_toEuclideanLin M).symm]
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

/-- Borel measurability of `G ↦ ‖psdNystromError A G‖` on `Matrix (Fin n) (Fin k) ℝ`. -/
@[fun_prop] theorem measurable_l2_opNorm_psdNystromError {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦ ‖psdNystromError A G‖ :=
  (continuous_l2_opNorm_fin n).measurable.comp (measurable_psdNystromError A)

/-- **Gaussian integrability of `‖psdNystromError A G‖`** for positive semidefinite `A`. -/
theorem integrable_l2_opNorm_psdNystromError_stdGaussianMatrix {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    Integrable (fun G : Matrix (Fin n) (Fin k) ℝ ↦ ‖psdNystromError A G‖)
      (TauCeti.Probability.stdGaussianMatrix n k) :=
  (integrable_const ‖A‖).mono' (measurable_l2_opNorm_psdNystromError A).aestronglyMeasurable
    (ae_of_all _ fun G ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact l2_opNorm_psdNystromError_le hA G)

private lemma singularValues_diagonal_antitone {n : ℕ} {w : Fin n → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_anti : Antitone w) (i : Fin n) :
    (toEuclideanLin (diagonal w)).singularValues i = w i :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (diagonal w) w hw_nn hw_anti 1 1 (by simp) i
private lemma l2_opNorm_diagonal_antitone_zero {r : ℕ} (hr : 0 < r) {w : Fin r → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_anti : Antitone w) : ‖diagonal w‖ = w ⟨0, hr⟩ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact (l2_opNorm_eq_singularValues_zero (PosSemidef.diagonal hw_nn)).trans
    (singularValues_diagonal_antitone hw_nn hw_anti ⟨0, hr⟩)
private lemma exists_ortho_diag_singularValues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      A = U * diagonal (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) * Uᵀ := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU₀_ut : U₀ᵀ * U₀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property)
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  let U : Matrix (Fin n) (Fin n) ℝ := U₀.submatrix id π
  have hUtU : Uᵀ * U = 1 := by
    rw [show Uᵀ * U = (U₀ᵀ * U₀).submatrix π π by ext i j; simp [U, Matrix.mul_apply], hU₀_ut]
    ext i j; simp [Matrix.one_apply, π.injective.eq_iff]
  have hd_eq (i : Fin n) :
      (toEuclideanLin A).singularValues i = hA.isHermitian.eigenvalues (π i) := by
    rw [singularValues_eq_eigenvalues₀ hA i (by rw [Fintype.card_fin]; exact i.isLt)]
    simp only [π, Equiv.trans_apply, IsHermitian.eigenvalues_apply_equivOfCardEq]; rfl
  have hspec : A = U₀ * diagonal hA.isHermitian.eigenvalues * U₀ᵀ := by
    simpa only [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.isHermitian.spectral_theorem
  refine ⟨U, hUtU, _root_.mul_eq_one_comm.mp hUtU, ?_⟩
  conv_lhs => rw [hspec]
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, U, transpose_apply, submatrix_apply, id_eq, hd_eq]
  exact (Equiv.sum_comp π fun j ↦ U₀ a j * hA.isHermitian.eigenvalues j * U₀ b j).symm
private lemma submatrix_mul_equiv' {α β γ δ ε ζ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix δ γ ℝ) (B : Matrix γ ε ℝ) (f : α → δ) (e : β ≃ γ) (g : ζ → ε) :
    A.submatrix f e * B.submatrix e g = (A * B).submatrix f g := by
  ext i j; simp only [Matrix.mul_apply, submatrix_apply]
  exact Equiv.sum_comp e fun k ↦ A (f i) k * B k (g j)
private lemma complRangeProjector_submatrix_equiv {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] (e : α ≃ β) (M : Matrix β γ ℝ) :
    (M.submatrix e id).complRangeProjector = M.complRangeProjector.submatrix e e := by
  have hMP : M.submatrix e id * M.pinv.submatrix id e = (M * M.pinv).submatrix e e := by
    simpa using submatrix_mul_equiv' M M.pinv e (Equiv.refl γ) e
  have hPM : M.pinv.submatrix id e * M.submatrix e id = M.pinv * M :=
    submatrix_mul_equiv' M.pinv M id e id
  have hpinv : (M.submatrix e id).pinv = M.pinv.submatrix id e := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
    · rw [hMP, submatrix_mul_equiv' (M * M.pinv) M e e id, mul_pinv_mul_self]
    · rw [hPM]
      simpa using (submatrix_mul_equiv' (M.pinv * M) M.pinv id (Equiv.refl γ) e).trans
        (congrArg (fun N ↦ N.submatrix id e) (pinv_mul_self_mul_pinv M))
    · rw [hMP]; exact (isHermitian_mul_pinv M).submatrix e
    · rw [hPM]; exact isHermitian_pinv_mul M
  rw [complRangeProjector_def, complRangeProjector_def, hpinv, hMP]
  ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

private lemma maxEigenvalue_submatrix_le {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (e : α ≃ β) {M : Matrix β β ℝ} (hM : M.PosSemidef) :
    (hM.submatrix e).isHermitian.isSymm.maxEigenvalue ≤ hM.isHermitian.isSymm.maxEigenvalue := by
  refine IsSymm.maxEigenvalue_le_of_forall_le_dotProduct _ fun c ↦ ?_
  have hc := IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul hM.isHermitian.isSymm (c ∘ e.symm)
  have hdot1 : c ⬝ᵥ (M.submatrix e e) *ᵥ c = (c ∘ e.symm) ⬝ᵥ M *ᵥ (c ∘ e.symm) := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
    refine Eq.trans ?_ (Equiv.sum_comp e fun b ↦ c (e.symm b) * ∑ j, M b j * c (e.symm j))
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.symm_apply_apply]; congr 1
    exact (Finset.sum_congr rfl fun _ _ ↦ by simp).trans
      (Equiv.sum_comp e fun j ↦ M (e a) j * c (e.symm j))
  have hdot2 : (c ∘ e.symm) ⬝ᵥ (c ∘ e.symm) = c ⬝ᵥ c :=
    (Equiv.sum_comp e fun b ↦ c (e.symm b) * c (e.symm b)).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp)
  rwa [hdot1, ← hdot2]

private lemma l2_opNorm_submatrix_equiv_posSemidef {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℝ} (hM : M.PosSemidef) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  by_cases hβ : Nonempty β
  · have : Nonempty α := ⟨e.symm (Classical.arbitrary β)⟩
    have hMe : (M.submatrix e e).PosSemidef := hM.submatrix e
    rw [← maxEigenvalue_eq_norm hMe, ← maxEigenvalue_eq_norm hM]
    refine le_antisymm (maxEigenvalue_submatrix_le e hM) ?_
    have hback : (M.submatrix e e).submatrix e.symm e.symm = M := by ext i j; simp
    have hle := maxEigenvalue_submatrix_le e.symm hMe
    rwa [show ((hMe.submatrix e.symm).isHermitian.isSymm).maxEigenvalue =
      hM.isHermitian.isSymm.maxEigenvalue by congr!] at hle
  · have : IsEmpty β := not_nonempty_iff.mp hβ
    have : IsEmpty α := e.isEmpty
    rw [← norm_toCLM_toEuclideanLin, ← norm_toCLM_toEuclideanLin (M := M),
      show LinearMap.toContinuousLinearMap (toEuclideanLin (M.submatrix e e)) = 0 by
        ext v i; exact IsEmpty.elim ‹IsEmpty α› i,
      show LinearMap.toContinuousLinearMap (toEuclideanLin M) = 0 by
        ext v i; exact IsEmpty.elim ‹IsEmpty β› i,
      norm_zero, norm_zero]

private lemma l2_opNorm_self_mul_transpose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (W : Matrix m n ℝ) : ‖W * Wᵀ‖ = ‖Wᵀ * W‖ := by
  have h1 := l2_opNorm_conjTranspose_mul_self Wᵀ
  have h2 := l2_opNorm_conjTranspose_mul_self W
  have h3 := l2_opNorm_conjTranspose W
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h1 h2 h3
  rw [h1, h2, h3]

private lemma diagonal_complRangeProjector_zero_of_tail_zero {q r p : ℕ}
    {d : Fin (q + r) → ℝ} (hd_zero : ∀ i : Fin (q + r), q ≤ (i : ℕ) → d i = 0)
    {Ω : Matrix (Fin (q + r)) (Fin (q + p)) ℝ}
    (hΩ : Function.Injective ((Ω.submatrix (Fin.castAdd r) id).vecMul)) :
    let D := diagonal (fun i : Fin (q + r) ↦ Real.sqrt (d i))
    D * (D * Ω).complRangeProjector * D = 0 := by
  intro D
  let e : Fin q ⊕ Fin r ≃ Fin (q + r) := finSumFinEquiv
  let D₁ : Matrix (Fin q) (Fin q) ℝ := diagonal (fun i : Fin q ↦ Real.sqrt (d (Fin.castAdd r i)))
  let Ω₁ : Matrix (Fin q) (Fin (q + p)) ℝ := Ω.submatrix (Fin.castAdd r) id
  have hD_blk : D.submatrix e e = fromBlocks D₁ 0 0 0 := by
    ext x y; rcases x with i | j <;> rcases y with i' | j'
    · simp [D, D₁, e, diagonal_apply, Fin.ext_iff]
    · have hne : Fin.castAdd r i ≠ Fin.natAdd q j' := by simp [Fin.ext_iff]; omega
      simp [D, e, diagonal_apply_ne _ hne]
    · have hne : Fin.natAdd q j ≠ Fin.castAdd r i' := by simp [Fin.ext_iff]; omega
      simp [D, e, diagonal_apply_ne _ hne]
    · by_cases h : j = j'
      · subst h; simp [D, e, hd_zero (Fin.natAdd q j) (by simp)]
      · have hne : Fin.natAdd q j ≠ Fin.natAdd q j' := by simp only [ne_eq, Fin.natAdd_inj]; exact h
        simp [D, e, diagonal_apply_ne _ hne]
  let Z : Matrix (Fin q ⊕ Fin r) (Fin q) ℝ := fromRows D₁ 0
  have hDO_eq : (D * Ω).submatrix e id = Z * Ω₁ := by
    rw [show Z * Ω₁ = fromRows (D₁ * Ω₁) 0 by dsimp only [Z]; rw [fromRows_mul, Matrix.zero_mul]]
    ext x j; rcases x with i | i'
    · simp [D, D₁, Ω₁, e, diagonal_mul]
    · simp [D, e, diagonal_mul, hd_zero (Fin.natAdd q i') (by simp)]
  have hblk_zero :
      (D.submatrix e e) * ((D * Ω).submatrix e id).complRangeProjector * (D.submatrix e e) = 0 := by
    rw [hDO_eq, complRangeProjector_eq_one_sub, rangeProjector_mul_eq_of_vecMul_injective Z hΩ,
      ← complRangeProjector_eq_one_sub, hD_blk, Matrix.mul_assoc,
      show fromBlocks D₁ 0 0 (0 : Matrix (Fin r) (Fin r) ℝ) =
        Z * fromCols (1 : Matrix (Fin q) (Fin q) ℝ) 0 by
        dsimp only [Z]; rw [fromRows_mul_fromCols]; simp,
      ← Matrix.mul_assoc Z.complRangeProjector, complRangeProjector_mul_eq_zero,
      Matrix.zero_mul, Matrix.mul_zero]
  have hsub : (D * (D * Ω).complRangeProjector * D).submatrix e e = 0 := by
    rw [← submatrix_mul_equiv' (D * (D * Ω).complRangeProjector) D e e e,
      ← submatrix_mul_equiv' D (D * Ω).complRangeProjector e e e,
      ← complRangeProjector_submatrix_equiv e (D * Ω), hblk_zero]
  ext i j; simpa using congrFun (congrFun hsub (e.symm i)) (e.symm j)

private lemma pointwise_block_nystrom_error_le {q r p : ℕ} {d : Fin (q + r) → ℝ}
    (hd_pos : ∀ i : Fin q, 0 < d (Fin.castAdd r i))
    {Ω : Matrix (Fin (q + r)) (Fin (q + p)) ℝ}
    (hΩ₁ : (Ω.submatrix (Fin.castAdd r) id * (Ω.submatrix (Fin.castAdd r) id)ᵀ).PosDef) :
    let D := diagonal (fun i : Fin (q + r) ↦ Real.sqrt (d i))
    let D₂ := diagonal (fun j : Fin r ↦ Real.sqrt (d (Fin.natAdd q j)))
    ‖D * (D * Ω).complRangeProjector * D‖ ≤ ‖D₂‖ ^ 2 +
      ‖D₂ * Ω.submatrix (Fin.natAdd q) id * (Ω.submatrix (Fin.castAdd r) id).pinv‖ ^ 2 := by
  intro D D₂
  let e : Fin q ⊕ Fin r ≃ Fin (q + r) := finSumFinEquiv
  let D₁ : Matrix (Fin q) (Fin q) ℝ := diagonal (fun i : Fin q ↦ Real.sqrt (d (Fin.castAdd r i)))
  let D₁_inv : Matrix (Fin q) (Fin q) ℝ :=
    diagonal (fun i : Fin q ↦ (Real.sqrt (d (Fin.castAdd r i)))⁻¹)
  have hD₁_mul : D₁ * D₁_inv = 1 := by
    dsimp only [D₁, D₁_inv]; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hD₁_inv_mul : D₁_inv * D₁ = 1 := _root_.mul_eq_one_comm.mp hD₁_mul
  let Ω₁ : Matrix (Fin q) (Fin (q + p)) ℝ := Ω.submatrix (Fin.castAdd r) id
  let Ω₂ : Matrix (Fin r) (Fin (q + p)) ℝ := Ω.submatrix (Fin.natAdd q) id
  have hΩ₁_right : Ω₁ * Ω₁.pinv = 1 :=
    (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  have hD_blk : D.submatrix e e = fromBlocks D₁ 0 0 D₂ := by
    ext x y; rcases x with i | j <;> rcases y with i' | j'
    · simp [D, D₁, e, diagonal_apply, Fin.ext_iff]
    · have hne : Fin.castAdd r i ≠ Fin.natAdd q j' := by simp [Fin.ext_iff]; omega
      simp [D, e, diagonal_apply_ne _ hne]
    · have hne : Fin.natAdd q j ≠ Fin.castAdd r i' := by simp [Fin.ext_iff]; omega
      simp [D, e, diagonal_apply_ne _ hne]
    · simp [D, D₂, e, diagonal_apply, Fin.ext_iff]
  let Y₀ : Matrix (Fin q ⊕ Fin r) (Fin (q + p)) ℝ := fromRows (D₁ * Ω₁) (D₂ * Ω₂)
  have hY₀_eq : (D * Ω).submatrix e id = Y₀ := by
    ext x j; rcases x with i | i' <;> simp [Y₀, D, D₁, D₂, Ω₁, Ω₂, e, diagonal_mul]
  let H : Matrix (Fin r) (Fin q) ℝ := D₂ * Ω₂ * Ω₁.pinv
  let F : Matrix (Fin r) (Fin q) ℝ := H * D₁_inv
  have hY₀_mul : Y₀ * (Ω₁.pinv * D₁_inv) = fromRows (1 : Matrix (Fin q) (Fin q) ℝ) F := by
    dsimp only [Y₀, F, H]; rw [fromRows_mul,
      show (D₁ * Ω₁) * (Ω₁.pinv * D₁_inv) = D₁ * (Ω₁ * Ω₁.pinv) * D₁_inv by
        simp only [Matrix.mul_assoc], hΩ₁_right, Matrix.mul_one, hD₁_mul]
    simp only [Matrix.mul_assoc]
  have hloew : Y₀.complRangeProjector ≤ fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 :=
    (complRangeProjector_le_complRangeProjector_mul Y₀ (Ω₁.pinv * D₁_inv)).trans
      (hY₀_mul ▸ complRangeProjector_fromRows_one_le F)
  have hD₁_tr : D₁ᵀ = D₁ := diagonal_transpose _
  have hD₂_tr : D₂ᵀ = D₂ := diagonal_transpose _
  let D_blk : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ := fromBlocks D₁ 0 0 D₂
  have hD_blk_symm : D_blkᴴ = D_blk := by
    rw [conjTranspose_eq_transpose_of_trivial]; dsimp only [D_blk]
    rw [fromBlocks_transpose, hD₁_tr, hD₂_tr, transpose_zero, transpose_zero]
  let W₀ : Matrix (Fin q ⊕ Fin r) (Fin r) ℝ := fromRows Hᵀ (-D₂)
  have hFD₁ : F * D₁ = H := by dsimp only [F]; rw [Matrix.mul_assoc, hD₁_inv_mul, Matrix.mul_one]
  have hD₁Ft : D₁ * Fᵀ = Hᵀ := by simpa only [transpose_mul, hD₁_tr] using congrArg transpose hFD₁
  have hWW : W₀ * W₀ᵀ = D_blk * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * D_blk := by
    dsimp only [W₀, D_blk]
    rw [transpose_fromRows, transpose_transpose, transpose_neg, hD₂_tr,
      fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, neg_mul_neg]
    congr 1
    · rw [← hD₁Ft, ← hFD₁]; simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_neg, Matrix.mul_neg, hD₁Ft, Matrix.neg_mul]
    · rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hFD₁]
  have hconj_le : D_blk * Y₀.complRangeProjector * D_blk ≤ W₀ * W₀ᵀ := by
    rw [hWW, Matrix.le_iff, show D_blk * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * D_blk -
        D_blk * Y₀.complRangeProjector * D_blk =
        D_blk * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 - Y₀.complRangeProjector) * D_blkᴴ by
      rw [hD_blk_symm, Matrix.mul_sub, Matrix.sub_mul]]
    exact (Matrix.le_iff.mp hloew).mul_mul_conjTranspose_same D_blk
  have hD_symm : Dᴴ = D := by rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hpsd_orig : (D * (D * Ω).complRangeProjector * D).PosSemidef := by
    nth_rw 3 [← hD_symm]
    exact (posSemidef_complRangeProjector (D * Ω)).mul_mul_conjTranspose_same D
  have hpsd_lhs : (D_blk * Y₀.complRangeProjector * D_blk).PosSemidef := by
    nth_rw 2 [← hD_blk_symm]; exact (posSemidef_complRangeProjector Y₀).mul_mul_conjTranspose_same _
  have hpsd_rhs : (W₀ * W₀ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose W₀
  have hsub_eq : (D * (D * Ω).complRangeProjector * D).submatrix e e =
      D_blk * Y₀.complRangeProjector * D_blk := by
    rw [← submatrix_mul_equiv' (D * (D * Ω).complRangeProjector) D e e e,
      ← submatrix_mul_equiv' D (D * Ω).complRangeProjector e e e, hD_blk,
      ← complRangeProjector_submatrix_equiv e (D * Ω), hY₀_eq]
  have hWtW : W₀ᵀ * W₀ = H * Hᵀ + D₂ * D₂ := by
    dsimp only [W₀]
    rw [transpose_fromRows, transpose_transpose, transpose_neg, hD₂_tr,
      fromCols_mul_fromRows, neg_mul_neg]
  have hHH : ‖H * Hᵀ‖ = ‖H‖ ^ 2 := by
    rw [sq, l2_opNorm_self_mul_transpose_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose_mul_self H
  have hDD₂ : ‖D₂ * D₂‖ = ‖D₂‖ ^ 2 := by
    simpa only [sq, conjTranspose_eq_transpose_of_trivial, hD₂_tr] using
      l2_opNorm_conjTranspose_mul_self D₂
  calc ‖D * (D * Ω).complRangeProjector * D‖
      = ‖D_blk * Y₀.complRangeProjector * D_blk‖ := by
        rw [← l2_opNorm_submatrix_equiv_posSemidef e hpsd_orig, hsub_eq]
    _ ≤ ‖W₀ * W₀ᵀ‖ := posSemidef_l2_opNorm_le_of_le hpsd_lhs hpsd_rhs hconj_le
    _ ≤ ‖H * Hᵀ‖ + ‖D₂ * D₂‖ := by
        rw [l2_opNorm_self_mul_transpose_eq W₀, hWtW]; exact norm_add_le _ _
    _ = ‖D₂‖ ^ 2 + ‖H‖ ^ 2 := by rw [hHH, hDD₂, add_comm]

private lemma ftuBound_nonneg {n k p : ℕ} (hp : 2 ≤ p) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues (k - p) +
      (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
        ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp2 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j :=
    Finset.sum_nonneg fun j _ ↦ (toEuclideanLin A).singularValues_nonneg j
  have hσ := (toEuclideanLin A).singularValues_nonneg (k - p)
  positivity

private lemma integral_diag_complProj_pos_le {q r p : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {A : Matrix (Fin (q + r)) (Fin (q + r)) ℝ}
    (hd_pos : ∀ i : Fin q, 0 < (toEuclideanLin A).singularValues (Fin.castAdd r i))
    (hint_φ : Integrable
      (fun Ω : Matrix (Fin (q + r)) (Fin (q + p)) ℝ ↦
        let D := diagonal (fun i : Fin (q + r) ↦ Real.sqrt ((toEuclideanLin A).singularValues i))
        ‖D * (D * Ω).complRangeProjector * D‖)
      (TauCeti.Probability.stdGaussianMatrix (q + r) (q + p))) :
    let D := diagonal (fun i : Fin (q + r) ↦ Real.sqrt ((toEuclideanLin A).singularValues i))
    ∫ Ω : Matrix (Fin (q + r)) (Fin (q + p)) ℝ, ‖D * (D * Ω).complRangeProjector * D‖
        ∂(TauCeti.Probability.stdGaussianMatrix (q + r) (q + p)) ≤
      (1 + 2 * (q : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues q +
        (2 * Real.exp 1 ^ 2 * ((q + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico q (q + r), (toEuclideanLin A).singularValues j := by
  intro D
  let μ := TauCeti.Probability.stdGaussianMatrix (q + r) (q + p)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let d : Fin (q + r) → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let D₂ : Matrix (Fin r) (Fin r) ℝ := diagonal (fun j : Fin r ↦ Real.sqrt (d (Fin.natAdd q j)))
  have hmp_Ω₁ := (MeasureTheory.measurePreserving_fst
    (μ := TauCeti.Probability.stdGaussianMatrix q (q + p))
    (ν := TauCeti.Probability.stdGaussianMatrix r (q + p))).comp
    (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix q r (q + p))
  have hae_pd :
      ∀ᵐ Ω ∂μ, (Ω.submatrix (Fin.castAdd r) id * (Ω.submatrix (Fin.castAdd r) id)ᵀ).PosDef :=
    hmp_Ω₁.quasiMeasurePreserving.tendsto_ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right q p))
  have hint_H := TauCeti.Probability.integrable_opNorm_mul_mul_pinv_sq_splitRows (k := q) hp D₂
  have hae_bound : ∀ᵐ Ω ∂μ, ‖D * (D * Ω).complRangeProjector * D‖ ≤ ‖D₂‖ ^ 2 +
      ‖(D₂ * Ω.submatrix (Fin.natAdd q) id *
        (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    filter_upwards [hae_pd] with Ω hΩ₁; exact pointwise_block_nystrom_error_le hd_pos hΩ₁
  have hint_le : ∫ Ω, ‖D * (D * Ω).complRangeProjector * D‖ ∂μ ≤ ‖D₂‖ ^ 2 +
      ∫ Ω, ‖(D₂ * Ω.submatrix (Fin.natAdd q) id *
        (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ := by
    calc ∫ Ω, ‖D * (D * Ω).complRangeProjector * D‖ ∂μ
        ≤ ∫ Ω, (‖D₂‖ ^ 2 + ‖(D₂ * Ω.submatrix (Fin.natAdd q) id *
            (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2) ∂μ :=
          integral_mono_ae hint_φ ((integrable_const _).add hint_H) hae_bound
      _ = _ := by
          rw [integral_add (integrable_const _) hint_H, integral_const, probReal_univ, one_smul]
  have hhmt := TauCeti.Probability.integral_opNorm_mul_mul_pinv_sq_splitRows_le (k := q) hp D₂
  have hD₂_sq_mat : D₂ᵀ * D₂ = diagonal (fun j : Fin r ↦ d (Fin.natAdd q j)) := by
    dsimp only [D₂]; rw [diagonal_transpose, diagonal_mul_diagonal]; congr 1; funext j
    exact Real.mul_self_sqrt ((toEuclideanLin A).singularValues_nonneg _)
  have hD₂_norm_sq : ‖D₂‖ ^ 2 = (toEuclideanLin A).singularValues q := by
    have h1 : ‖D₂‖ ^ 2 = ‖D₂ᵀ * D₂‖ := by
      simpa only [sq, conjTranspose_eq_transpose_of_trivial] using
        (l2_opNorm_conjTranspose_mul_self D₂).symm
    rw [h1, hD₂_sq_mat, l2_opNorm_diagonal_antitone_zero hr
      (fun j ↦ (toEuclideanLin A).singularValues_nonneg _)
      (fun i j hij ↦ (toEuclideanLin A).singularValues_antitone (by simp [hij]))]; simp
  have hD₂_trace :
      (D₂ᵀ * D₂).trace = ∑ j ∈ Finset.Ico q (q + r), (toEuclideanLin A).singularValues j := by
    rw [hD₂_sq_mat, trace_diagonal, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ (toEuclideanLin A).singularValues (q + j)) r]; rfl
  have htr_nn : 0 ≤ (D₂ᵀ * D₂).trace :=
    hD₂_trace ▸ Finset.sum_nonneg fun j _ ↦ (toEuclideanLin A).singularValues_nonneg j
  set A_op : ℝ := Real.sqrt ((q : ℝ) / ((p : ℝ) - 1)) * ‖D₂.toEuclideanLin.toContinuousLinearMap‖
  set B_fr : ℝ := (Real.exp 1 * Real.sqrt ((q : ℝ) + p) / (p : ℝ)) * Real.sqrt (D₂ᵀ * D₂).trace
  have h2ab : (A_op + B_fr) ^ 2 ≤ 2 * A_op ^ 2 + 2 * B_fr ^ 2 := by
    nlinarith [sq_nonneg (A_op - B_fr)]
  have hA_op_sq : ‖D₂‖ ^ 2 + 2 * A_op ^ 2 =
      (1 + 2 * (q : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues q := by
    have hdiv_nn : 0 ≤ (q : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg q) (by linarith)
    simp only [A_op, norm_toCLM_toEuclideanLin D₂, mul_pow, Real.sq_sqrt hdiv_nn, hD₂_norm_sq]; ring
  have hB_fr_sq : 2 * B_fr ^ 2 ≤
      (2 * Real.exp 1 ^ 2 * ((q + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) *
        ∑ j ∈ Finset.Ico q (q + r), (toEuclideanLin A).singularValues j := by
    have hkp_nn : 0 ≤ (q : ℝ) + p := by positivity
    have hcast : ((q + p : ℕ) : ℝ) = (q : ℝ) + p := by push_cast; ring
    rw [show 2 * B_fr ^ 2 = (2 * Real.exp 1 ^ 2 * ((q + p : ℕ) : ℝ) / (p : ℝ) ^ 2) *
        ∑ j ∈ Finset.Ico q (q + r), (toEuclideanLin A).singularValues j by
      dsimp only [B_fr]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hkp_nn, Real.sq_sqrt htr_nn, hD₂_trace, hcast]
      ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by linarith)) (hD₂_trace ▸ htr_nn)
  linarith

private lemma integral_psdNystromError_split_le {q r p : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {A : Matrix (Fin (q + r)) (Fin (q + r)) ℝ} (hA : A.PosSemidef) :
    ∫ G : Matrix (Fin (q + r)) (Fin (q + p)) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix (q + r) (q + p)) ≤
      (1 + 2 * (q : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues q +
        (2 * Real.exp 1 ^ 2 * ((q + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico q (q + r), (toEuclideanLin A).singularValues j := by
  let μ := TauCeti.Probability.stdGaussianMatrix (q + r) (q + p)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨U, hUtU, hUUt, hA_eq⟩ := exists_ortho_diag_singularValues hA
  let d : Fin (q + r) → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let D : Matrix (Fin (q + r)) (Fin (q + r)) ℝ := diagonal (fun i ↦ Real.sqrt (d i))
  have hd_psd : (diagonal d).PosSemidef :=
    PosSemidef.diagonal fun i ↦ (toEuclideanLin A).singularValues_nonneg i
  have hD_sqrt : CFC.sqrt (diagonal d) = D := by
    rw [CFC.sqrt_eq_iff (diagonal d) D hd_psd.nonneg
      (PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)).nonneg]
    dsimp only [D]; rw [diagonal_mul_diagonal]; congr 1; funext i
    exact Real.mul_self_sqrt ((toEuclideanLin A).singularValues_nonneg i)
  have hU_unit : U ∈ unitaryGroup (Fin (q + r)) ℝ := mem_unitaryGroup_iff'.mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUtU)
  have hUt_unit : Uᵀ ∈ unitaryGroup (Fin (q + r)) ℝ := mem_unitaryGroup_iff'.mpr (by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      using hUUt)
  let φ : Matrix (Fin (q + r)) (Fin (q + p)) ℝ → ℝ :=
    fun Ω ↦ ‖D * (D * Ω).complRangeProjector * D‖
  have hφ_eq (Ω : Matrix (Fin (q + r)) (Fin (q + p)) ℝ) :
      ‖psdNystromError (diagonal d) Ω‖ = φ Ω := by
    rw [psdNystromError_eq_sqrt_mul_complRangeProjector hd_psd Ω, hD_sqrt]
  have hφ_meas : Measurable φ := by
    rw [← funext hφ_eq]; exact measurable_l2_opNorm_psdNystromError (diagonal d)
  have herr_eq (G : Matrix (Fin (q + r)) (Fin (q + p)) ℝ) :
      ‖psdNystromError A G‖ = φ (Uᵀ * G) := by
    have hmat : psdNystromError A G = U * psdNystromError (diagonal d) (Uᵀ * G) * Uᵀ := by
      conv_lhs => rw [hA_eq]; exact psdNystromError_conj_transpose U (diagonal d) G
    have hunit : U * psdNystromError (diagonal d) (Uᵀ * G) * Uᵀ =
        (⟨U, hU_unit⟩ : unitaryGroup (Fin (q + r)) ℝ) * psdNystromError (diagonal d) (Uᵀ * G) *
          (⟨Uᵀ, hUt_unit⟩ : unitaryGroup (Fin (q + r)) ℝ) := rfl
    rw [hmat, hunit, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, hφ_eq]
  have hmp_U :=
    TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := q + p) hUtU
  have hint_rot : (∫ G, ‖psdNystromError A G‖ ∂μ) = ∫ Ω, φ Ω ∂μ := by
    simp_rw [herr_eq]
    have hmap := integral_map (μ := μ) hmp_U.measurable.aemeasurable hφ_meas.aestronglyMeasurable
    rw [hmp_U.map_eq] at hmap; exact hmap.symm
  have hint_φ : Integrable φ μ := by
    rw [← funext hφ_eq]; exact integrable_l2_opNorm_psdNystromError_stdGaussianMatrix hd_psd
  rw [hint_rot]
  by_cases hq0 : q = 0
  · subst hq0
    have hle_const (Ω : Matrix (Fin (0 + r)) (Fin (0 + p)) ℝ) :
        φ Ω ≤ (toEuclideanLin A).singularValues 0 := by
      rw [← hφ_eq]
      exact (l2_opNorm_psdNystromError_le hd_psd Ω).trans_eq
        (l2_opNorm_diagonal_antitone_zero (by omega)
          (fun i ↦ (toEuclideanLin A).singularValues_nonneg i)
          (fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij))
    have htail_nn : 0 ≤ (2 * Real.exp 1 ^ 2 * ((0 + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) *
        ∑ j ∈ Finset.Ico 0 (0 + r), (toEuclideanLin A).singularValues j := by
      have hp2 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico 0 (0 + r)) ↦
        (toEuclideanLin A).singularValues_nonneg j
      positivity
    calc ∫ Ω, φ Ω ∂μ ≤ ∫ _Ω, (toEuclideanLin A).singularValues 0 ∂μ :=
          integral_mono hint_φ (integrable_const _) hle_const
      _ = (toEuclideanLin A).singularValues 0 := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := by simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, one_mul]; linarith
  · have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
    by_cases hσ_zero : (toEuclideanLin A).singularValues (q - 1) = 0
    · have hd_zero (i : Fin (q + r)) (hi : q ≤ (i : ℕ)) : d i = 0 :=
        le_antisymm (((toEuclideanLin A).singularValues_antitone (by omega)).trans_eq hσ_zero)
          ((toEuclideanLin A).singularValues_nonneg i)
      have hmp_Ω₁ := (MeasureTheory.measurePreserving_fst
        (μ := TauCeti.Probability.stdGaussianMatrix q (q + p))
        (ν := TauCeti.Probability.stdGaussianMatrix r (q + p))).comp
        (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix q r (q + p))
      have hae_inj : ∀ᵐ Ω ∂μ, Function.Injective ((Ω.submatrix (Fin.castAdd r) id).vecMul) :=
        hmp_Ω₁.quasiMeasurePreserving.tendsto_ae
          (TauCeti.Probability.ae_vecMul_injective_stdGaussianMatrix (Nat.le_add_right q p))
      have hae_zero : φ =ᵐ[μ] 0 := by
        filter_upwards [hae_inj] with Ω hΩ; simp only [φ, Pi.zero_apply]
        rw [diagonal_complRangeProjector_zero_of_tail_zero hd_zero hΩ, norm_zero]
      rw [integral_congr_ae hae_zero, Pi.zero_def, integral_zero]
      simpa only [Nat.add_sub_cancel] using ftuBound_nonneg (k := q + p) hp A
    · have hσ_pos : 0 < (toEuclideanLin A).singularValues (q - 1) :=
        lt_of_le_of_ne ((toEuclideanLin A).singularValues_nonneg (q - 1)) (Ne.symm hσ_zero)
      exact integral_diag_complProj_pos_le hp hr
        (fun i ↦ hσ_pos.trans_le ((toEuclideanLin A).singularValues_antitone (by simp; omega)))
        hint_φ

/-- **Frangella–Tropp–Udell expected Gaussian Nyström error bound (per-oversampling form)**:
for `2 ≤ p ≤ k` and positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`, the expected spectral
Nyström error under `stdGaussianMatrix n k` is bounded by
`(1 + 2(k - p)/(p - 1)) σ_{k - p}(A) + (2 e² k / (p² - 1)) ∑_{j = k - p}^{n - 1} σ_j(A)`. -/
theorem integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le
    {n k p : ℕ} (hp : 2 ≤ p) (hpk : p ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues (k - p) +
        (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j := by
  by_cases hqn : k - p < n
  · obtain ⟨q, rfl⟩ : ∃ q, q + p = k := ⟨k - p, by omega⟩
    rw [Nat.add_sub_cancel] at hqn ⊢
    obtain ⟨r, rfl⟩ : ∃ r, q + r = n := ⟨n - q, by omega⟩
    exact integral_psdNystromError_split_le hp (by omega) hA
  · have hae : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k), ‖psdNystromError A G‖ = 0 := by
      filter_upwards [TauCeti.Probability.ae_vecMul_injective_stdGaussianMatrix
        (show n ≤ k by omega)] with G hG
      rw [psdNystromError_eq_zero_of_vecMul_injective hA hG, norm_zero]
    rw [integral_congr_ae hae, integral_zero]; exact ftuBound_nonneg hp A

/-- **Frangella–Tropp–Udell expected Gaussian Nyström error bound (sharp `min_{2 ≤ p ≤ k - 2}`
form)** for `4 ≤ k` and positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`. -/
theorem integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_inf
    {n k : ℕ} (hk : 4 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (Finset.Icc 2 (k - 2)).inf' (Finset.nonempty_Icc.mpr (by omega)) fun p ↦
        (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues (k - p) +
          (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
            ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j := by
  refine Finset.le_inf' _ _ fun p hp_mem ↦ ?_
  rw [Finset.mem_Icc] at hp_mem
  exact integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le hp_mem.1 (by omega) hA

/-- Sorted-eigenvalue (`eigenvalues₀`) formulation of the Frangella–Tropp–Udell expected Gaussian
Nyström error bound when `k - p < Fintype.card (Fin n)`. -/
theorem integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_eigenvalues₀
    {n k p : ℕ} (hp : 2 ≤ p) (hpk : p ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hqp : k - p < Fintype.card (Fin n)) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * hA.isHermitian.eigenvalues₀ ⟨k - p, hqp⟩ +
        (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k - p ≤ (i : ℕ)),
            hA.isHermitian.eigenvalues₀ i := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have htail : ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k - p ≤ (i : ℕ)),
        hA.isHermitian.eigenvalues₀ i := by
    symm; refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨hi, by have := i.isLt; omega⟩
    · intro _ _ _ _ hval; exact Fin.ext hval
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
    · intro i _; exact (singularValues_eq_eigenvalues₀ hA i.1 i.2).symm
  rw [← singularValues_eq_eigenvalues₀ hA (k - p) hqp, ← htail]
  exact integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le hp hpk hA

/-- **QR sketch invariance in Gaussian expectation**: for `k ≤ n`, positive semidefinite `A`, and
almost-everywhere factorization `∀ᵐ G ∂stdGaussianMatrix n k, ∃ R, G = Q G * R`,
`𝔼[‖psdNystromError A (Q G)‖] = 𝔼[‖psdNystromError A G‖]`. -/
theorem integral_l2_opNorm_psdNystromError_qr_eq {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {Q : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hQ_fac : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      ∃ R : Matrix (Fin k) (Fin k) ℝ, G = Q G * R) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A (Q G)‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) =
      ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) := by
  have hmp_tr : MeasurePreserving
      (Matrix.transpose : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin n) ℝ)
      (TauCeti.Probability.stdGaussianMatrix n k) (TauCeti.Probability.stdGaussianMatrix k n) :=
    ⟨continuous_id.matrix_transpose.measurable,
      TauCeti.Probability.map_transpose_stdGaussianMatrix n k⟩
  have hae_gtg : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k), (Gᵀ * G).PosDef := by
    filter_upwards [hmp_tr.quasiMeasurePreserving.tendsto_ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hkn)] with G hG
    have hG' : (Gᵀ * (Gᵀ)ᵀ).PosDef := hG
    simpa only [transpose_transpose] using hG'
  refine integral_congr_ae ?_
  filter_upwards [hae_gtg, hQ_fac] with G hG_pd ⟨R, hGR⟩
  have hdet_eq : (Gᵀ * G).det = R.det * ((Q G)ᵀ * Q G).det * R.det := by
    rw [show Gᵀ * G = Rᵀ * ((Q G)ᵀ * Q G) * R by
      (conv_lhs => rw [hGR, transpose_mul]); simp only [Matrix.mul_assoc],
      det_mul, det_mul, det_transpose]
  have hR_ne : R.det ≠ 0 := fun h0 ↦
    hG_pd.det_pos.ne' (by rw [h0, zero_mul, zero_mul] at hdet_eq; exact hdet_eq)
  conv_rhs => rw [hGR]
  rw [psdNystromError_mul_of_isUnit hA (Q G)
    ((isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR_ne))]

/-- **Frangella–Tropp–Udell expected error bound for QR-orthonormalized Gaussian sketches**:
for `4 ≤ k`, PSD `A`, and measurable `Q` with `∀ᵐ G ∂stdGaussianMatrix n k, ∃ R, G = Q G * R`,
`𝔼[‖psdNystromError A (Q G)‖]` satisfies the exact FTU `min_{2 ≤ p ≤ k - 2}` bound. -/
theorem integral_l2_opNorm_psdNystromError_qr_le_inf {n k : ℕ} (hk : 4 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {Q : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ} (hQ_meas : Measurable Q)
    (hQ_fac : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      ∃ R : Matrix (Fin k) (Fin k) ℝ, G = Q G * R) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A (Q G)‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (Finset.Icc 2 (k - 2)).inf' (Finset.nonempty_Icc.mpr (by omega)) fun p ↦
        (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues (k - p) +
          (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
            ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j := by
  have hle_ae : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      ‖psdNystromError A (Q G)‖ ≤ ‖psdNystromError A G‖ := by
    filter_upwards [hQ_fac] with G ⟨R, hGR⟩
    refine posSemidef_l2_opNorm_le_of_le (posSemidef_psdNystromError hA (Q G))
      (posSemidef_psdNystromError hA G) ?_
    rw [psdNystromError_def, psdNystromError_def]; conv_rhs => rw [hGR]
    exact sub_le_sub_left (psdNystromApprox_mul_le hA (Q G) R) A
  have hint_Q : Integrable (fun G : Matrix (Fin n) (Fin k) ℝ ↦ ‖psdNystromError A (Q G)‖)
      (TauCeti.Probability.stdGaussianMatrix n k) :=
    (integrable_const ‖A‖).mono'
      ((measurable_l2_opNorm_psdNystromError A).comp hQ_meas).aestronglyMeasurable
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact l2_opNorm_psdNystromError_le hA (Q G))
  exact (integral_mono_ae hint_Q (integrable_l2_opNorm_psdNystromError_stdGaussianMatrix hA)
    hle_ae).trans (integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_inf hk hA)

end GaussianExpectedError

/-! ### 2. Relative Spectral-Decay Heuristic and Finite-Precision Error Scale -/

section HeuristicRatio
variable {n k : Type*} [Fintype n] [DecidableEq n]
/-- The **relative spectral-decay heuristic ratio** `(toEuclideanLin A).singularValues j / ‖A‖`
(evaluating to `0` when `A = 0`). -/
noncomputable def nystromHeuristicRatio (A : Matrix n n ℝ) (j : ℕ) : ℝ :=
  (toEuclideanLin A).singularValues j / ‖A‖
/-- Definitional expansion of `nystromHeuristicRatio`. -/
theorem nystromHeuristicRatio_def (A : Matrix n n ℝ) (j : ℕ) :
    nystromHeuristicRatio A j = (toEuclideanLin A).singularValues j / ‖A‖ := by rfl
@[simp, grind =] theorem nystromHeuristicRatio_zero (j : ℕ) :
    nystromHeuristicRatio (0 : Matrix n n ℝ) j = 0 := by simp [nystromHeuristicRatio_def]
/-- For nonzero `A`, the index-`0` ratio equals `1`. -/
theorem nystromHeuristicRatio_zero_index {A : Matrix n n ℝ} (hA : A ≠ 0) :
    nystromHeuristicRatio A 0 = 1 := by
  have hσ0 : (toEuclideanLin A).singularValues 0 = ‖A‖ := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, norm_toCLM_toEuclideanLin]
  rw [nystromHeuristicRatio_def, hσ0, div_self (norm_pos_iff.mpr hA).ne']
/-- For `Fintype.card n ≤ j`, `nystromHeuristicRatio A j = 0`. -/
theorem nystromHeuristicRatio_of_card_le (A : Matrix n n ℝ) {j : ℕ} (hj : Fintype.card n ≤ j) :
    nystromHeuristicRatio A j = 0 := by
  rw [nystromHeuristicRatio_def,
    (toEuclideanLin A).singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]), zero_div]
/-- Nonnegativity `0 ≤ nystromHeuristicRatio A j`. -/
theorem nystromHeuristicRatio_nonneg (A : Matrix n n ℝ) (j : ℕ) : 0 ≤ nystromHeuristicRatio A j :=
  div_nonneg ((toEuclideanLin A).singularValues_nonneg j) (norm_nonneg A)
/-- Upper bound `nystromHeuristicRatio A j ≤ 1`. -/
theorem nystromHeuristicRatio_le_one (A : Matrix n n ℝ) (j : ℕ) :
    nystromHeuristicRatio A j ≤ 1 := by
  have hσ0 : (toEuclideanLin A).singularValues 0 = ‖A‖ := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, norm_toCLM_toEuclideanLin]
  exact div_le_one_of_le₀
    (((toEuclideanLin A).singularValues_antitone (Nat.zero_le j)).trans_eq hσ0) (norm_nonneg A)
/-- `nystromHeuristicRatio A` is antitone in the rank index `j`. -/
theorem nystromHeuristicRatio_antitone (A : Matrix n n ℝ) : Antitone (nystromHeuristicRatio A) :=
  fun _ _ hij ↦ div_le_div_of_nonneg_right ((toEuclideanLin A).singularValues_antitone hij)
    (norm_nonneg A)
/-- Lower bound `nystromHeuristicRatio A (Fintype.card k) ≤ ‖psdNystromError A X‖ / ‖A‖`. -/
theorem nystromHeuristicRatio_le_relError [Fintype k] (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    nystromHeuristicRatio A (Fintype.card k) ≤ ‖psdNystromError A X‖ / ‖A‖ :=
  div_le_div_of_nonneg_right (singularValues_le_l2_opNorm_psdNystromError A X) (norm_nonneg A)
/-- Eigenvalue-ratio identity for positive semidefinite `A` at index `j < Fintype.card n`. -/
theorem nystromHeuristicRatio_eq_eigenvalues₀_div_maxEigenvalue {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (j : ℕ) (hj : j < Fintype.card n) : nystromHeuristicRatio A j =
      hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ / hA.isHermitian.isSymm.maxEigenvalue := by
  rw [nystromHeuristicRatio_def, singularValues_eq_eigenvalues₀ hA j hj, maxEigenvalue_eq_norm hA]
end HeuristicRatio

section FinPrecEstimate
variable {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
/-- The **finite-precision Nyström error scale**
`√n * FloatingPoint.highamTildeGamma c n u_p * ‖A‖`. -/
noncomputable def nystromFinPrecEstimate (c : ℝ) (n : ℕ) (u_p : ℝ) (A : Matrix m l ℝ) : ℝ :=
  Real.sqrt n * FloatingPoint.highamTildeGamma c n u_p * ‖A‖
/-- Definitional expansion of `nystromFinPrecEstimate`. -/
theorem nystromFinPrecEstimate_def (c : ℝ) (n : ℕ) (u_p : ℝ) (A : Matrix m l ℝ) :
    nystromFinPrecEstimate c n u_p A =
      Real.sqrt n * FloatingPoint.highamTildeGamma c n u_p * ‖A‖ := by rfl
@[simp, grind =] theorem nystromFinPrecEstimate_zero_const (n : ℕ) (u_p : ℝ) (A : Matrix m l ℝ) :
    nystromFinPrecEstimate 0 n u_p A = 0 := by simp [nystromFinPrecEstimate_def]
@[simp, grind =] theorem nystromFinPrecEstimate_zero_dim (c u_p : ℝ) (A : Matrix m l ℝ) :
    nystromFinPrecEstimate c 0 u_p A = 0 := by simp [nystromFinPrecEstimate_def]
@[simp, grind =] theorem nystromFinPrecEstimate_zero_roundoff (c : ℝ) (n : ℕ) (A : Matrix m l ℝ) :
    nystromFinPrecEstimate c n 0 A = 0 := by simp [nystromFinPrecEstimate_def]
@[simp, grind =] theorem nystromFinPrecEstimate_zero_matrix (c : ℝ) (n : ℕ) (u_p : ℝ) :
    nystromFinPrecEstimate c n u_p (0 : Matrix m l ℝ) = 0 := by simp [nystromFinPrecEstimate_def]
/-- Reduction at `c = 1` to `√n * FloatingPoint.gammaConst n u_p * ‖A‖`. -/
@[simp, grind =] theorem nystromFinPrecEstimate_one (n : ℕ) (u_p : ℝ) (A : Matrix m l ℝ) :
    nystromFinPrecEstimate 1 n u_p A = Real.sqrt n * FloatingPoint.gammaConst n u_p * ‖A‖ := by
  rw [nystromFinPrecEstimate_def, FloatingPoint.highamTildeGamma_one]
/-- Nonnegativity of `nystromFinPrecEstimate` when `0 ≤ c`, `0 ≤ u_p`, and `c * n * u_p < 1`. -/
theorem nystromFinPrecEstimate_nonneg {c : ℝ} (hc : 0 ≤ c) {n : ℕ} {u_p : ℝ} (hu : 0 ≤ u_p)
    (hcnu : c * (n : ℝ) * u_p < 1) (A : Matrix m l ℝ) : 0 ≤ nystromFinPrecEstimate c n u_p A :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg n)
    (FloatingPoint.highamTildeGamma_nonneg hc hu hcnu)) (norm_nonneg A)
/-- Strict positivity of `nystromFinPrecEstimate` when `0 < c`, `1 ≤ n`, `0 < u_p`,
`c * n * u_p < 1`, and `A ≠ 0`. -/
theorem nystromFinPrecEstimate_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {u_p : ℝ}
    (hu : 0 < u_p) (hcnu : c * (n : ℝ) * u_p < 1) {A : Matrix m l ℝ} (hA : A ≠ 0) :
    0 < nystromFinPrecEstimate c n u_p A := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ_pos : 0 < FloatingPoint.highamTildeGamma c n u_p := by
    rw [FloatingPoint.highamTildeGamma_def]; exact div_pos (by positivity) (sub_pos.mpr hcnu)
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr hn_pos) hγ_pos) (norm_pos_iff.mpr hA)
/-- Strict monotonicity of `nystromFinPrecEstimate` in the unit roundoff `u_p`. -/
theorem nystromFinPrecEstimate_strictMono_roundoff {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ : ℝ} (hu₁₂ : u₁ < u₂) (hcnu₂ : c * (n : ℝ) * u₂ < 1) {A : Matrix m l ℝ} (hA : A ≠ 0) :
    nystromFinPrecEstimate c n u₁ A < nystromFinPrecEstimate c n u₂ A := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx₁₂ : c * (n : ℝ) * u₁ < c * (n : ℝ) * u₂ :=
    mul_lt_mul_of_pos_left hu₁₂ (mul_pos hc hn_pos)
  have hγ_lt : FloatingPoint.highamTildeGamma c n u₁ < FloatingPoint.highamTildeGamma c n u₂ := by
    rw [FloatingPoint.highamTildeGamma_def, FloatingPoint.highamTildeGamma_def,
      div_lt_div_iff₀ (by linarith) (sub_pos.mpr hcnu₂)]; nlinarith
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hγ_lt (Real.sqrt_pos.mpr hn_pos))
    (norm_pos_iff.mpr hA)
/-- Strict ordering of `nystromFinPrecEstimate` between IEEE-754 `binary64` and `binary32`. -/
theorem nystromFinPrecEstimate_binary64_lt_binary32 {n : ℕ} (hn : 1 ≤ n)
    (hnu : (n : ℝ) * FloatingPoint.binary32UnitRoundoff < 1) {A : Matrix m l ℝ} (hA : A ≠ 0) :
    nystromFinPrecEstimate 1 n FloatingPoint.binary64UnitRoundoff A <
      nystromFinPrecEstimate 1 n FloatingPoint.binary32UnitRoundoff A :=
  nystromFinPrecEstimate_strictMono_roundoff zero_lt_one hn
    FloatingPoint.binary64UnitRoundoff_lt_binary32UnitRoundoff (by linarith) hA
/-- Strict ordering of `nystromFinPrecEstimate` between IEEE-754 `binary32` and `binary16`. -/
theorem nystromFinPrecEstimate_binary32_lt_binary16 {n : ℕ} (hn : 1 ≤ n)
    (hnu : (n : ℝ) * FloatingPoint.binary16UnitRoundoff < 1) {A : Matrix m l ℝ} (hA : A ≠ 0) :
    nystromFinPrecEstimate 1 n FloatingPoint.binary32UnitRoundoff A <
      nystromFinPrecEstimate 1 n FloatingPoint.binary16UnitRoundoff A :=
  nystromFinPrecEstimate_strictMono_roundoff zero_lt_one hn
    FloatingPoint.binary32UnitRoundoff_lt_binary16UnitRoundoff (by linarith) hA
/-- **Floating-point sketch product backward error bound** in terms of `nystromFinPrecEstimate`. -/
theorem l2_opNorm_sub_flMatMul_le_nystromFinPrecEstimate {n : ℕ} {K : Type*}
    [Fintype K] [DecidableEq K] [Nonempty K] (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) K ℝ} (hQ : Qᵀ * Q = 1) {δ η : Fin n → K → Fin n → ℝ} {u_p : ℝ}
    (hu : 0 ≤ u_p) (hnu : Real.sqrt (Fintype.card K) * (n : ℝ) * u_p < 1)
    (hδ : ∀ i k j, |δ i k j| ≤ u_p) (hη : ∀ i k j, |η i k j| ≤ u_p) :
    ‖A * Q - FloatingPoint.flMatMul A Q δ η‖ ≤
      nystromFinPrecEstimate (Real.sqrt (Fintype.card K)) n u_p A := by
  simpa only [Fintype.card_fin, nystromFinPrecEstimate_def] using
    FloatingPoint.l2_opNorm_sub_flMatMul_le_highamTildeGamma_of_orthonormal A Q hQ δ η hu hnu hδ hη
end FinPrecEstimate

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- **Concrete `2 × 2` SPD witness for `nystromHeuristicRatio`**: `nystromHeuristicRatio A 0 = 1`,
`nystromHeuristicRatio A 1 = 1 / 4`, and equality holds in `nystromHeuristicRatio_le_relError`. -/
theorem exists_nystromHeuristicRatio_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ nystromHeuristicRatio A 0 = 1 ∧ nystromHeuristicRatio A 1 = 1 / 4 ∧
      ‖psdNystromError A X‖ / ‖A‖ = 1 / 4 := by
  obtain ⟨A, X, hApd, happrox, herr, herr_norm, hσ1, _, _⟩ :=
    exists_psdNystromApprox_witness_fin_two
  have hAne : A ≠ 0 := fun h ↦ by
    rw [h, psdNystromApprox_zero_left] at happrox; simpa using congr_fun₂ happrox 0 0
  have hAnorm : ‖A‖ = 4 := by
    have hA_eq : A = diagonal ![(4 : ℝ), 1] := by
      rw [← psdNystromApprox_add_psdNystromError A X, happrox, herr]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hA_eq, l2_opNorm_diagonal_antitone_zero (r := 2) (by decide)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)]; simp
  exact ⟨A, X, hApd, nystromHeuristicRatio_zero_index hAne,
    by rw [nystromHeuristicRatio_def, hσ1, hAnorm], by rw [herr_norm, hAnorm]⟩

/-- **Concrete `5 × 5` SPD witness (`k = 4`) for the Frangella–Tropp–Udell expected Gaussian
Nyström error bound** at `A = diagonal ![16, 8, 4, 2, 1]`: `20 + (56 / 3) * exp 1 ^ 2`. -/
theorem exists_ftu_expected_error_witness_fin_four :
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ, A.PosDef ∧ (toEuclideanLin A).singularValues (4 - 2) = 4 ∧
      ∑ j ∈ Finset.Ico (4 - 2) 5, (toEuclideanLin A).singularValues j = 7 ∧
      ∫ G : Matrix (Fin 5) (Fin 4) ℝ, ‖psdNystromError A G‖
          ∂(TauCeti.Probability.stdGaussianMatrix 5 4) ≤ 20 + (56 / 3 : ℝ) * Real.exp 1 ^ 2 := by
  let w : Fin 5 → ℝ := ![(16 : ℝ), 8, 4, 2, 1]
  let A : Matrix (Fin 5) (Fin 5) ℝ := diagonal w
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [w]
  have hA_sv : ∀ i : Fin 5, (toEuclideanLin A).singularValues i = w i :=
    singularValues_diagonal_antitone (fun i ↦ by fin_cases i <;> norm_num [w])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> norm_num)
  have hσ2 : (toEuclideanLin A).singularValues 2 = 4 := by simpa [w] using hA_sv ⟨2, by decide⟩
  have hσ3 : (toEuclideanLin A).singularValues 3 = 2 := by simpa [w] using hA_sv ⟨3, by decide⟩
  have hσ4 : (toEuclideanLin A).singularValues 4 = 1 := by simpa [w] using hA_sv ⟨4, by decide⟩
  have hsum : ∑ j ∈ Finset.Ico 2 5, (toEuclideanLin A).singularValues j = 7 := by
    rw [show Finset.Ico 2 5 = ({2, 3, 4} : Finset ℕ) by decide]; simp [hσ2, hσ3, hσ4]; norm_num
  refine ⟨A, hApd, hσ2, hsum, (integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_inf
    (k := 4) (by decide) hApd.posSemidef).trans_eq ?_⟩
  simp only [show Finset.Icc 2 (4 - 2) = ({2} : Finset ℕ) by decide, Finset.inf'_singleton]
  norm_num [hσ2, hsum]; ring
end Witnesses

end Papers.arxiv_2205_13355
