module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Agafonov, Brahim Erraji, Martin
   Takáč, "FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching
   with Compressed Gradient Differences", arXiv:2210.09626 (v1),
   https://arxiv.org/abs/2210.09626. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.LinearAlgebra.Lagrange
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.SpectralFunction
import Papers.arxiv_2210_09626.Preliminaries
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# FLECS-CGD Matrix Operators, Spectral Truncation, and Reduced QR Factorization

Spectral truncation of symmetric matrices, reduced Gram–Schmidt QR factorization of sketched
curvature matrices, Hessian approximation updates (Truncated L-SR1 and Direct updates), search
direction operators (Truncated Inverse Hessian approximation and FedSONIA), equivalence of the
FedSONIA subspace-decomposed direction with a full-space symmetric operator, and uniform Loewner
bounds for FLECS-CGD preconditioning operators.

## Main declarations

- `Papers.arxiv_2210_09626.truncScalar`, `Papers.arxiv_2210_09626.truncInvScalar`,
  `Papers.arxiv_2210_09626.symmPart`, `Papers.arxiv_2210_09626.truncInvHessian`,
  `Papers.arxiv_2210_09626.cfc_diagonal_eq`,
  `Papers.arxiv_2210_09626.truncInvHessian_eq_of_eigendecomp`,
  `Papers.arxiv_2210_09626.truncInvHessian_loewner_bounds`,
  `Papers.arxiv_2210_09626.measurable_truncInvHessian`.
- `Papers.arxiv_2210_09626.colVec`, `Papers.arxiv_2210_09626.gsCol`,
  `Papers.arxiv_2210_09626.thinQRActiveIdx`, `Papers.arxiv_2210_09626.thinQRQ`,
  `Papers.arxiv_2210_09626.thinQRQActive`, `Papers.arxiv_2210_09626.thinQRR`,
  `Papers.arxiv_2210_09626.thinQRRActive`, `Papers.arxiv_2210_09626.thinQR_mul_eq`,
  `Papers.arxiv_2210_09626.thinQR_active_mul_eq`,
  `Papers.arxiv_2210_09626.thinQR_upperTriangular`,
  `Papers.arxiv_2210_09626.thinQR_QActive_transpose_mul`,
  `Papers.arxiv_2210_09626.thinQR_Q_mul_transpose_eq_active`,
  `Papers.arxiv_2210_09626.thinQR_Q_transpose_mul_of_linearIndependent`.
- `Papers.arxiv_2210_09626.truncatedLSR1Update`,
  `Papers.arxiv_2210_09626.directHessianRankUpdate`,
  `Papers.arxiv_2210_09626.directHessianUpdate`,
  `Papers.arxiv_2210_09626.algApproxTruncOperator`,
  `Papers.arxiv_2210_09626.algApproxTruncDirection`,
  `Papers.arxiv_2210_09626.fedSoniaHessian`,
  `Papers.arxiv_2210_09626.fedSoniaSubspaceBasis`,
  `Papers.arxiv_2210_09626.fedSoniaOperator`,
  `Papers.arxiv_2210_09626.fedSoniaGradProj`,
  `Papers.arxiv_2210_09626.fedSoniaGradOrth`,
  `Papers.arxiv_2210_09626.fedSoniaDirection`.
- `Papers.arxiv_2210_09626.algApproxTruncDirection_eq`,
  `Papers.arxiv_2210_09626.fedSoniaDirection_eq`,
  `Papers.arxiv_2210_09626.algApproxTruncOperator_loewner_bounds`,
  `Papers.arxiv_2210_09626.fedSoniaOperator_loewner_bounds`,
  `Papers.arxiv_2210_09626.fedSoniaOperator_posDef`,
  `Papers.arxiv_2210_09626.exists_loewner_bounds_flecs_operators`,
  `Papers.arxiv_2210_09626.norm_toEuclideanLin_le_of_le_smul_one`.

## Source correspondence

- Definition 7 (`main.tex`, lines 413–416): `truncScalar`, `truncInvScalar`, `truncInvHessian`,
  `truncInvHessian_eq_of_eigendecomp`, `truncInvHessian_loewner_bounds`.
- Algorithm 2 (`main.tex`, lines 378–393): `truncatedLSR1Update`, `isHermitian_truncatedLSR1Update`,
  `truncatedLSR1Update_eq_of_eigendecomp`.
- Algorithm 3 (`main.tex`, lines 395–408): `directHessianRankUpdate`, `directHessianUpdate`,
  `isHermitian_directHessianRankUpdate`, `isHermitian_directHessianUpdate`.
- Algorithm 4 (`main.tex`, lines 419–432): `algApproxTruncOperator`, `algApproxTruncDirection`.
- Algorithm 5 (`main.tex`, lines 434–453): `fedSoniaHessian`, `fedSoniaSubspaceBasis`,
  `fedSoniaOperator`, `fedSoniaGradProj`, `fedSoniaGradOrth`, `fedSoniaDirection`.
- Lemma 8 (`main.tex`, lines 506–512): `algApproxTruncDirection_eq`, `fedSoniaDirection_eq`.
- Lemma 9 (`main.tex`, lines 513–521): `algApproxTruncOperator_loewner_bounds`,
  `fedSoniaOperator_loewner_bounds`, `exists_loewner_bounds_flecs_operators`,
  `norm_toEuclideanLin_le_of_le_smul_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2210_09626

/-! ### Private Matrix, Spectral, and Euclidean Helpers -/

private lemma isHermitian_real_iff_transpose {n : Type*} (A : Matrix n n ℝ) :
    A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma aeval_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (q : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal lam) q = Matrix.diagonal (fun i ↦ q.eval (lam i)) := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    rw [map_add, ihp, ihr, Matrix.diagonal_add]
    congr 1; ext i; exact (Polynomial.eval_add).symm
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow, ← Matrix.diagonal_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [h]
      · simp [hik]

private lemma mem_spectrum_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    {t : ℝ} (ht : t ∈ spectrum ℝ (Matrix.diagonal lam)) :
    ∃ i : ι, lam i = t := by
  by_contra! hne
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at ht
  apply ht
  refine ⟨⟨t • (1 : Matrix ι ι ℝ) - Matrix.diagonal lam,
    Matrix.diagonal (fun i ↦ (t - lam i)⁻¹), ?_, ?_⟩, rfl⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single j]
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.sub_apply, Matrix.smul_apply,
          mul_inv_cancel₀ (sub_ne_zero.mpr (hne i).symm)]
      · simp [Matrix.sub_apply, Matrix.smul_apply, hij]
    · intro k _ hk
      simp [Matrix.diagonal_apply, hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.sub_apply, Matrix.smul_apply,
          inv_mul_cancel₀ (sub_ne_zero.mpr (hne i).symm)]
      · simp [Matrix.sub_apply, Matrix.smul_apply, hij]
    · intro k _ hk
      simp [Matrix.diagonal_apply, hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma smul_one_le_smul_one {n : Type*} [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) :
    a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma posSemidef_one_sub_mul_transpose {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix (Fin d) κ ℝ} (hV : Vᵀ * V = 1) :
    (1 - V * Vᵀ : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
  let P : Matrix (Fin d) (Fin d) ℝ := 1 - V * Vᵀ
  have hPT : Pᵀ = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPP : Pᵀ * P = P := by
    rw [hPT]
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]
    abel
  have hpsd : (Pᴴ * P).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hPP] at hpsd

private lemma posSemidef_mul_diagonal_mul_transpose {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix (Fin d) κ ℝ) {w : κ → ℝ} (hw : ∀ s, 0 ≤ w s) :
    (V * Matrix.diagonal w * Vᵀ).PosSemidef := by
  have hd : (Matrix.diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  have h := hd.conjTranspose_mul_mul_same Vᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h

private lemma euclidean_inner_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ k : Fin d, u.ofLp k * v.ofLp k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Section 1: Spectral Truncation -/

/-- Scalar spectral truncation $\min\{\max\{|x|, \omega\}, \Omega\}$ clamping $|x|$ to
$[\omega, \Omega]$. -/
@[expose] def truncScalar (ω Ω x : ℝ) : ℝ := min (max |x| ω) Ω

/-- Definitional characterization of `truncScalar`. -/
theorem truncScalar_def (ω Ω x : ℝ) : truncScalar ω Ω x = min (max |x| ω) Ω := rfl

/-- Positivity of `truncScalar` when `0 < ω` and `0 < Ω`. -/
theorem truncScalar_pos {ω Ω : ℝ} (hω : 0 < ω) (hΩ : 0 < Ω) (x : ℝ) :
    0 < truncScalar ω Ω x :=
  lt_min (lt_of_lt_of_le hω (le_max_right _ _)) hΩ

/-- Lower bound `ω ≤ truncScalar ω Ω x` when `ω ≤ Ω`. -/
theorem le_truncScalar {ω Ω : ℝ} (hωΩ : ω ≤ Ω) (x : ℝ) :
    ω ≤ truncScalar ω Ω x :=
  le_min (le_max_right _ _) hωΩ

/-- Upper bound `truncScalar ω Ω x ≤ Ω`. -/
theorem truncScalar_le (ω Ω x : ℝ) : truncScalar ω Ω x ≤ Ω :=
  min_le_right _ _

/-- Continuity of `truncScalar ω Ω` on `ℝ`. -/
theorem continuous_truncScalar (ω Ω : ℝ) : Continuous (truncScalar ω Ω) :=
  (continuous_abs.max continuous_const).min continuous_const

/-- Scalar truncated inverse $(\min\{\max\{|x|, \omega\}, \Omega\})^{-1}$. -/
@[expose] def truncInvScalar (ω Ω x : ℝ) : ℝ := (truncScalar ω Ω x)⁻¹

/-- Definitional characterization of `truncInvScalar`. -/
theorem truncInvScalar_def (ω Ω x : ℝ) : truncInvScalar ω Ω x = (truncScalar ω Ω x)⁻¹ := rfl

/-- Positivity of `truncInvScalar` when `0 < ω` and `0 < Ω`. -/
theorem truncInvScalar_pos {ω Ω : ℝ} (hω : 0 < ω) (hΩ : 0 < Ω) (x : ℝ) :
    0 < truncInvScalar ω Ω x :=
  inv_pos.mpr (truncScalar_pos hω hΩ x)

/-- Lower bound `Ω⁻¹ ≤ truncInvScalar ω Ω x` when `0 < ω ≤ Ω`. -/
theorem inv_le_truncInvScalar {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) (x : ℝ) :
    Ω⁻¹ ≤ truncInvScalar ω Ω x :=
  inv_anti₀ (truncScalar_pos hω (hω.trans_le hωΩ) x) (truncScalar_le ω Ω x)

/-- Upper bound `truncInvScalar ω Ω x ≤ ω⁻¹` when `0 < ω ≤ Ω`. -/
theorem truncInvScalar_le_inv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) (x : ℝ) :
    truncInvScalar ω Ω x ≤ ω⁻¹ :=
  inv_anti₀ hω (le_truncScalar hωΩ x)

/-- Continuity of `truncInvScalar ω Ω` on `ℝ` when `0 < ω` and `0 < Ω`. -/
theorem continuous_truncInvScalar {ω Ω : ℝ} (hω : 0 < ω) (hΩ : 0 < Ω) :
    Continuous (truncInvScalar ω Ω) :=
  (continuous_truncScalar ω Ω).inv₀ fun x ↦ (truncScalar_pos hω hΩ x).ne'

/-- Symmetric part $\frac{1}{2}(B + B^T)$ of a real square matrix. -/
@[expose] def symmPart {n : Type*} (B : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ)

/-- Definitional characterization of `symmPart`. -/
theorem symmPart_def {n : Type*} (B : Matrix n n ℝ) :
    symmPart B = (1 / 2 : ℝ) • (B + Bᵀ) := rfl

/-- Entrywise formula for `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply {n : Type*} (B : Matrix n n ℝ) (i j : n) :
    symmPart B i j = (1 / 2 : ℝ) * (B i j + B j i) := rfl

/-- The symmetric part of any real matrix is Hermitian. -/
theorem isHermitian_symmPart {n : Type*} (B : Matrix n n ℝ) :
    (symmPart B).IsHermitian := by
  rw [isHermitian_real_iff_transpose]
  ext i j
  simp [symmPart_apply, add_comm]

/-- A real Hermitian matrix equals its own symmetric part. -/
theorem symmPart_of_isHermitian {n : Type*} {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    symmPart B = B := by
  rw [isHermitian_real_iff_transpose] at hB
  ext i j
  have hij : B j i = B i j := (congrFun₂ hB j i).symm
  simp only [symmPart_apply, hij]
  ring

/-- Continuity of `symmPart` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem continuous_symmPart {d : ℕ} : Continuous (symmPart (n := Fin d)) :=
  (continuous_id.add continuous_id.matrix_transpose).const_smul (1 / 2 : ℝ)

/-- Borel measurability of `symmPart` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_symmPart {d : ℕ} : Measurable (symmPart (n := Fin d)) :=
  continuous_symmPart.measurable

/-- Truncated inverse Hessian operator $(|B|_\omega^\Omega)^{-1}$ defined via continuous
functional calculus of `truncInvScalar ω Ω` on `symmPart B`. -/
@[expose] def truncInvHessian {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  cfc (truncInvScalar ω Ω) (symmPart B)

/-- Definitional characterization of `truncInvHessian`. -/
theorem truncInvHessian_def {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    truncInvHessian ω Ω B = cfc (truncInvScalar ω Ω) (symmPart B) := rfl

/-- `truncInvHessian ω Ω B` is Hermitian for every matrix `B`. -/
theorem isHermitian_truncInvHessian {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    (truncInvHessian ω Ω B).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

/-- For Hermitian `B`, `truncInvHessian ω Ω B` equals `cfc (truncInvScalar ω Ω) B`. -/
theorem truncInvHessian_of_isHermitian {d : ℕ} (ω Ω : ℝ) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) :
    truncInvHessian ω Ω B = cfc (truncInvScalar ω Ω) B := by
  rw [truncInvHessian_def, symmPart_of_isHermitian hB]

/-- Continuous functional calculus of `f : ℝ → ℝ` on a real diagonal matrix applies `f`
entrywise along the diagonal. -/
theorem cfc_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (lam : ι → ℝ) :
    cfc f (Matrix.diagonal lam) = Matrix.diagonal (fun i ↦ f (lam i)) := by
  classical
  let s : Finset ℝ := Finset.univ.image lam
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hdiag : (Matrix.diagonal lam).IsHermitian := by
    rw [isHermitian_real_iff_transpose]; simp
  have hcfc : cfc f (Matrix.diagonal lam) = cfc (fun x : ℝ ↦ q.eval x) (Matrix.diagonal lam) :=
    cfc_congr fun t ht ↦ by
      obtain ⟨i, rfl⟩ := mem_spectrum_diagonal lam ht
      exact (hq _ (Finset.mem_image_of_mem lam (Finset.mem_univ i))).symm
  rw [hcfc, cfc_polynomial q (Matrix.diagonal lam) hdiag.isSelfAdjoint, aeval_diagonal]
  congr 1; ext i
  exact hq _ (Finset.mem_image_of_mem lam (Finset.mem_univ i))

private lemma cfc_symmPart_eq_of_eigendecomp {n : ℕ} (f : ℝ → ℝ)
    {A V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1)
    (hA : A = V * Matrix.diagonal lam * Vᵀ) :
    cfc f (symmPart A) = V * Matrix.diagonal (fun i ↦ f (lam i)) * Vᵀ := by
  have hA_herm : A.IsHermitian := by
    rw [isHermitian_real_iff_transpose, hA]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hD_herm : (Matrix.diagonal lam).IsHermitian := by
    rw [isHermitian_real_iff_transpose]; simp
  have hAV : A * V = V * Matrix.diagonal lam := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hV1, Matrix.mul_one]
  rw [symmPart_of_isHermitian hA_herm]
  calc cfc f A = cfc f A * (V * Vᵀ) := by rw [hV2, Matrix.mul_one]
    _ = (cfc f A * V) * Vᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (V * cfc f (Matrix.diagonal lam)) * Vᵀ := by
        rw [hA_herm.cfc_mul_eq_mul_cfc hD_herm hAV f]
    _ = V * Matrix.diagonal (fun i ↦ f (lam i)) * Vᵀ := by rw [cfc_diagonal_eq]

/-- Spectral eigendecomposition formula for `truncInvHessian`: if `B = V * diagonal lam * Vᵀ`
with orthogonal `V`, then `truncInvHessian ω Ω B = V * diagonal (truncInvScalar ω Ω ∘ lam) * Vᵀ`.
-/
theorem truncInvHessian_eq_of_eigendecomp {d : ℕ} (ω Ω : ℝ)
    {B V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1)
    (hB : B = V * Matrix.diagonal lam * Vᵀ) :
    truncInvHessian ω Ω B =
      V * Matrix.diagonal (fun i ↦ truncInvScalar ω Ω (lam i)) * Vᵀ :=
  cfc_symmPart_eq_of_eigendecomp (truncInvScalar ω Ω) hV1 hV2 hB

/-- Loewner sandwich bounds `Ω⁻¹ • 1 ≤ truncInvHessian ω Ω B ≤ ω⁻¹ • 1` for `0 < ω ≤ Ω`. -/
theorem truncInvHessian_loewner_bounds {d : ℕ} {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    Ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ truncInvHessian ω Ω B ∧
      truncInvHessian ω Ω B ≤ ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let S := symmPart B
  have hS : S.IsHermitian := isHermitian_symmPart B
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  have hlo_const : Ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = cfc (fun _ : ℝ ↦ Ω⁻¹) S := by
    rw [cfc_const Ω⁻¹ S hS.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hhi_const : ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = cfc (fun _ : ℝ ↦ ω⁻¹) S := by
    rw [cfc_const ω⁻¹ S hS.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [truncInvHessian_def]
  refine ⟨?_, ?_⟩
  · rw [hlo_const]
    exact (cfc_le_iff _ _ S (hfin.continuousOn _) (hfin.continuousOn _) hS.isSelfAdjoint).mpr
      fun r _ ↦ inv_le_truncInvScalar hω hωΩ r
  · rw [hhi_const]
    exact (cfc_le_iff _ _ S (hfin.continuousOn _) (hfin.continuousOn _) hS.isSelfAdjoint).mpr
      fun r _ ↦ truncInvScalar_le_inv hω hωΩ r

/-- Borel measurability of `truncInvHessian ω Ω` when `0 < ω` and `0 < Ω`. -/
theorem measurable_truncInvHessian {d : ℕ} {ω Ω : ℝ} (hω : 0 < ω) (hΩ : 0 < Ω) :
    Measurable (truncInvHessian (d := d) ω Ω) :=
  (TauCeti.measurable_matrix_cfc (continuous_truncInvScalar hω hΩ)).comp measurable_symmPart

/-! ### Section 2: Thin / Reduced QR Factorization -/

/-- The `j`-th column of `Y : Matrix (Fin d) (Fin m) ℝ` as a vector in `EuclideanSpace ℝ (Fin d)`.
-/
@[expose] def colVec {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Y i j)

/-- Definitional characterization of `colVec`. -/
theorem colVec_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    colVec Y j = WithLp.toLp 2 (fun i ↦ Y i j) := rfl

/-- Coordinate projection of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) (i : Fin d) :
    (colVec Y j).ofLp i = Y i j := rfl

/-- The `j`-th normalized Gram–Schmidt column vector of `Y`. -/
@[expose] def gsCol {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  InnerProductSpace.gramSchmidtNormed ℝ (colVec Y) j

/-- Definitional characterization of `gsCol`. -/
theorem gsCol_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    gsCol Y j = InnerProductSpace.gramSchmidtNormed ℝ (colVec Y) j := rfl

/-- Coordinate projection of `gsCol`. -/
@[simp, grind =]
theorem gsCol_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) (i : Fin d) :
    (gsCol Y j).ofLp i = (InnerProductSpace.gramSchmidtNormed ℝ (colVec Y) j).ofLp i := rfl

/-- Subtype of active (nonzero) Gram–Schmidt column indices of `Y`. -/
abbrev thinQRActiveIdx {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) : Type :=
  {j : Fin m // gsCol Y j ≠ 0}

/-- Full `d × m` Gram–Schmidt factor `Q` of `Y`. -/
@[expose] def thinQRQ {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (gsCol Y j).ofLp i

/-- Definitional characterization of `thinQRQ`. -/
theorem thinQR_Q_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRQ Y = Matrix.of fun i j ↦ (gsCol Y j).ofLp i := rfl

/-- Entrywise formula for `thinQRQ`. -/
@[simp, grind =]
theorem thinQR_Q_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    thinQRQ Y i j = (gsCol Y j).ofLp i := rfl

/-- Reduced `d × r` orthonormal factor `Q_act` restricted to active Gram–Schmidt columns. -/
@[expose] def thinQRQActive {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (thinQRActiveIdx Y) ℝ :=
  Matrix.of fun i j ↦ (gsCol Y j.1).ofLp i

/-- Definitional characterization of `thinQRQActive`. -/
theorem thinQR_QActive_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRQActive Y = Matrix.of fun i j ↦ (gsCol Y j.1).ofLp i := rfl

/-- Entrywise formula for `thinQRQActive`. -/
@[simp, grind =]
theorem thinQR_QActive_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (i : Fin d)
    (j : thinQRActiveIdx Y) :
    thinQRQActive Y i j = (gsCol Y j.1).ofLp i := rfl

/-- Upper-triangular `m × m` Gram–Schmidt coordinate factor `R` of `Y`. -/
@[expose] def thinQRR {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪gsCol Y i, colVec Y j⟫_ℝ

/-- Definitional characterization of `thinQRR`. -/
theorem thinQR_R_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRR Y = Matrix.of fun i j ↦ ⟪gsCol Y i, colVec Y j⟫_ℝ := rfl

/-- Entrywise formula for `thinQRR`. -/
@[simp, grind =]
theorem thinQR_R_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (i j : Fin m) :
    thinQRR Y i j = ⟪gsCol Y i, colVec Y j⟫_ℝ := rfl

/-- Reduced `r × m` factor `R_act` restricted to active Gram–Schmidt rows. -/
@[expose] def thinQRRActive {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (thinQRActiveIdx Y) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪gsCol Y i.1, colVec Y j⟫_ℝ

/-- Definitional characterization of `thinQRRActive`. -/
theorem thinQR_RActive_def {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRRActive Y = Matrix.of fun i j ↦ ⟪gsCol Y i.1, colVec Y j⟫_ℝ := rfl

/-- Entrywise formula for `thinQRRActive`. -/
@[simp, grind =]
theorem thinQR_RActive_apply {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (i : thinQRActiveIdx Y)
    (j : Fin m) :
    thinQRRActive Y i j = ⟪gsCol Y i.1, colVec Y j⟫_ℝ := rfl

private lemma gsCol_inner_smul_eq {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (k j : Fin m) :
    ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k =
      (⟪InnerProductSpace.gramSchmidt ℝ (colVec Y) k, colVec Y j⟫_ℝ /
        ‖InnerProductSpace.gramSchmidt ℝ (colVec Y) k‖ ^ 2) •
        InnerProductSpace.gramSchmidt ℝ (colVec Y) k := by
  let gk := InnerProductSpace.gramSchmidt ℝ (colVec Y) k
  change ⟪(‖gk‖ : ℝ)⁻¹ • gk, colVec Y j⟫_ℝ • ((‖gk‖ : ℝ)⁻¹ • gk) =
    (⟪gk, colVec Y j⟫_ℝ / ‖gk‖ ^ 2) • gk
  by_cases hgk : gk = 0
  · simp [hgk]
  · rw [real_inner_smul_left, smul_smul, div_eq_mul_inv, sq, mul_inv]
    ring_nf

private lemma gsCol_inner_self_smul {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    ⟪gsCol Y j, colVec Y j⟫_ℝ • gsCol Y j = InnerProductSpace.gramSchmidt ℝ (colVec Y) j := by
  let g := InnerProductSpace.gramSchmidt ℝ (colVec Y)
  have hinner : ⟪g j, colVec Y j⟫_ℝ = ‖g j‖ ^ 2 := by
    have hdef := InnerProductSpace.gramSchmidt_def'' ℝ (colVec Y) j
    have horth : ∑ i ∈ Finset.Iio j,
        (⟪g i, colVec Y j⟫_ℝ / ‖g i‖ ^ 2) * ⟪g j, g i⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : j ≠ i := (Finset.mem_Iio.mp hi).ne'
        rw [InnerProductSpace.gramSchmidt_orthogonal ℝ (colVec Y) hij, mul_zero]
    calc ⟪g j, colVec Y j⟫_ℝ
        = ⟪g j, g j + ∑ i ∈ Finset.Iio j, (⟪g i, colVec Y j⟫_ℝ / ‖g i‖ ^ 2) • g i⟫_ℝ := by
          conv_lhs => rw [hdef]
          rfl
      _ = ⟪g j, g j⟫_ℝ + ∑ i ∈ Finset.Iio j,
          (⟪g i, colVec Y j⟫_ℝ / ‖g i‖ ^ 2) * ⟪g j, g i⟫_ℝ := by
          rw [inner_add_right, inner_sum]; simp [inner_smul_right]
      _ = ‖g j‖ ^ 2 := by rw [horth, add_zero, real_inner_self_eq_norm_sq]
  rw [gsCol_inner_smul_eq, hinner]
  by_cases hgj : g j = 0
  · simp [g, hgj]
  · have hnorm : ‖g j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgj)
    rw [div_self hnorm, one_smul]

private lemma gsCol_inner_eq_zero_of_lt {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ)
    {j k : Fin m} (hjk : j < k) :
    ⟪gsCol Y k, colVec Y j⟫_ℝ = 0 := by
  rw [gsCol_def, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular ℝ (colVec Y) hjk, mul_zero]

private lemma sum_gsCol_inner_smul {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    ∑ k : Fin m, ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k = colVec Y j := by
  have hsub : ∑ k : Fin m, ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k =
      ∑ k ∈ insert j (Finset.Iio j), ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_insert, Finset.mem_Iio, not_or, not_lt] at hk
    have hjk : j < k := lt_of_le_of_ne hk.2 (Ne.symm hk.1)
    rw [gsCol_inner_eq_zero_of_lt Y hjk, zero_smul]
  rw [hsub, Finset.sum_insert Finset.notMem_Iio_self, gsCol_inner_self_smul]
  simp_rw [gsCol_inner_smul_eq]
  exact (InnerProductSpace.gramSchmidt_def'' ℝ (colVec Y) j).symm

/-- Exact full QR reconstruction `thinQRQ Y * thinQRR Y = Y` for every matrix `Y`. -/
theorem thinQR_mul_eq {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRQ Y * thinQRR Y = Y := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ k : Fin m, ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k).ofLp i = (colVec Y j).ofLp i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (sum_gsCol_inner_smul Y j)
  have hofLp : (∑ k : Fin m, ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k).ofLp i =
      ∑ k : Fin m, thinQRQ Y i k * thinQRR Y k j := by
    have hsum_ofLp : ∀ s : Finset (Fin m),
        (∑ k ∈ s, ⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k).ofLp =
          ∑ k ∈ s, (⟪gsCol Y k, colVec Y j⟫_ℝ • gsCol Y k).ofLp := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_ofLp, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [thinQR_Q_apply, thinQR_R_apply, mul_comm]
  rw [← hofLp, hsum, colVec_apply]

/-- Exact reduced QR reconstruction `thinQRQActive Y * thinQRRActive Y = Y` for every matrix
`Y`. -/
theorem thinQR_active_mul_eq {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRQActive Y * thinQRRActive Y = Y := by
  conv_rhs => rw [← thinQR_mul_eq Y]
  ext i j
  simp only [Matrix.mul_apply, thinQR_QActive_apply, thinQR_RActive_apply,
    thinQR_Q_apply, thinQR_R_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Fin m ↦ gsCol Y k ≠ 0))
    (fun _ ↦ by simp)
    (fun k ↦ (gsCol Y k).ofLp i * ⟪gsCol Y k, colVec Y j⟫_ℝ)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
  simp [hk]

/-- `thinQRR Y` is upper triangular (`thinQRR Y i j = 0` whenever `j < i`). -/
theorem thinQR_upperTriangular {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    ∀ i j : Fin m, j < i → thinQRR Y i j = 0 := fun _ _ hij ↦
  gsCol_inner_eq_zero_of_lt Y hij

/-- The active Gram–Schmidt columns have orthonormal columns:
`(thinQRQActive Y)ᵀ * thinQRQActive Y = 1`. -/
theorem thinQR_QActive_transpose_mul {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    (thinQRQActive Y)ᵀ * thinQRQActive Y = 1 := by
  have horth : Orthonormal ℝ (fun i : thinQRActiveIdx Y ↦ gsCol Y i.1) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) (colVec Y)
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∑ k : Fin d, (thinQRQActive Y)ᵀ a k * thinQRQActive Y k b =
      ⟪gsCol Y a.1, gsCol Y b.1⟫_ℝ := by
    rw [euclidean_inner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [thinQR_QActive_apply]
  rw [hentry]
  split_ifs with hab
  · subst hab
    rw [real_inner_self_eq_norm_sq, horth.1 a, one_pow]
  · exact horth.2 hab

/-- The outer product `thinQRQ Y * (thinQRQ Y)ᵀ` agrees with the active projector
`thinQRQActive Y * (thinQRQActive Y)ᵀ` for every `Y`. -/
theorem thinQR_Q_mul_transpose_eq_active {d m : ℕ} (Y : Matrix (Fin d) (Fin m) ℝ) :
    thinQRQ Y * (thinQRQ Y)ᵀ = thinQRQActive Y * (thinQRQActive Y)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, thinQR_Q_apply, thinQR_QActive_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Fin m ↦ gsCol Y k ≠ 0))
    (fun _ ↦ by simp) (fun k ↦ (gsCol Y k).ofLp i * (gsCol Y k).ofLp j)]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
  simp [hk]

/-- When the columns of `Y` are linearly independent, `thinQRQ Y` has orthonormal columns and
its column-space projector equals that of `thinQRQActive Y`. -/
theorem thinQR_Q_transpose_mul_of_linearIndependent {d m : ℕ} {Y : Matrix (Fin d) (Fin m) ℝ}
    (hli : LinearIndependent ℝ (colVec Y)) :
    (thinQRQ Y)ᵀ * thinQRQ Y = 1 ∧
      thinQRQ Y * (thinQRQ Y)ᵀ = thinQRQActive Y * (thinQRQActive Y)ᵀ := by
  refine ⟨?_, thinQR_Q_mul_transpose_eq_active Y⟩
  have horth : Orthonormal ℝ (gsCol Y) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∑ k : Fin d, (thinQRQ Y)ᵀ a k * thinQRQ Y k b =
      ⟪gsCol Y a, gsCol Y b⟫_ℝ := by
    rw [euclidean_inner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [thinQR_Q_apply]
  rw [hentry]
  split_ifs with hab
  · subst hab
    rw [real_inner_self_eq_norm_sq, horth.1 a, one_pow]
  · exact horth.2 hab

/-! ### Section 3: Hessian Approximation Updates and Search Direction Operators -/

/-- Truncated L-SR1 Hessian approximation update:
$B_{k+1} = B_k + (\tilde{Y}_k - B_k S_k) [M_k - S_k^T \tilde{Y}_k]_\omega^\dagger
(\tilde{Y}_k - B_k S_k)^T$. -/
@[expose] def truncatedLSR1Update {d m : ℕ} (ω : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B + (Y_tilde - B * S) *
    cfc (fun x : ℝ ↦ if ω ≤ |x| then x⁻¹ else 0) (symmPart (M - Sᵀ * Y_tilde)) *
    (Y_tilde - B * S)ᵀ

/-- Definitional characterization of `truncatedLSR1Update`. -/
theorem truncatedLSR1Update_def {d m : ℕ} (ω : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    truncatedLSR1Update ω Y_tilde M B S =
      B + (Y_tilde - B * S) *
        cfc (fun x : ℝ ↦ if ω ≤ |x| then x⁻¹ else 0) (symmPart (M - Sᵀ * Y_tilde)) *
        (Y_tilde - B * S)ᵀ := rfl

/-- The Truncated L-SR1 update preserves symmetry (`IsHermitian`). -/
theorem isHermitian_truncatedLSR1Update {d m : ℕ} (ω : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    (truncatedLSR1Update ω Y_tilde M B S).IsHermitian := by
  have hD : (cfc (fun x : ℝ ↦ if ω ≤ |x| then x⁻¹ else 0)
      (symmPart (M - Sᵀ * Y_tilde))).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  rw [isHermitian_real_iff_transpose] at hB hD ⊢
  rw [truncatedLSR1Update_def, Matrix.transpose_add, hB, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hD, Matrix.mul_assoc]

/-- Eigendecomposition form of `truncatedLSR1Update` when `M - Sᵀ * Y_tilde = U * diagonal lam * Uᵀ`
for orthogonal `U`. -/
theorem truncatedLSR1Update_eq_of_eigendecomp {d m : ℕ} (ω : ℝ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hM : M - Sᵀ * Y_tilde = U * Matrix.diagonal lam * Uᵀ) :
    truncatedLSR1Update ω Y_tilde M B S =
      B + (Y_tilde - B * S) *
        (U * Matrix.diagonal (fun i ↦ if ω ≤ |lam i| then (lam i)⁻¹ else 0) * Uᵀ) *
        (Y_tilde - B * S)ᵀ := by
  rw [truncatedLSR1Update_def,
    cfc_symmPart_eq_of_eigendecomp (fun x : ℝ ↦ if ω ≤ |x| then x⁻¹ else 0) hU1 hU2 hM]

/-- Low-rank direct Hessian factor
$\widetilde{B}_k = \widetilde{Y}_k M_k^\dagger \widetilde{Y}_k^T$. -/
@[expose] def directHessianRankUpdate {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Y_tilde * M.hermitianPseudoInverse * Y_tildeᵀ

/-- Definitional characterization of `directHessianRankUpdate`. -/
theorem directHessianRankUpdate_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    directHessianRankUpdate Y_tilde M = Y_tilde * M.hermitianPseudoInverse * Y_tildeᵀ := rfl

/-- `directHessianRankUpdate` is Hermitian for every `Y_tilde` and `M`. -/
theorem isHermitian_directHessianRankUpdate {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (directHessianRankUpdate Y_tilde M).IsHermitian := by
  have hM : M.hermitianPseudoInverse.IsHermitian := Matrix.isHermitian_hermitianPseudoInverse M
  rw [isHermitian_real_iff_transpose] at hM ⊢
  rw [directHessianRankUpdate_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM, Matrix.mul_assoc]

/-- Direct convex-combination Hessian update
$B_{k+1} = (1 - \beta) B_k + \beta \widetilde{Y}_k M_k^\dagger \widetilde{Y}_k^T$. -/
@[expose] def directHessianUpdate {d m : ℕ} (β : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - β) • B + β • directHessianRankUpdate Y_tilde M

/-- Definitional characterization of `directHessianUpdate`. -/
theorem directHessianUpdate_def {d m : ℕ} (β : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    directHessianUpdate β Y_tilde M B =
      (1 - β) • B + β • directHessianRankUpdate Y_tilde M := rfl

/-- `directHessianUpdate` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_directHessianUpdate {d m : ℕ} (β : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    (directHessianUpdate β Y_tilde M B).IsHermitian := by
  have hR := isHermitian_directHessianRankUpdate Y_tilde M
  rw [isHermitian_real_iff_transpose] at hB hR ⊢
  rw [directHessianUpdate_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, hB, hR]

/-- Truncated inverse Hessian preconditioning operator $(|B|_\omega^\Omega)^{-1}$. -/
@[expose] def algApproxTruncOperator {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  truncInvHessian ω Ω B

/-- Definitional characterization of `algApproxTruncOperator`. -/
theorem algApproxTruncOperator_def {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    algApproxTruncOperator ω Ω B = truncInvHessian ω Ω B := rfl

/-- `algApproxTruncOperator` is Hermitian. -/
theorem isHermitian_algApproxTruncOperator {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    (algApproxTruncOperator ω Ω B).IsHermitian :=
  isHermitian_truncInvHessian ω Ω B

/-- Descent search direction $p = -(|B|_\omega^\Omega)^{-1} g$ for truncated inverse Hessian
approximation. -/
@[expose] def algApproxTruncDirection {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(algApproxTruncOperator ω Ω B).toEuclideanLin g

/-- Definitional characterization of `algApproxTruncDirection`. -/
theorem algApproxTruncDirection_def {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    algApproxTruncDirection ω Ω B g = -(algApproxTruncOperator ω Ω B).toEuclideanLin g := rfl

/-- FedSONIA sketched Hessian $B^{\mathrm{SONIA}} = \widetilde{Y} M^\dagger \widetilde{Y}^T$. -/
@[expose] def fedSoniaHessian {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Y_tilde * M.hermitianPseudoInverse * Y_tildeᵀ

/-- Definitional characterization of `fedSoniaHessian`. -/
theorem fedSoniaHessian_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    fedSoniaHessian Y_tilde M = Y_tilde * M.hermitianPseudoInverse * Y_tildeᵀ := rfl

/-- `fedSoniaHessian` is Hermitian. -/
theorem isHermitian_fedSoniaHessian {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (fedSoniaHessian Y_tilde M).IsHermitian :=
  isHermitian_directHessianRankUpdate Y_tilde M

/-- Compressed FedSONIA core matrix $R_{\mathrm{act}} M^\dagger R_{\mathrm{act}}^T$ on the active
Gram–Schmidt subspace. -/
@[expose] def fedSoniaCompressedHessian {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (thinQRActiveIdx Y_tilde) (thinQRActiveIdx Y_tilde) ℝ :=
  symmPart (thinQRRActive Y_tilde * M.hermitianPseudoInverse * (thinQRRActive Y_tilde)ᵀ)

/-- Definitional characterization of `fedSoniaCompressedHessian`. -/
theorem fedSoniaCompressedHessian_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    fedSoniaCompressedHessian Y_tilde M =
      symmPart (thinQRRActive Y_tilde * M.hermitianPseudoInverse * (thinQRRActive Y_tilde)ᵀ) :=
  rfl

/-- `fedSoniaCompressedHessian` is Hermitian. -/
theorem isHermitian_fedSoniaCompressedHessian {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (fedSoniaCompressedHessian Y_tilde M).IsHermitian :=
  isHermitian_symmPart _

/-- Orthonormal basis $\widetilde{V} = Q_{\mathrm{act}} V_{\mathrm{act}}$ of the FedSONIA active
curvature subspace. -/
@[expose] def fedSoniaSubspaceBasis {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin d) (thinQRActiveIdx Y_tilde) ℝ :=
  thinQRQActive Y_tilde *
    ((isHermitian_fedSoniaCompressedHessian Y_tilde M).eigenvectorUnitary : Matrix _ _ ℝ)

/-- Definitional characterization of `fedSoniaSubspaceBasis`. -/
theorem fedSoniaSubspaceBasis_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    fedSoniaSubspaceBasis Y_tilde M =
      thinQRQActive Y_tilde *
        ((isHermitian_fedSoniaCompressedHessian Y_tilde M).eigenvectorUnitary : Matrix _ _ ℝ) :=
  rfl

/-- `fedSoniaSubspaceBasis` has orthonormal columns:
`(fedSoniaSubspaceBasis Y_tilde M)ᵀ * fedSoniaSubspaceBasis Y_tilde M = 1`. -/
theorem fedSoniaSubspaceBasis_transpose_mul {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (fedSoniaSubspaceBasis Y_tilde M)ᵀ * fedSoniaSubspaceBasis Y_tilde M = 1 := by
  let hK := isHermitian_fedSoniaCompressedHessian Y_tilde M
  let V_act : Matrix (thinQRActiveIdx Y_tilde) (thinQRActiveIdx Y_tilde) ℝ :=
    hK.eigenvectorUnitary
  have hV_orth : V_actᵀ * V_act = 1 := by
    simpa only [V_act, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hK.eigenvectorUnitary
  rw [fedSoniaSubspaceBasis_def]
  calc (thinQRQActive Y_tilde * V_act)ᵀ * (thinQRQActive Y_tilde * V_act)
      = V_actᵀ * ((thinQRQActive Y_tilde)ᵀ * thinQRQActive Y_tilde) * V_act := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [thinQR_QActive_transpose_mul Y_tilde, Matrix.mul_one, hV_orth]

/-- Full-space FedSONIA preconditioning operator
$\mathcal{A} = \widetilde{V} (|\Lambda|_\omega^\Omega)^{-1} \widetilde{V}^T +
\rho (I - \widetilde{V} \widetilde{V}^T)$. -/
@[expose] def fedSoniaOperator {d m : ℕ} (ω Ω ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let V_tilde := fedSoniaSubspaceBasis Y_tilde M
  let lam_act := (isHermitian_fedSoniaCompressedHessian Y_tilde M).eigenvalues
  V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s)) * V_tildeᵀ +
    ρ • (1 - V_tilde * V_tildeᵀ)

/-- Definitional characterization of `fedSoniaOperator`. -/
theorem fedSoniaOperator_def {d m : ℕ} (ω Ω ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    fedSoniaOperator ω Ω ρ Y_tilde M =
      let V_tilde := fedSoniaSubspaceBasis Y_tilde M
      let lam_act := (isHermitian_fedSoniaCompressedHessian Y_tilde M).eigenvalues
      V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s)) * V_tildeᵀ +
        ρ • (1 - V_tilde * V_tildeᵀ) := rfl

/-- `fedSoniaOperator` is Hermitian. -/
theorem isHermitian_fedSoniaOperator {d m : ℕ} (ω Ω ρ : ℝ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (fedSoniaOperator ω Ω ρ Y_tilde M).IsHermitian := by
  rw [isHermitian_real_iff_transpose, fedSoniaOperator_def]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Orthogonal projection $g_\parallel = \widetilde{V}\widetilde{V}^T g$ of `g` onto the FedSONIA
curvature subspace. -/
@[expose] def fedSoniaGradProj {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let V_tilde := fedSoniaSubspaceBasis Y_tilde M
  (V_tilde * V_tildeᵀ).toEuclideanLin g

/-- Definitional characterization of `fedSoniaGradProj`. -/
theorem fedSoniaGradProj_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fedSoniaGradProj Y_tilde M g =
      (fedSoniaSubspaceBasis Y_tilde M * (fedSoniaSubspaceBasis Y_tilde M)ᵀ).toEuclideanLin g :=
  rfl

/-- Orthogonal complement component $g_\perp = (I - \widetilde{V}\widetilde{V}^T) g$ of `g`. -/
@[expose] def fedSoniaGradOrth {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let V_tilde := fedSoniaSubspaceBasis Y_tilde M
  (1 - V_tilde * V_tildeᵀ).toEuclideanLin g

/-- Definitional characterization of `fedSoniaGradOrth`. -/
theorem fedSoniaGradOrth_def {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fedSoniaGradOrth Y_tilde M g =
      (1 - fedSoniaSubspaceBasis Y_tilde M * (fedSoniaSubspaceBasis Y_tilde M)ᵀ).toEuclideanLin g :=
  rfl

/-- Orthogonal gradient decomposition
`fedSoniaGradProj Y_tilde M g + fedSoniaGradOrth Y_tilde M g = g`. -/
theorem fedSoniaGradProj_add_orth {d m : ℕ} (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fedSoniaGradProj Y_tilde M g + fedSoniaGradOrth Y_tilde M g = g := by
  ext i
  simp [fedSoniaGradProj_def, fedSoniaGradOrth_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- FedSONIA search direction
$p = -(|B^{\mathrm{SONIA}}|_\omega^\Omega)^{-1} g_\parallel - \rho g_\perp$. -/
@[expose] def fedSoniaDirection {d m : ℕ} (ω Ω ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(truncInvHessian ω Ω (fedSoniaHessian Y_tilde M)).toEuclideanLin
      (fedSoniaGradProj Y_tilde M g) -
    ρ • fedSoniaGradOrth Y_tilde M g

/-- Definitional characterization of `fedSoniaDirection`. -/
theorem fedSoniaDirection_def {d m : ℕ} (ω Ω ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fedSoniaDirection ω Ω ρ Y_tilde M g =
      -(truncInvHessian ω Ω (fedSoniaHessian Y_tilde M)).toEuclideanLin
          (fedSoniaGradProj Y_tilde M g) -
        ρ • fedSoniaGradOrth Y_tilde M g := rfl

/-! ### Section 4: Search Direction Equivalence and Loewner Eigenvalue Bounds -/

/-- Search direction identity for truncated inverse Hessian approximation:
$p = -\mathcal{A} g$. -/
theorem algApproxTruncDirection_eq {d : ℕ} (ω Ω : ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    algApproxTruncDirection ω Ω B g = -(algApproxTruncOperator ω Ω B).toEuclideanLin g :=
  algApproxTruncDirection_def ω Ω B g

/-- Search direction identity for FedSONIA:
$-(|B^{\mathrm{SONIA}}|_\omega^\Omega)^{-1} g_\parallel - \rho g_\perp =
-\mathcal{A}^{\mathrm{SONIA}} g$. -/
theorem fedSoniaDirection_eq {d m : ℕ} (ω Ω ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fedSoniaDirection ω Ω ρ Y_tilde M g = -(fedSoniaOperator ω Ω ρ Y_tilde M).toEuclideanLin g := by
  let Q_act := thinQRQActive Y_tilde
  let R_act := thinQRRActive Y_tilde
  let K_raw := R_act * M.hermitianPseudoInverse * R_actᵀ
  let hK := isHermitian_fedSoniaCompressedHessian Y_tilde M
  let V_act : Matrix (thinQRActiveIdx Y_tilde) (thinQRActiveIdx Y_tilde) ℝ :=
    hK.eigenvectorUnitary
  let lam_act := hK.eigenvalues
  let V_tilde := fedSoniaSubspaceBasis Y_tilde M
  have hK_raw_herm : K_raw.IsHermitian := by
    have hM := Matrix.isHermitian_hermitianPseudoInverse M
    rw [isHermitian_real_iff_transpose] at hM ⊢
    simp [K_raw, Matrix.transpose_mul, hM, Matrix.mul_assoc]
  have hK_eq : fedSoniaCompressedHessian Y_tilde M = K_raw :=
    symmPart_of_isHermitian hK_raw_herm
  have hV_orth1 : V_actᵀ * V_act = 1 := by
    simpa only [V_act, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hK_spec : K_raw = V_act * Matrix.diagonal lam_act * V_actᵀ := by
    rw [← hK_eq]
    have hspec := hK.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
    rw [hspec]
    rfl
  have hB_eq : fedSoniaHessian Y_tilde M = Q_act * K_raw * Q_actᵀ := by
    rw [fedSoniaHessian_def]
    conv_lhs => rw [← thinQR_active_mul_eq Y_tilde]
    simp only [Q_act, R_act, K_raw, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBV : fedSoniaHessian Y_tilde M * V_tilde = V_tilde * Matrix.diagonal lam_act := by
    have hVtilde : V_tilde = Q_act * V_act := fedSoniaSubspaceBasis_def Y_tilde M
    calc fedSoniaHessian Y_tilde M * V_tilde
        = (Q_act * K_raw * Q_actᵀ) * (Q_act * V_act) := by rw [hB_eq, hVtilde]
      _ = Q_act * K_raw * (Q_actᵀ * Q_act) * V_act := by simp only [Matrix.mul_assoc]
      _ = Q_act * (V_act * Matrix.diagonal lam_act * V_actᵀ) * V_act := by
          rw [thinQR_QActive_transpose_mul Y_tilde, Matrix.mul_one, hK_spec]
      _ = Q_act * V_act * Matrix.diagonal lam_act * (V_actᵀ * V_act) := by
          simp only [Matrix.mul_assoc]
      _ = V_tilde * Matrix.diagonal lam_act := by
          rw [hV_orth1, Matrix.mul_one, ← hVtilde]
  have hD_herm : (Matrix.diagonal lam_act).IsHermitian := by
    rw [isHermitian_real_iff_transpose]; simp
  have hcfc_intertwine :
      truncInvHessian ω Ω (fedSoniaHessian Y_tilde M) * V_tilde =
        V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s)) := by
    rw [truncInvHessian_of_isHermitian ω Ω (isHermitian_fedSoniaHessian Y_tilde M),
      (isHermitian_fedSoniaHessian Y_tilde M).cfc_mul_eq_mul_cfc hD_herm hBV
        (truncInvScalar ω Ω),
      cfc_diagonal_eq]
  have hproj_mul :
      truncInvHessian ω Ω (fedSoniaHessian Y_tilde M) * (V_tilde * V_tildeᵀ) =
        V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s)) * V_tildeᵀ := by
    rw [← Matrix.mul_assoc, hcfc_intertwine]
  rw [fedSoniaDirection_def, fedSoniaGradProj_def, fedSoniaGradOrth_def, fedSoniaOperator_def]
  change -(truncInvHessian ω Ω (fedSoniaHessian Y_tilde M)).toEuclideanLin
      ((V_tilde * V_tildeᵀ).toEuclideanLin g) -
    ρ • (1 - V_tilde * V_tildeᵀ).toEuclideanLin g =
    -(V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s)) * V_tildeᵀ +
      ρ • (1 - V_tilde * V_tildeᵀ)).toEuclideanLin g
  have hcomp :
      (truncInvHessian ω Ω (fedSoniaHessian Y_tilde M)).toEuclideanLin
          ((V_tilde * V_tildeᵀ).toEuclideanLin g) =
        (truncInvHessian ω Ω (fedSoniaHessian Y_tilde M) *
          (V_tilde * V_tildeᵀ)).toEuclideanLin g := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hproj_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    sub_eq_add_neg, neg_add]

/-- Loewner eigenvalue bounds `Ω⁻¹ • 1 ≤ algApproxTruncOperator ω Ω B ≤ ω⁻¹ • 1` for
`0 < ω ≤ Ω`. -/
theorem algApproxTruncOperator_loewner_bounds {d : ℕ} {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    Ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ algApproxTruncOperator ω Ω B ∧
      algApproxTruncOperator ω Ω B ≤ ω⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  truncInvHessian_loewner_bounds hω hωΩ B

/-- Loewner eigenvalue bounds
`min Ω⁻¹ ρ • 1 ≤ fedSoniaOperator ω Ω ρ Y_tilde M ≤ max ω⁻¹ ρ • 1` for `0 < ω ≤ Ω`. -/
theorem fedSoniaOperator_loewner_bounds {d m : ℕ} {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (ρ : ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    min Ω⁻¹ ρ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ fedSoniaOperator ω Ω ρ Y_tilde M ∧
      fedSoniaOperator ω Ω ρ Y_tilde M ≤ max ω⁻¹ ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let V_tilde := fedSoniaSubspaceBasis Y_tilde M
  let lam_act := (isHermitian_fedSoniaCompressedHessian Y_tilde M).eigenvalues
  let D := Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s))
  let P : Matrix (Fin d) (Fin d) ℝ := 1 - V_tilde * V_tildeᵀ
  have hV : V_tildeᵀ * V_tilde = 1 := fedSoniaSubspaceBasis_transpose_mul Y_tilde M
  have hP : P.PosSemidef := posSemidef_one_sub_mul_transpose hV
  have hsplit : ∀ c : ℝ,
      c • (1 : Matrix (Fin d) (Fin d) ℝ) =
        V_tilde * Matrix.diagonal (fun _ ↦ c) * V_tildeᵀ + c • P := fun c ↦ by
    have hdiag_c : Matrix.diagonal (fun _ : thinQRActiveIdx Y_tilde ↦ c) = c • 1 := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← smul_add]
    simp only [P, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, fedSoniaOperator_def]
    change (V_tilde * D * V_tildeᵀ + ρ • P -
      min Ω⁻¹ ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef
    rw [hsplit (min Ω⁻¹ ρ)]
    have heq :
        V_tilde * D * V_tildeᵀ + ρ • P -
            (V_tilde * Matrix.diagonal (fun _ ↦ min Ω⁻¹ ρ) * V_tildeᵀ + min Ω⁻¹ ρ • P) =
          V_tilde * Matrix.diagonal (fun s ↦ truncInvScalar ω Ω (lam_act s) - min Ω⁻¹ ρ) *
              V_tildeᵀ +
            (ρ - min Ω⁻¹ ρ) • P := by
      rw [← sub_add_sub_comm, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub, ← sub_smul]
    rw [heq]
    refine (posSemidef_mul_diagonal_mul_transpose V_tilde fun s ↦ ?_).add
      (hP.smul (sub_nonneg.mpr (min_le_right Ω⁻¹ ρ)))
    exact sub_nonneg.mpr ((min_le_left Ω⁻¹ ρ).trans (inv_le_truncInvScalar hω hωΩ (lam_act s)))
  · rw [Matrix.le_iff, fedSoniaOperator_def]
    change (max ω⁻¹ ρ • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (V_tilde * D * V_tildeᵀ + ρ • P)).PosSemidef
    rw [hsplit (max ω⁻¹ ρ)]
    have heq :
        (V_tilde * Matrix.diagonal (fun _ ↦ max ω⁻¹ ρ) * V_tildeᵀ + max ω⁻¹ ρ • P) -
            (V_tilde * D * V_tildeᵀ + ρ • P) =
          V_tilde * Matrix.diagonal (fun s ↦ max ω⁻¹ ρ - truncInvScalar ω Ω (lam_act s)) *
              V_tildeᵀ +
            (max ω⁻¹ ρ - ρ) • P := by
      rw [← sub_add_sub_comm, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub, ← sub_smul]
    rw [heq]
    refine (posSemidef_mul_diagonal_mul_transpose V_tilde fun s ↦ ?_).add
      (hP.smul (sub_nonneg.mpr (le_max_right ω⁻¹ ρ)))
    exact sub_nonneg.mpr ((truncInvScalar_le_inv hω hωΩ (lam_act s)).trans (le_max_left ω⁻¹ ρ))

/-- Positive definiteness of `fedSoniaOperator` when `0 < ω ≤ Ω` and `0 < ρ`. -/
theorem fedSoniaOperator_posDef {d m : ℕ} {ω Ω ρ : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) (hρ : 0 < ρ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (fedSoniaOperator ω Ω ρ Y_tilde M).PosDef :=
  Matrix.posDef_of_smul_one_le (lt_min (inv_pos.mpr (hω.trans_le hωΩ)) hρ)
    (fedSoniaOperator_loewner_bounds hω hωΩ ρ Y_tilde M).1

/-- Uniform Loewner eigenvalue bounds `0 < μ₁ ≤ μ₂` (`μ₁ I ⪯ A_k ⪯ μ₂ I` for all `k`) for any
sequence of FLECS-CGD operators generated by Algorithm 4 (`algApproxTruncOperator`) or Algorithm 5
(`fedSoniaOperator`). -/
theorem exists_loewner_bounds_flecs_operators {d m : ℕ} {ω Ω ρ_min ρ_max : ℝ}
    (hω : 0 < ω) (hωΩ : ω ≤ Ω) (hρ_min : 0 < ρ_min)
    (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ k : ℕ, ρ_min ≤ ρ k ∧ ρ k ≤ ρ_max)
    (Y_tilde : ℕ → Matrix (Fin d) (Fin m) ℝ)
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ k : ℕ, A k = algApproxTruncOperator ω Ω (B k) ∨
      A k = fedSoniaOperator ω Ω (ρ k) (Y_tilde k) (M k)) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧
      ∀ k : ℕ, μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A k ∧
        A k ≤ μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hΩ_pos : 0 < Ω := hω.trans_le hωΩ
  refine ⟨min Ω⁻¹ ρ_min, max ω⁻¹ ρ_max, lt_min (inv_pos.mpr hΩ_pos) hρ_min, ?_, fun k ↦ ?_⟩
  · exact (min_le_left _ _).trans ((inv_anti₀ hω hωΩ).trans (le_max_left _ _))
  · rcases hA k with hAk | hAk
    · rw [hAk]
      obtain ⟨hlo, hhi⟩ := algApproxTruncOperator_loewner_bounds hω hωΩ (B k)
      exact ⟨(smul_one_le_smul_one (min_le_left _ _)).trans hlo,
        hhi.trans (smul_one_le_smul_one (le_max_left _ _))⟩
    · rw [hAk]
      obtain ⟨hlo, hhi⟩ := fedSoniaOperator_loewner_bounds hω hωΩ (ρ k) (Y_tilde k) (M k)
      exact ⟨(smul_one_le_smul_one (min_le_min_left Ω⁻¹ (hρ k).1)).trans hlo,
        hhi.trans (smul_one_le_smul_one (max_le_max_left ω⁻¹ (hρ k).2))⟩

/-- Euclidean operator-norm bound `‖A v‖ ≤ μ₂ * ‖v‖` for `A` satisfying
`μ₁ • 1 ≤ A ≤ μ₂ • 1` with `0 ≤ μ₁ ≤ μ₂`. -/
theorem norm_toEuclideanLin_le_of_le_smul_one {d : ℕ} {μ₁ μ₂ : ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hlo : μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hhi : A ≤ μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin v‖ ≤ μ₂ * ‖v‖ := by
  have hμ₂ : 0 ≤ μ₂ := hμ₁.trans hμ₁₂
  have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A := by
    calc (0 : Matrix (Fin d) (Fin d) ℝ) = (0 : ℝ) • 1 := (zero_smul ℝ _).symm
      _ ≤ μ₁ • 1 := smul_one_le_smul_one hμ₁
      _ ≤ A := hlo
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hμ₂ (norm_nonneg v))).mp ?_
  calc ‖A.toEuclideanLin v‖ ^ 2 ≤ μ₂ ^ 2 * ‖v‖ ^ 2 :=
        norm_toEuclideanLin_sq_le_of_nonneg_of_le_smul_one hμ₂ h0 hhi v
    _ = (μ₂ * ‖v‖) ^ 2 := by ring

end Papers.arxiv_2210_09626
