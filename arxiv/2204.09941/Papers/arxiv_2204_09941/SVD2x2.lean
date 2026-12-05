module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotada Okawa, Kotaro Fujisawa, Yu
   Yamamoto, Nobutoshi Yasutake, Misa Ogata, Shoichi Yamada, "Singularity-Avoiding
   Multi-Dimensional Root-Finder", arXiv:2204.09941v1, https://arxiv.org/abs/2204.09941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Two-Dimensional Eigendecomposition and Singular Value Decomposition

Formalizes the $2 \times 2$ real matrix eigendecomposition and singular value decomposition (SVD)
preliminaries from Section 2.1 and Section 2.2 of Okawa et al., *Singularity-Avoiding
Multi-Dimensional Root-Finder* (`arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`), built
on the shared canonical SVD carrier `Matrix.FullSVD 2 2`
(`PaperLib.Analysis.Matrix.CompactSVD`):

- **Characteristic polynomial and eigenvalues**: explicit quadratic formula for the eigenvalues
  $\lambda_{\pm} = \frac{1}{2}(\alpha \pm \sqrt{\alpha^2 - 4\beta})$ with $\alpha = \mathrm{tr}\,A$
  and $\beta = \det A$, together with the symmetric singular rank-one representation
  $J = \lambda_+ \vw_+ \vw_+^T$ and sharp non-symmetric/negative-trace edge notes.
- **Singular values and orthogonal SVD**: the singular value relations $J\vv = \sigma\vu$,
  $J^T\vu = \sigma\vv$, $J^TJ\vv = \sigma^2\vv$, $JJ^T\vu = \sigma^2\vu$, closed-form expressions
  for $\sigma_+^2$ and $\sigma_-^2$, real orthogonal SVD factorizations $J = U \Sigma V^T$ via
  `Matrix.FullSVD 2 2`, and an explicit constructive selector (`orientedFullSVD2x2`) including
  continuity at any matrix with $\sigma_+ > \sigma_- > 0$.
- **Singular Jacobian lemmas**: proof that $\det J = 0$ forces the smaller singular value
  $\sigma_- = 0$ and reduces any `Matrix.FullSVD 2 2` to the rank-one outer product
  $J = \sigma_+ \vu_+ \vv_+^T$, as well as coincidence of singular values with eigenvalue moduli for
  symmetric matrices.

## Main declarations

- `Papers.«arxiv-2204.09941».eigenvaluePlus`, `Papers.«arxiv-2204.09941».eigenvalueMinus`,
  `Papers.«arxiv-2204.09941».charpoly_fin_two_eq`,
  `Papers.«arxiv-2204.09941».symm_rank_one_of_det_eq_zero`.
- `Papers.«arxiv-2204.09941».sigmaPlus`, `Papers.«arxiv-2204.09941».sigmaMinus`,
  `Papers.«arxiv-2204.09941».orientedFullSVD2x2`,
  `Papers.«arxiv-2204.09941».isFullSVD_orientedFullSVD2x2`,
  `Papers.«arxiv-2204.09941».exists_continuousAt_fullSVD2x2`.
- `Papers.«arxiv-2204.09941».sigmaMinus_eq_zero_of_det_eq_zero`,
  `Papers.«arxiv-2204.09941».sigmaMinus_eq_zero_iff_det_eq_zero`,
  `Papers.«arxiv-2204.09941».eq_sigmaPlus_smul_vecMulVec_of_det_eq_zero`,
  `Papers.«arxiv-2204.09941».exists_outer_product_of_det_eq_zero`.

## Source correspondence

- `draft_W4SV_v5.tex`, Section 2.1 (`\label{sec:eigendecomp}`):
  - Eq. (4) (`\label{eq:lambdapm}`): `eigenvaluePlus`, `eigenvalueMinus`, `charpoly_fin_two_eq`,
    `isRoot_charpoly_eigenvaluePlus`, `isRoot_charpoly_eigenvalueMinus`.
  - Eqs. (5)–(6): `eigenvaluePlus_of_det_eq_zero_of_nonneg`,
    `eigenvalueMinus_of_det_eq_zero_of_nonneg`, `symm_rank_one_of_det_eq_zero`.
- `draft_W4SV_v5.tex`, Section 2.2 (`\label{sec:SVD}`):
  - Eqs. (7)–(10): `mulVec_transpose_mul_self_of_svd_rel`,
    `mulVec_mul_transpose_self_of_svd_rel`, `fullSVD_mulVec_col_V`,
    `fullSVD_transpose_mulVec_col_U`, `sigmaPlus_sq_eq`, `sigmaMinus_sq_eq`,
    `sigmaPlus_mul_sigmaMinus_eq_abs_det`.
  - Lemma 1 (lines 292–303): `sigmaMinus_eq_zero_of_det_eq_zero`,
    `exists_singularValues_eq_zero_of_det_eq_zero`, `sigmaMinus_eq_zero_iff_det_eq_zero`.
  - Eq. (11) (`\label{eq:Jsinglar}`): `Matrix.exists_fullSVD`, `Matrix.canonicalFullSVD`,
    `orientedFullSVD2x2`, `isFullSVD_orientedFullSVD2x2`.
  - Lemma 2 (lines 325–335): `eq_sigmaPlus_smul_vecMulVec_of_det_eq_zero`,
    `exists_outer_product_of_det_eq_zero`.
  - Symmetric coincidence (lines 336–339): `sigmaPlus_sigmaMinus_of_isSymm`.

## Formalization notes

None (Section 2.1 Eq. (5) is expository prose motivating Section 2.2's shift to SVD; its
rank-one identity `J = λ₊ w₊ w₊ᵀ` holds for symmetric `J` with `tr J ≥ 0`, as noted cleanly in
`symm_rank_one_of_det_eq_zero`).
-/

public section

namespace Papers.arxiv_2204_09941

open scoped Matrix

/-! ### 1. 2×2 Characteristic Polynomial and Eigenvalues -/

section Eigen2x2

/-- Larger quadratic eigenvalue root `(tr A + √((tr A)^2 - 4 det A)) / 2` of a `2 × 2` real
matrix `A` (real when the discriminant is nonnegative). -/
@[expose] noncomputable def eigenvaluePlus (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2

/-- Smaller quadratic eigenvalue root `(tr A - √((tr A)^2 - 4 det A)) / 2` of a `2 × 2` real
matrix `A` (real when the discriminant is nonnegative). -/
@[expose] noncomputable def eigenvalueMinus (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace - √(A.trace ^ 2 - 4 * A.det)) / 2

/-- Definitional unfolding of `eigenvaluePlus`. -/
lemma eigenvaluePlus_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenvaluePlus A = (A.trace + √(A.trace ^ 2 - 4 * A.det)) / 2 := rfl

/-- Definitional unfolding of `eigenvalueMinus`. -/
lemma eigenvalueMinus_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenvalueMinus A = (A.trace - √(A.trace ^ 2 - 4 * A.det)) / 2 := rfl

/-- Explicit `2 × 2` characteristic polynomial `X^2 - (tr A) X + det A` over a commutative ring. -/
theorem charpoly_fin_two_eq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [map_add, map_sub, map_mul]
  ring

/-- When `A.trace ^ 2 - 4 * A.det ≥ 0`, `eigenvaluePlus A` is a root of `A.charpoly`. -/
theorem isRoot_charpoly_eigenvaluePlus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det) :
    A.charpoly.IsRoot (eigenvaluePlus A) := by
  rw [Polynomial.IsRoot.def, charpoly_fin_two_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, eigenvaluePlus_def]
  have hsq : √(A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det := Real.sq_sqrt hdisc
  linarith [hsq]

/-- When `A.trace ^ 2 - 4 * A.det ≥ 0`, `eigenvalueMinus A` is a root of `A.charpoly`. -/
theorem isRoot_charpoly_eigenvalueMinus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det) :
    A.charpoly.IsRoot (eigenvalueMinus A) := by
  rw [Polynomial.IsRoot.def, charpoly_fin_two_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, eigenvalueMinus_def]
  have hsq : √(A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det := Real.sq_sqrt hdisc
  linarith [hsq]

/-- Over `ℂ`, any `z` with `z ^ 2 - (tr A : ℂ) * z + (det A : ℂ) = 0` is a complex eigenvalue
root of `A.charpoly`. -/
theorem aeval_charpoly_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔
      z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
  rw [charpoly_fin_two_eq]
  simp

/-- When `A.det = 0` and `0 ≤ A.trace`, `eigenvaluePlus A = A.trace`. -/
theorem eigenvaluePlus_of_det_eq_zero_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 0) (htr : 0 ≤ A.trace) : eigenvaluePlus A = A.trace := by
  rw [eigenvaluePlus_def, hdet, mul_zero, sub_zero, Real.sqrt_sq htr]
  ring

/-- When `A.det = 0` and `0 ≤ A.trace`, `eigenvalueMinus A = 0`. -/
theorem eigenvalueMinus_of_det_eq_zero_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 0) (htr : 0 ≤ A.trace) : eigenvalueMinus A = 0 := by
  rw [eigenvalueMinus_def, hdet, mul_zero, sub_zero, Real.sqrt_sq htr]
  ring

/-- For any symmetric singular `2 × 2` real matrix `J` (`Jᵀ = J` and `J.det = 0`), there exists a
unit vector `w : Fin 2 → ℝ` (an eigenvector for `J.trace`) such that `J = J.trace • vecMulVec w w`
and `J *ᵥ w = J.trace • w`. -/
theorem symm_rank_one_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : Jᵀ = J) (hdet : J.det = 0) :
    ∃ w : Fin 2 → ℝ, w ⬝ᵥ w = 1 ∧ J *ᵥ w = J.trace • w ∧
      J = J.trace • Matrix.vecMulVec w w := by
  have h10 : J 1 0 = J 0 1 := by
    have := congrFun (congrFun hJ 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.det_fin_two, h10] at hdet
  have h01_sq : J 0 1 ^ 2 = J 0 0 * J 1 1 := by linarith
  by_cases htr : J.trace = 0
  · have hsum : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
    have h11 : J 1 1 = -J 0 0 := by linarith
    rw [h11] at h01_sq
    have h00_sq : J 0 0 ^ 2 + J 0 1 ^ 2 = 0 := by linarith
    have h00 : J 0 0 = 0 := by nlinarith [sq_nonneg (J 0 0), sq_nonneg (J 0 1)]
    have h01 : J 0 1 = 0 := by nlinarith [sq_nonneg (J 0 0), sq_nonneg (J 0 1)]
    have h11' : J 1 1 = 0 := by linarith
    refine ⟨![1, 0], by simp [dotProduct], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h00, h01, h10, htr]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11', htr]
  · have h00_abs : J 0 0 / J.trace ≥ 0 := by
      have hmul : J 0 0 * J.trace = J 0 0 ^ 2 + J 0 1 ^ 2 := by
        rw [Matrix.trace_fin_two]; linarith
      have hnn : 0 ≤ J 0 0 * J.trace := by rw [hmul]; positivity
      have hpos : 0 < J.trace ^ 2 := sq_pos_of_ne_zero htr
      rw [div_eq_mul_inv, show J 0 0 * J.trace⁻¹ = (J 0 0 * J.trace) * (J.trace ^ 2)⁻¹ by
        field_simp]
      exact mul_nonneg hnn (inv_nonneg.mpr hpos.le)
    have h11_abs : J 1 1 / J.trace ≥ 0 := by
      have hmul : J 1 1 * J.trace = J 1 1 ^ 2 + J 0 1 ^ 2 := by
        rw [Matrix.trace_fin_two]; linarith
      have hnn : 0 ≤ J 1 1 * J.trace := by rw [hmul]; positivity
      have hpos : 0 < J.trace ^ 2 := sq_pos_of_ne_zero htr
      rw [div_eq_mul_inv, show J 1 1 * J.trace⁻¹ = (J 1 1 * J.trace) * (J.trace ^ 2)⁻¹ by
        field_simp]
      exact mul_nonneg hnn (inv_nonneg.mpr hpos.le)
    let r0 := √(J 0 0 / J.trace)
    let r1 := √(J 1 1 / J.trace)
    let s : ℝ := if 0 ≤ J 0 1 / J.trace then 1 else -1
    let w : Fin 2 → ℝ := ![r0, s * r1]
    have hr0 : r0 ^ 2 = J 0 0 / J.trace := Real.sq_sqrt h00_abs
    have hr1 : r1 ^ 2 = J 1 1 / J.trace := Real.sq_sqrt h11_abs
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hcross : r0 * (s * r1) = J 0 1 / J.trace := by
      have hprod_sq : (r0 * (s * r1)) ^ 2 = (J 0 1 / J.trace) ^ 2 := by
        calc (r0 * (s * r1)) ^ 2 = r0 ^ 2 * s ^ 2 * r1 ^ 2 := by ring
          _ = (J 0 0 / J.trace) * 1 * (J 1 1 / J.trace) := by rw [hr0, hs2, hr1]
          _ = (J 0 0 * J 1 1) / J.trace ^ 2 := by ring
          _ = (J 0 1 / J.trace) ^ 2 := by rw [← h01_sq]; ring
      have hsign : 0 ≤ s * (J 0 1 / J.trace) := by
        dsimp [s]
        split_ifs with h
        · linarith
        · push Not at h; linarith
      have hr0_nn : 0 ≤ r0 := Real.sqrt_nonneg _
      have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
      have hw_sign : 0 ≤ s * (r0 * (s * r1)) := by
        calc s * (r0 * (s * r1)) = s ^ 2 * (r0 * r1) := by ring
          _ = r0 * r1 := by rw [hs2, one_mul]
          _ ≥ 0 := mul_nonneg hr0_nn hr1_nn
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with h | h
      · exact h
      · have hprod_val : s * (r0 * (s * r1)) = -(s * (J 0 1 / J.trace)) := by
          rw [h]; ring
        have hzero_s : s * (J 0 1 / J.trace) = 0 := by linarith
        have hzero : J 0 1 / J.trace = 0 := by
          have hs_ne : s ≠ 0 := by
            intro hs0
            have : (0 : ℝ) ^ 2 = 1 := hs0 ▸ hs2
            norm_num at this
          exact (mul_eq_zero.mp hzero_s).resolve_left hs_ne
        rw [h, hzero, neg_zero]
    have hw_dot : w ⬝ᵥ w = 1 := by
      simp only [w, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc r0 * r0 + (s * r1) * (s * r1)
          = r0 ^ 2 + s ^ 2 * r1 ^ 2 := by ring
        _ = J 0 0 / J.trace + 1 * (J 1 1 / J.trace) := by rw [hr0, hs2, hr1]
        _ = (J 0 0 + J 1 1) / J.trace := by ring
        _ = 1 := by rw [← Matrix.trace_fin_two J, div_self htr]
    have hmat : J = J.trace • Matrix.vecMulVec w w := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [w, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      · calc J 0 0 = J.trace * (J 0 0 / J.trace) := by field_simp [htr]
          _ = J.trace * (r0 * r0) := by rw [← sq, hr0]
      · calc J 0 1 = J.trace * (J 0 1 / J.trace) := by field_simp [htr]
          _ = J.trace * (r0 * (s * r1)) := by rw [hcross]
      · calc J 1 0 = J.trace * (J 0 1 / J.trace) := by rw [h10]; field_simp [htr]
          _ = J.trace * (s * r1 * r0) := by rw [← hcross]; ring
      · calc J 1 1 = J.trace * (J 1 1 / J.trace) := by field_simp [htr]
          _ = J.trace * ((s * r1) * (s * r1)) := by
            rw [show (s * r1) * (s * r1) = s ^ 2 * r1 ^ 2 by ring, hs2, hr1, one_mul]
    refine ⟨w, hw_dot, ?_, hmat⟩
    conv_lhs => rw [hmat]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fin.sum_univ_two, Pi.smul_apply]
    have hd : w 0 * w 0 + w 1 * w 1 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hw_dot
    fin_cases i <;> linear_combination (J.trace * w _) * hd

end Eigen2x2

/-! ### 2. Singular Values and Canonical `Matrix.FullSVD 2 2` API -/

section FullSVD2x2Defs

/-- Larger singular value `σ₊(J)` of a `2 × 2` real matrix `J`. -/
@[expose] noncomputable def sigmaPlus (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.toEuclideanLin J).singularValues 0

/-- Smaller singular value `σ₋(J)` of a `2 × 2` real matrix `J`. -/
@[expose] noncomputable def sigmaMinus (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.toEuclideanLin J).singularValues 1

/-- Definitional equality for `sigmaPlus`. -/
lemma sigmaPlus_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaPlus J = (Matrix.toEuclideanLin J).singularValues 0 := rfl

/-- Definitional equality for `sigmaMinus`. -/
lemma sigmaMinus_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaMinus J = (Matrix.toEuclideanLin J).singularValues 1 := rfl

/-- Nonnegativity of `sigmaPlus`. -/
theorem sigmaPlus_nonneg (J : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ sigmaPlus J :=
  (Matrix.toEuclideanLin J).singularValues_nonneg 0

/-- Nonnegativity of `sigmaMinus`. -/
theorem sigmaMinus_nonneg (J : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ sigmaMinus J :=
  (Matrix.toEuclideanLin J).singularValues_nonneg 1

/-- Ordering `sigmaMinus J ≤ sigmaPlus J`. -/
theorem sigmaMinus_le_sigmaPlus (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaMinus J ≤ sigmaPlus J :=
  (Matrix.toEuclideanLin J).singularValues_antitone (by decide : (0 : ℕ) ≤ 1)

/-- Singular vector relations `J *ᵥ v = σ • u` and `Jᵀ *ᵥ u = σ • v` imply
`(Jᵀ * J) *ᵥ v = σ ^ 2 • v`. -/
theorem mulVec_transpose_mul_self_of_svd_rel {J : Matrix (Fin 2) (Fin 2) ℝ}
    {u v : Fin 2 → ℝ} {σ : ℝ} (h1 : J *ᵥ v = σ • u) (h2 : Jᵀ *ᵥ u = σ • v) :
    (Jᵀ * J) *ᵥ v = (σ ^ 2) • v := by
  rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul, sq]

/-- Singular vector relations `J *ᵥ v = σ • u` and `Jᵀ *ᵥ u = σ • v` imply
`(J * Jᵀ) *ᵥ u = σ ^ 2 • u`. -/
theorem mulVec_mul_transpose_self_of_svd_rel {J : Matrix (Fin 2) (Fin 2) ℝ}
    {u v : Fin 2 → ℝ} {σ : ℝ} (h1 : J *ᵥ v = σ • u) (h2 : Jᵀ *ᵥ u = σ • v) :
    (J * Jᵀ) *ᵥ u = (σ ^ 2) • u := by
  rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul, sq]

/-- In dimension `2 × 2`, `D.sigmaMatrix` equals
`Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)]`. -/
theorem fullSVD_sigmaMatrix_fin_two (D : Matrix.FullSVD 2 2) :
    D.sigmaMatrix = Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.sigmaMatrix_apply]

/-- For any `D : Matrix.FullSVD 2 2` with `D.IsFullSVD J`, `D.s (0 : Fin 2) = sigmaPlus J`. -/
theorem fullSVD_s_zero_eq {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.s (0 : Fin 2) = sigmaPlus J :=
  hD.singularValues_eq (0 : Fin 2)

/-- For any `D : Matrix.FullSVD 2 2` with `D.IsFullSVD J`, `D.s (1 : Fin 2) = sigmaMinus J`. -/
theorem fullSVD_s_one_eq {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.s (1 : Fin 2) = sigmaMinus J :=
  hD.singularValues_eq (1 : Fin 2)

/-- Orthogonal relation `D.Uᵀ * D.U = 1` for a full SVD of `J`. -/
theorem fullSVD_U_transpose_mul_self {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.Uᵀ * D.U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hD.1

/-- Orthogonal relation `D.U * D.Uᵀ = 1` for a full SVD of `J`. -/
theorem fullSVD_U_mul_transpose_self {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.U * D.Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hD.1

/-- Orthogonal relation `D.Vᵀ * D.V = 1` for a full SVD of `J`. -/
theorem fullSVD_V_transpose_mul_self {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.Vᵀ * D.V = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hD.2.1

/-- Orthogonal relation `D.V * D.Vᵀ = 1` for a full SVD of `J`. -/
theorem fullSVD_V_mul_transpose_self {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.V * D.Vᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hD.2.1

/-- Orthogonal inverse identity `D.U⁻¹ = D.Uᵀ` for a full SVD of `J`. -/
theorem fullSVD_U_inv {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.U⁻¹ = D.Uᵀ :=
  Matrix.inv_eq_left_inv (fullSVD_U_transpose_mul_self hD)

/-- Orthogonal inverse identity `D.V⁻¹ = D.Vᵀ` for a full SVD of `J`. -/
theorem fullSVD_V_inv {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) : D.V⁻¹ = D.Vᵀ :=
  Matrix.inv_eq_left_inv (fullSVD_V_transpose_mul_self hD)

/-- Diagonalization `D.Uᵀ * J * D.V = Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)]`. -/
theorem fullSVD_U_transpose_mul_J_mul_V {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) :
    D.Uᵀ * J * D.V = Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] := by
  calc D.Uᵀ * J * D.V
      = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by
          conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    _ = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] := by
        rw [fullSVD_U_transpose_mul_self hD, fullSVD_V_transpose_mul_self hD, Matrix.one_mul,
          Matrix.mul_one, fullSVD_sigmaMatrix_fin_two]

/-- Right singular vector action `J *ᵥ D.V.col k = D.s k • D.U.col k`. -/
theorem fullSVD_mulVec_col_V {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) (k : Fin 2) :
    J *ᵥ D.V.col k = D.s k • D.U.col k := by
  have hVk : D.V.col k = fun j ↦ D.V j k := by ext j; simp [Matrix.col_apply]
  have hUk : D.U.col k = fun i ↦ D.U i k := by ext i; simp [Matrix.col_apply]
  rw [hVk, hUk]
  simpa [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s] using
    hD.toOrderedThinSVD.1.mulVec_col_V k

/-- Left singular vector transpose action `Jᵀ *ᵥ D.U.col k = D.s k • D.V.col k`. -/
theorem fullSVD_transpose_mulVec_col_U {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) (k : Fin 2) :
    Jᵀ *ᵥ D.U.col k = D.s k • D.V.col k := by
  have hVk : D.V.col k = fun j ↦ D.V j k := by ext j; simp [Matrix.col_apply]
  have hUk : D.U.col k = fun i ↦ D.U i k := by ext i; simp [Matrix.col_apply]
  rw [hUk, hVk]
  simpa [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s] using
    hD.toOrderedThinSVD.1.transpose_mulVec_col_U k

/-- Closed-form Gram trace and determinant identities:
`(Jᵀ * J).trace = D.s (0 : Fin 2) ^ 2 + D.s (1 : Fin 2) ^ 2` and
`J.det ^ 2 = D.s (0 : Fin 2) ^ 2 * D.s (1 : Fin 2) ^ 2`. -/
theorem gram_trace_det_of_fullSVD {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) :
    (Jᵀ * J).trace = D.s (0 : Fin 2) ^ 2 + D.s (1 : Fin 2) ^ 2 ∧
      J.det ^ 2 = D.s (0 : Fin 2) ^ 2 * D.s (1 : Fin 2) ^ 2 := by
  have htr : (Jᵀ * J).trace = D.s (0 : Fin 2) ^ 2 + D.s (1 : Fin 2) ^ 2 := by
    have hsum := hD.toOrderedThinSVD.1.sum_sq_eq_trace_transpose_mul_self
    rw [Matrix.FullSVD.toThin_s] at hsum
    rw [← hsum]
    exact Fin.sum_univ_two (fun k : Fin 2 ↦ D.s k ^ 2)
  have hdiag_sq :
      Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] *
        Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] =
      Matrix.diagonal ![D.s (0 : Fin 2) ^ 2, D.s (1 : Fin 2) ^ 2] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [sq]
  have hgram :
      Jᵀ * J = D.V * Matrix.diagonal ![D.s (0 : Fin 2) ^ 2, D.s (1 : Fin 2) ^ 2] * D.Vᵀ := by
    have hfac : J = D.U * Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] * D.Vᵀ := by
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two]
    calc Jᵀ * J
        = (D.V * Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] * D.Uᵀ) *
            (D.U * Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] * D.Vᵀ) := by
          conv_lhs => rw [hfac]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] * (D.Uᵀ * D.U) *
            Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)]) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal ![D.s (0 : Fin 2) ^ 2, D.s (1 : Fin 2) ^ 2] * D.Vᵀ := by
          rw [fullSVD_U_transpose_mul_self hD, Matrix.mul_one, hdiag_sq]
  have hdet_gram : (Jᵀ * J).det = J.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
  refine ⟨htr, ?_⟩
  rw [← hdet_gram, hgram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    fullSVD_V_mul_transpose_self hD, Matrix.det_one, one_mul, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp

/-- Helper giving the Gram trace, Gram determinant, and discriminant identity in terms of
`sigmaPlus J ^ 2` and `sigmaMinus J ^ 2`. -/
private lemma gram_trace_det_sigma (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (Jᵀ * J).trace = sigmaPlus J ^ 2 + sigmaMinus J ^ 2 ∧
      (Jᵀ * J).det = sigmaPlus J ^ 2 * sigmaMinus J ^ 2 ∧
      (Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det = (sigmaPlus J ^ 2 - sigmaMinus J ^ 2) ^ 2 := by
  have hD := Matrix.isFullSVD_canonicalFullSVD J
  obtain ⟨htr, hdet⟩ := gram_trace_det_of_fullSVD hD
  rw [fullSVD_s_zero_eq hD, fullSVD_s_one_eq hD] at htr hdet
  have hdet' : (Jᵀ * J).det = sigmaPlus J ^ 2 * sigmaMinus J ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact hdet
  refine ⟨htr, hdet', ?_⟩
  rw [htr, hdet']; ring

/-- Closed-form squared larger singular value `(σ₊(J))² = (α + √(α² - 4β)) / 2` where
`α = (Jᵀ * J).trace` and `β = (Jᵀ * J).det`. -/
theorem sigmaPlus_sq_eq (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaPlus J ^ 2 =
      ((Jᵀ * J).trace + √((Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det)) / 2 := by
  obtain ⟨htr', _, hsq⟩ := gram_trace_det_sigma J
  have hle : sigmaMinus J ^ 2 ≤ sigmaPlus J ^ 2 :=
    sq_le_sq' (by linarith [sigmaMinus_nonneg J, sigmaPlus_nonneg J]) (sigmaMinus_le_sigmaPlus J)
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hle), htr']
  ring

/-- Closed-form squared smaller singular value `(σ₋(J))² = (α - √(α² - 4β)) / 2` where
`α = (Jᵀ * J).trace` and `β = (Jᵀ * J).det`. -/
theorem sigmaMinus_sq_eq (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaMinus J ^ 2 =
      ((Jᵀ * J).trace - √((Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det)) / 2 := by
  obtain ⟨htr', _, hsq⟩ := gram_trace_det_sigma J
  have hle : sigmaMinus J ^ 2 ≤ sigmaPlus J ^ 2 :=
    sq_le_sq' (by linarith [sigmaMinus_nonneg J, sigmaPlus_nonneg J]) (sigmaMinus_le_sigmaPlus J)
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hle), htr']
  ring

/-- Product identity `σ₊(J) * σ₋(J) = |J.det|`. -/
theorem sigmaPlus_mul_sigmaMinus_eq_abs_det (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaPlus J * sigmaMinus J = |J.det| := by
  have hD := Matrix.isFullSVD_canonicalFullSVD J
  have hdet := (gram_trace_det_of_fullSVD hD).2
  rw [fullSVD_s_zero_eq hD, fullSVD_s_one_eq hD] at hdet
  have hsq : (sigmaPlus J * sigmaMinus J) ^ 2 = |J.det| ^ 2 := by
    rw [sq_abs, mul_pow, hdet]
  have hnn : 0 ≤ sigmaPlus J * sigmaMinus J :=
    mul_nonneg (sigmaPlus_nonneg J) (sigmaMinus_nonneg J)
  rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq (abs_nonneg _)]

/-- **Singular Jacobian yields zero smaller singular value**: if `J.det = 0`, then
`sigmaMinus J = 0`. -/
theorem sigmaMinus_eq_zero_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : J.det = 0) :
    sigmaMinus J = 0 := by
  have hgram_det : (Jᵀ * J).det = 0 := by rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_zero]
  have htr_nn : 0 ≤ (Jᵀ * J).trace := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hsq : sigmaMinus J ^ 2 = 0 := by
    rw [sigmaMinus_sq_eq, hgram_det, mul_zero, sub_zero, Real.sqrt_sq htr_nn]
    ring
  exact sq_eq_zero_iff.mp hsq

/-- Equivalent phrasing: if `J.det = 0`, at least one singular value of `J` vanishes. -/
theorem exists_singularValues_eq_zero_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det = 0) :
    ∃ i : Fin 2, (Matrix.toEuclideanLin J).singularValues i = 0 :=
  ⟨1, sigmaMinus_eq_zero_of_det_eq_zero hdet⟩

/-- Equivalence `sigmaMinus J = 0 ↔ J.det = 0` for `2 × 2` real matrices. -/
theorem sigmaMinus_eq_zero_iff_det_eq_zero (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaMinus J = 0 ↔ J.det = 0 := by
  constructor
  · intro h
    have hmul := sigmaPlus_mul_sigmaMinus_eq_abs_det J
    rw [h, mul_zero, eq_comm, abs_eq_zero] at hmul
    exact hmul
  · exact sigmaMinus_eq_zero_of_det_eq_zero

/-- Equivalence `sigmaPlus J = 0 ↔ J = 0` for `2 × 2` real matrices. -/
theorem sigmaPlus_eq_zero_iff_eq_zero (J : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaPlus J = 0 ↔ J = 0 := by
  constructor
  · intro h
    have hsm : sigmaMinus J = 0 :=
      le_antisymm (h ▸ sigmaMinus_le_sigmaPlus J) (sigmaMinus_nonneg J)
    let D := Matrix.canonicalFullSVD J
    have hD := Matrix.isFullSVD_canonicalFullSVD J
    have hdiag : D.sigmaMatrix = 0 := by
      rw [fullSVD_sigmaMatrix_fin_two, fullSVD_s_zero_eq hD, fullSVD_s_one_eq hD, h, hsm]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hdiag, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp [sigmaPlus_def]

/-- **Rank-one SVD collapse**: when `J.det = 0`, any full SVD `D : Matrix.FullSVD 2 2` of `J`
collapses to the outer product `J = sigmaPlus J • Matrix.vecMulVec (D.U.col 0) (D.V.col 0)`. -/
theorem eq_sigmaPlus_smul_vecMulVec_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det = 0) {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) :
    J = sigmaPlus J • Matrix.vecMulVec (D.U.col 0) (D.V.col 0) := by
  have hs0 : D.s (0 : Fin 2) = sigmaPlus J := fullSVD_s_zero_eq hD
  have hs1 : D.s (1 : Fin 2) = 0 :=
    (fullSVD_s_one_eq hD).trans (sigmaMinus_eq_zero_of_det_eq_zero hdet)
  have hfac : J = D.U * Matrix.diagonal ![sigmaPlus J, 0] * D.Vᵀ := by
    conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    rw [fullSVD_sigmaMatrix_fin_two, hs0, hs1]
  conv_lhs => rw [hfac]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero]
  ring

/-- Existence phrasing of rank-one SVD collapse when `J.det = 0`. -/
theorem exists_outer_product_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : J.det = 0) :
    ∃ u v : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
      J = sigmaPlus J • Matrix.vecMulVec u v := by
  let D := Matrix.canonicalFullSVD J
  have hD := Matrix.isFullSVD_canonicalFullSVD J
  refine ⟨D.U.col 0, D.V.col 0, ?_, ?_, eq_sigmaPlus_smul_vecMulVec_of_det_eq_zero hdet hD⟩
  · simpa [Matrix.one_apply] using Matrix.col_dotProduct_col_of_mem_orthogonalGroup hD.1 0 0
  · simpa [Matrix.one_apply] using Matrix.col_dotProduct_col_of_mem_orthogonalGroup hD.2.1 0 0

end FullSVD2x2Defs

/-! ### 3. Explicit Oriented Continuous 2×2 Full SVD Family -/

section ConstructiveSVD2x2

/-- Helper building an orthogonal `2 × 2` matrix with determinant `+1` from a unit vector `v`. -/
private def orthMatOfUnitVec (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v 0
    | 0, 1 => -v 1
    | 1, 0 => v 1
    | 1, 1 => v 0

private lemma orthMatOfUnitVec_mem {v : Fin 2 → ℝ} (hv : v ⬝ᵥ v = 1) :
    orthMatOfUnitVec v ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hdot : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthMatOfUnitVec, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- Helper building an orthogonal `2 × 2` matrix with sign `ε ∈ {1, -1}` on the second column. -/
private def orthMatOfUnitVecSign (u : Fin 2 → ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u 0
    | 0, 1 => -ε * u 1
    | 1, 0 => u 1
    | 1, 1 => ε * u 0

private lemma orthMatOfUnitVecSign_mem {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u = 1) {ε : ℝ}
    (hε : ε ^ 2 = 1) :
    orthMatOfUnitVecSign u ε ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hdot : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [orthMatOfUnitVecSign, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue]
  · rw [Matrix.one_apply_eq]; linarith
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_eq]
    calc (-ε * u 1) * (-ε * u 1) + (ε * u 0) * (ε * u 0)
        = ε ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = 1 * 1 := by rw [hε, hdot]
      _ = 1 := one_mul 1

/-- Constructive `Matrix.FullSVD 2 2` factorization from a unit eigenvector `v₀` of `Jᵀ * J` for
`sigmaPlus J ^ 2`. -/
private noncomputable def fullSVDOfTopRightEigenvector (J : Matrix (Fin 2) (Fin 2) ℝ)
    (v₀ : Fin 2 → ℝ) : Matrix.FullSVD 2 2 :=
  let V := orthMatOfUnitVec v₀
  let s0 := sigmaPlus J
  let s1 := sigmaMinus J
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    if s0 = 0 then 1
    else orthMatOfUnitVecSign ((s0⁻¹) • (J *ᵥ v₀)) (if 0 ≤ J.det then 1 else -1)
  ⟨U, ![s0, s1], V⟩

private lemma isFullSVD_fullSVDOfTopRightEigenvector (J : Matrix (Fin 2) (Fin 2) ℝ)
    (v₀ : Fin 2 → ℝ) (hv₀_norm : v₀ ⬝ᵥ v₀ = 1)
    (hv₀_eig : (Jᵀ * J) *ᵥ v₀ = (sigmaPlus J ^ 2) • v₀) :
    (fullSVDOfTopRightEigenvector J v₀).IsFullSVD J := by
  let D := fullSVDOfTopRightEigenvector J v₀
  let V := orthMatOfUnitVec v₀
  let s0 := sigmaPlus J
  let s1 := sigmaMinus J
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := orthMatOfUnitVec_mem hv₀_norm
  have hs_nn : ∀ i : Fin 2, 0 ≤ (![s0, s1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact sigmaPlus_nonneg J
    · exact sigmaMinus_nonneg J
  have hs_anti : Antitone (![s0, s1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact sigmaMinus_le_sigmaPlus J
    · exact absurd hij (by decide)
    · exact le_rfl
  by_cases hs0 : s0 = 0
  · have hU_eq : D.U = 1 := by
      dsimp [D, fullSVDOfTopRightEigenvector]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs0 h
    have hU_mem : D.U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [hU_eq]; exact OneMemClass.one_mem _
    have hJ0 : J = 0 := (sigmaPlus_eq_zero_iff_eq_zero J).mp hs0
    have hs1 : s1 = 0 := le_antisymm (hs0 ▸ sigmaMinus_le_sigmaPlus J) (sigmaMinus_nonneg J)
    have hsD0 : D.s (0 : Fin 2) = 0 := hs0
    have hsD1 : D.s (1 : Fin 2) = 0 := hs1
    have hd0 : D.sigmaMatrix = 0 := by
      rw [fullSVD_sigmaMatrix_fin_two, hsD0, hsD1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨hU_mem, hV_mem, hs_nn, hs_anti, ?_⟩
    rw [Matrix.FullSVD.eval_def, hd0, Matrix.mul_zero, Matrix.zero_mul, hJ0]
  · let u0 : Fin 2 → ℝ := (s0⁻¹) • (J *ᵥ v₀)
    have hdot_J : (J *ᵥ v₀) ⬝ᵥ (J *ᵥ v₀) = s0 ^ 2 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hv₀_eig,
        smul_dotProduct, hv₀_norm, smul_eq_mul, mul_one]
    have hu0 : u0 ⬝ᵥ u0 = 1 := by
      calc u0 ⬝ᵥ u0 = s0⁻¹ * s0⁻¹ * ((J *ᵥ v₀) ⬝ᵥ (J *ᵥ v₀)) := by
            simp [u0, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
        _ = s0⁻¹ * s0⁻¹ * s0 ^ 2 := by rw [hdot_J]
        _ = 1 := by field_simp [hs0]
    let ε : ℝ := if 0 ≤ J.det then 1 else -1
    have hε : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
    have hU_eq : D.U = orthMatOfUnitVecSign u0 ε := by
      dsimp [D, fullSVDOfTopRightEigenvector]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hs0
    have hU_mem : D.U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [hU_eq]; exact orthMatOfUnitVecSign_mem hu0 hε
    have hv01_dot : v₀ ⬝ᵥ V.col 1 = 0 := by
      have h := Matrix.col_dotProduct_col_of_mem_orthogonalGroup hV_mem 0 1
      simpa [V, orthMatOfUnitVec, Matrix.col_apply, Matrix.one_apply] using h
    have hV1 : V.col 1 = ![-v₀ 1, v₀ 0] := by
      ext i; fin_cases i <;> simp [V, orthMatOfUnitVec, Matrix.col_apply]
    let v₁ := V.col 1
    have hv0_sq : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hv₀_norm
    have hdetV : V.det = 1 := by
      rw [Matrix.det_fin_two]
      simpa [V, orthMatOfUnitVec, sq] using hv0_sq
    have hcross : (J *ᵥ v₀) 0 * (J *ᵥ v₁) 1 - (J *ᵥ v₀) 1 * (J *ᵥ v₁) 0 = J.det := by
      have hJV : J * V = Matrix.of fun i j ↦ if j = 0 then (J *ᵥ v₀) i else (J *ᵥ v₁) i := by
        ext i j; fin_cases j
        · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, V,
            orthMatOfUnitVec]
        · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₁, hV1, V,
            orthMatOfUnitVec]
      have hdetJV : (J * V).det = J.det := by rw [Matrix.det_mul, hdetV, mul_one]
      rw [hJV, Matrix.det_fin_two] at hdetJV
      simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hdetJV
      linarith
    have horth_J : (J *ᵥ v₀) ⬝ᵥ (J *ᵥ v₁) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hv₀_eig,
        smul_dotProduct, hv01_dot, smul_eq_mul, mul_zero]
    have hmul_s : s0 * s1 = |J.det| := sigmaPlus_mul_sigmaMinus_eq_abs_det J
    have hdot0 : (J *ᵥ v₀) 0 ^ 2 + (J *ᵥ v₀) 1 ^ 2 = s0 ^ 2 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hdot_J
    have hd_orth : (J *ᵥ v₀) 0 * (J *ᵥ v₁) 0 + (J *ᵥ v₀) 1 * (J *ᵥ v₁) 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using horth_J
    have heps : ε * J.det = |J.det| := by
      dsimp [ε]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    have hJv1_0 : (J *ᵥ v₁) 0 = -ε * ((s0⁻¹) * (J *ᵥ v₀) 1) * s1 := by
      have hkey : s0 ^ 2 * (J *ᵥ v₁) 0 = -(J *ᵥ v₀) 1 * J.det := by
        linear_combination (J *ᵥ v₀) 0 * hd_orth - (J *ᵥ v₀) 1 * hcross +
          (J *ᵥ v₁) 0 * (-hdot0)
      have hkey2 : s0 ^ 2 * (J *ᵥ v₁) 0 = s0 ^ 2 * (-ε * ((s0⁻¹) * (J *ᵥ v₀) 1) * s1) := by
        calc s0 ^ 2 * (J *ᵥ v₁) 0 = -(J *ᵥ v₀) 1 * J.det := hkey
          _ = -(J *ᵥ v₀) 1 * (ε ^ 2 * J.det) := by rw [hε, one_mul]
          _ = -(J *ᵥ v₀) 1 * (ε * (ε * J.det)) := by ring
          _ = -(J *ᵥ v₀) 1 * (ε * (s0 * s1)) := by rw [heps, hmul_s]
          _ = s0 ^ 2 * (-ε * ((s0⁻¹) * (J *ᵥ v₀) 1) * s1) := by field_simp [hs0]
      exact mul_left_cancel₀ (pow_ne_zero 2 hs0) hkey2
    have hJv1_1 : (J *ᵥ v₁) 1 = ε * ((s0⁻¹) * (J *ᵥ v₀) 0) * s1 := by
      have hkey : s0 ^ 2 * (J *ᵥ v₁) 1 = (J *ᵥ v₀) 0 * J.det := by
        linear_combination (J *ᵥ v₀) 1 * hd_orth + (J *ᵥ v₀) 0 * hcross +
          (J *ᵥ v₁) 1 * (-hdot0)
      have hkey2 : s0 ^ 2 * (J *ᵥ v₁) 1 = s0 ^ 2 * (ε * ((s0⁻¹) * (J *ᵥ v₀) 0) * s1) := by
        calc s0 ^ 2 * (J *ᵥ v₁) 1 = (J *ᵥ v₀) 0 * J.det := hkey
          _ = (J *ᵥ v₀) 0 * (ε ^ 2 * J.det) := by rw [hε, one_mul]
          _ = (J *ᵥ v₀) 0 * (ε * (ε * J.det)) := by ring
          _ = (J *ᵥ v₀) 0 * (ε * (s0 * s1)) := by rw [heps, hmul_s]
          _ = s0 ^ 2 * (ε * ((s0⁻¹) * (J *ᵥ v₀) 0) * s1) := by field_simp [hs0]
      exact mul_left_cancel₀ (pow_ne_zero 2 hs0) hkey2
    have hcol0 : ∀ i : Fin 2, (J * V) i 0 = (J *ᵥ v₀) i := fun i ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, orthMatOfUnitVec]
    have hcol1 : ∀ i : Fin 2, (J * V) i 1 = (J *ᵥ v₁) i := fun i ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₁, hV1, V,
        orthMatOfUnitVec]
    have hJV_eq : J * V = D.U * Matrix.diagonal ![s0, s1] := by
      rw [hU_eq]
      ext i j
      fin_cases j
      · change (J * V) i 0 = (orthMatOfUnitVecSign u0 ε * Matrix.diagonal ![s0, s1]) i 0
        rw [hcol0 i]
        fin_cases i
        · change (J *ᵥ v₀) 0 = _
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, orthMatOfUnitVecSign,
            u0, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
            one_ne_zero, mul_zero, add_zero, Matrix.cons_val_zero]
          field_simp [hs0]
        · change (J *ᵥ v₀) 1 = _
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, orthMatOfUnitVecSign,
            u0, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
            one_ne_zero, mul_zero, add_zero, Matrix.cons_val_zero]
          field_simp [hs0]
      · change (J * V) i 1 = (orthMatOfUnitVecSign u0 ε * Matrix.diagonal ![s0, s1]) i 1
        rw [hcol1 i]
        fin_cases i
        · change (J *ᵥ v₁) 0 = _
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, orthMatOfUnitVecSign,
            u0, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, mul_zero, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hJv1_0]
        · change (J *ᵥ v₁) 1 = _
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, orthMatOfUnitVecSign,
            u0, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, mul_zero, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hJv1_1]
    refine ⟨hU_mem, hV_mem, hs_nn, hs_anti, ?_⟩
    rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two]
    change J = D.U * Matrix.diagonal ![s0, s1] * Vᵀ
    calc J = J * (V * Vᵀ) := by rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hV_mem, Matrix.mul_one]
      _ = (J * V) * Vᵀ := by rw [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal ![s0, s1] * Vᵀ := by rw [hJV_eq]

/-- For any `w : Fin 2 → ℝ`, the vector `((Jᵀ * J) - sigmaMinus J ^ 2 • 1) *ᵥ w` is an
eigenvector of `Jᵀ * J` with eigenvalue `sigmaPlus J ^ 2`. -/
theorem mulVec_top_eigenvector_candidate (J : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    (Jᵀ * J) *ᵥ ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) =
      (sigmaPlus J ^ 2) • ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) := by
  obtain ⟨htr', hdet', _⟩ := gram_trace_det_sigma J
  have hCH : (Jᵀ * J) ^ 2 = (Jᵀ * J).trace • (Jᵀ * J) - (Jᵀ * J).det • 1 :=
    Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (Jᵀ * J)
  have hfac : (Jᵀ * J) * (Jᵀ * J - sigmaMinus J ^ 2 • 1) =
      sigmaPlus J ^ 2 • (Jᵀ * J - sigmaMinus J ^ 2 • 1) := by
    rw [Matrix.mul_sub, ← sq, hCH, htr', hdet', Matrix.mul_smul, Matrix.mul_one]
    ext i j; simp; ring
  rw [Matrix.mulVec_mulVec, hfac, Matrix.smul_mulVec]

/-- Local continuous SVD family anchored at a reference direction `w₀` (such as the top right
singular vector of `J(x*)` when `σ₊(J*) > σ₋(J*)`): on a neighborhood of any matrix `J*` where
`(J*ᵀ * J* - σ₋(J*)² • 1) *ᵥ w₀ ≠ 0` and `J*.det ≠ 0`, `orientedFullSVD2x2 w₀ J` varies
continuously with `J`, falling back to `Matrix.canonicalFullSVD J` when the projection degenerates.
-/
noncomputable def orientedFullSVD2x2 (w₀ : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.FullSVD 2 2 :=
  let cand : Fin 2 → ℝ :=
    (Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀
  if cand ⬝ᵥ cand = 0 then Matrix.canonicalFullSVD J
  else
    let nrm := √(cand ⬝ᵥ cand)
    let v₀ : Fin 2 → ℝ := (nrm⁻¹) • cand
    fullSVDOfTopRightEigenvector J v₀

/-- `orientedFullSVD2x2 w₀ J` is always a valid `Matrix.FullSVD 2 2` of `J`. -/
theorem isFullSVD_orientedFullSVD2x2 (w₀ : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (orientedFullSVD2x2 w₀ J).IsFullSVD J := by
  dsimp only [orientedFullSVD2x2]
  split_ifs with hcand
  · exact Matrix.isFullSVD_canonicalFullSVD J
  · have hnn : 0 ≤ ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
        ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) := by
      simp only [Matrix.vec2_dotProduct, Fin.isValue]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hnrm_pos : 0 < √(((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
        ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hcand))
    have hv₀_norm :
        (((√(((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
          ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)))⁻¹ •
          ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)) ⬝ᵥ
        ((√(((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
          ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)))⁻¹ •
          ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀))) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      calc (√_)⁻¹ * ((√_)⁻¹ * (_ ⬝ᵥ _))
          = (√_)⁻¹ * ((√_)⁻¹ * (√_) ^ 2) := by rw [Real.sq_sqrt hnn]
        _ = 1 := by field_simp [hnrm_pos.ne']
    have hv₀_eig :
        (Jᵀ * J) *ᵥ
          ((√(((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
            ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)))⁻¹ •
            ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)) =
          sigmaPlus J ^ 2 •
            ((√(((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
              ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)))⁻¹ •
              ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀)) := by
      rw [Matrix.mulVec_smul, mulVec_top_eigenvector_candidate, smul_comm]
    exact isFullSVD_fullSVDOfTopRightEigenvector J _ hv₀_norm hv₀_eig

/-- Continuity of `Matrix.trace` on `2 × 2` real matrices. -/
private lemma continuous_matrix_trace :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace) := by
  simp_rw [Matrix.trace_fin_two]
  exact (continuous_id.matrix_elem 0 0).add (continuous_id.matrix_elem 1 1)

/-- Continuity of `Matrix.det` on `2 × 2` real matrices. -/
private lemma continuous_matrix_det :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.det) :=
  Continuous.matrix_det continuous_id

/-- Continuity of `Matrix.transpose` on `2 × 2` real matrices. -/
private lemma continuous_matrix_transpose :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ Aᵀ) :=
  continuous_id.matrix_transpose

/-- Continuity of `Matrix.mul` on `2 × 2` real matrices. -/
private lemma continuous_matrix_mul :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

/-- Continuity of `A *ᵥ v` in `A : Matrix (Fin 2) (Fin 2) ℝ` and `v : Fin 2 → ℝ`. -/
private lemma continuous_matrix_mulVec :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_fst.matrix_mulVec continuous_snd

/-- `sigmaPlus` is a continuous function of the matrix `J`. -/
theorem continuous_sigmaPlus : Continuous sigmaPlus := by
  have hgram : Continuous (fun J : Matrix (Fin 2) (Fin 2) ℝ ↦ Jᵀ * J) :=
    continuous_matrix_mul.comp (continuous_matrix_transpose.prodMk continuous_id)
  have hsq : Continuous (fun J : Matrix (Fin 2) (Fin 2) ℝ ↦ sigmaPlus J ^ 2) := by
    simp_rw [sigmaPlus_sq_eq]
    refine Continuous.div_const (Continuous.add (continuous_matrix_trace.comp hgram)
      (Continuous.sqrt ?_)) 2
    exact ((continuous_matrix_trace.comp hgram).pow 2).sub
      (continuous_const.mul (continuous_matrix_det.comp hgram))
  have hsqrt : Continuous (fun J ↦ √(sigmaPlus J ^ 2)) := hsq.sqrt
  convert hsqrt using 1
  ext J
  rw [Real.sqrt_sq (sigmaPlus_nonneg J)]

/-- `sigmaMinus` is a continuous function of the matrix `J`. -/
theorem continuous_sigmaMinus : Continuous sigmaMinus := by
  have hgram : Continuous (fun J : Matrix (Fin 2) (Fin 2) ℝ ↦ Jᵀ * J) :=
    continuous_matrix_mul.comp (continuous_matrix_transpose.prodMk continuous_id)
  have hsq : Continuous (fun J : Matrix (Fin 2) (Fin 2) ℝ ↦ sigmaMinus J ^ 2) := by
    simp_rw [sigmaMinus_sq_eq]
    refine Continuous.div_const (Continuous.sub (continuous_matrix_trace.comp hgram)
      (Continuous.sqrt ?_)) 2
    exact ((continuous_matrix_trace.comp hgram).pow 2).sub
      (continuous_const.mul (continuous_matrix_det.comp hgram))
  have hsqrt : Continuous (fun J ↦ √(sigmaMinus J ^ 2)) := hsq.sqrt
  convert hsqrt using 1
  ext J
  rw [Real.sqrt_sq (sigmaMinus_nonneg J)]

/-- Explicit formula for `(orientedFullSVD2x2 w₀ J).U` when `cand ⬝ᵥ cand ≠ 0` and
`sigmaPlus J ≠ 0`. -/
theorem orientedFullSVD2x2_U_of_ne_zero (w₀ : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hcand : ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
      ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ≠ 0)
    (hs0 : sigmaPlus J ≠ 0) :
    (orientedFullSVD2x2 w₀ J).U =
      let cand := (Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀
      let v0 := (√(cand ⬝ᵥ cand))⁻¹ • cand
      let u0 := (sigmaPlus J)⁻¹ • (J *ᵥ v0)
      let ε : ℝ := if 0 ≤ J.det then 1 else -1
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => u0 0
        | 0, 1 => -ε * u0 1
        | 1, 0 => u0 1
        | 1, 1 => ε * u0 0 := by
  dsimp [orientedFullSVD2x2]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcand]
  dsimp [fullSVDOfTopRightEigenvector]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orthMatOfUnitVecSign]

/-- Explicit formula for `(orientedFullSVD2x2 w₀ J).V` when `cand ⬝ᵥ cand ≠ 0`. -/
theorem orientedFullSVD2x2_V_of_ne_zero (w₀ : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hcand : ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ⬝ᵥ
      ((Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀) ≠ 0) :
    (orientedFullSVD2x2 w₀ J).V =
      let cand := (Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀
      let v0 := (√(cand ⬝ᵥ cand))⁻¹ • cand
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => v0 0
        | 0, 1 => -v0 1
        | 1, 0 => v0 1
        | 1, 1 => v0 0 := by
  dsimp [orientedFullSVD2x2]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcand]
  rfl

/-- Whenever `J₀` satisfies `sigmaMinus J₀ < sigmaPlus J₀` and `0 < sigmaMinus J₀` (equivalently
`J₀.det ≠ 0` and distinct singular values), there exists a local `Matrix.FullSVD 2 2` selector
`svd` whose `U` and `V` matrices are continuous at `J₀`. -/
theorem exists_continuousAt_fullSVD2x2 {J₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hgap : sigmaMinus J₀ < sigmaPlus J₀) (hpos : 0 < sigmaMinus J₀) :
    ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
      (∀ J, (svd J).IsFullSVD J) ∧
      ContinuousAt (fun J ↦ (svd J).U) J₀ ∧
      ContinuousAt (fun J ↦ (svd J).V) J₀ := by
  let D₀ := Matrix.canonicalFullSVD J₀
  have hD₀ := Matrix.isFullSVD_canonicalFullSVD J₀
  let w₀ : Fin 2 → ℝ := D₀.V.col 0
  let cand : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) :=
    fun J ↦ (Jᵀ * J - sigmaMinus J ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₀
  have hw₀_dot : w₀ ⬝ᵥ w₀ = 1 := by
    simpa [w₀, Matrix.one_apply] using Matrix.col_dotProduct_col_of_mem_orthogonalGroup hD₀.2.1 0 0
  have hw₀_eig : (J₀ᵀ * J₀) *ᵥ w₀ = (sigmaPlus J₀ ^ 2) • w₀ := by
    have hV0 : w₀ = fun j ↦ D₀.V j 0 := by ext j; simp [w₀, Matrix.col_apply]
    rw [hV0]
    simpa [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, fullSVD_s_zero_eq hD₀] using
      hD₀.toOrderedThinSVD.1.transpose_mul_self_mulVec_col_V (0 : Fin 2)
  have hcand₀ : cand J₀ = (sigmaPlus J₀ ^ 2 - sigmaMinus J₀ ^ 2) • w₀ := by
    simp only [cand, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw₀_eig, sub_smul]
  have hcand_ne₀ : cand J₀ ⬝ᵥ cand J₀ ≠ 0 := by
    rw [hcand₀, dotProduct_smul, smul_dotProduct, hw₀_dot, smul_eq_mul, smul_eq_mul, mul_one]
    have hdiff : sigmaPlus J₀ ^ 2 - sigmaMinus J₀ ^ 2 ≠ 0 := by
      nlinarith [sigmaMinus_nonneg J₀]
    exact mul_ne_zero hdiff hdiff
  have hgram : Continuous (fun J : Matrix (Fin 2) (Fin 2) ℝ ↦ Jᵀ * J) :=
    continuous_matrix_mul.comp (continuous_matrix_transpose.prodMk continuous_id)
  have hcand_cont : Continuous cand := by
    refine continuous_matrix_mulVec.comp ((Continuous.sub hgram ?_).prodMk continuous_const)
    exact (continuous_sigmaMinus.pow 2).smul continuous_const
  have hcand_dot_cont : Continuous (fun J ↦ cand J ⬝ᵥ cand J) := by
    simp_rw [dotProduct, Fin.sum_univ_two]
    exact (((continuous_apply 0).comp hcand_cont).mul ((continuous_apply 0).comp hcand_cont)).add
      (((continuous_apply 1).comp hcand_cont).mul ((continuous_apply 1).comp hcand_cont))
  have hev_cand : ∀ᶠ J in nhds J₀, cand J ⬝ᵥ cand J ≠ 0 :=
    hcand_dot_cont.continuousAt.eventually_ne hcand_ne₀
  have hdet₀ : J₀.det ≠ 0 := by
    have hmul := sigmaPlus_mul_sigmaMinus_eq_abs_det J₀
    intro h0
    rw [h0, abs_zero] at hmul
    nlinarith [hgap, hpos]
  have hs0_ne : sigmaPlus J₀ ≠ 0 := (hpos.trans hgap).ne'
  have hev_s0 : ∀ᶠ J in nhds J₀, sigmaPlus J ≠ 0 :=
    continuous_sigmaPlus.continuousAt.eventually_ne hs0_ne
  have hev_det_sign : ∀ᶠ J in nhds J₀, (0 ≤ J.det ↔ 0 ≤ J₀.det) := by
    rcases lt_or_gt_of_ne hdet₀ with h | h
    · filter_upwards [continuous_matrix_det.continuousAt.eventually (gt_mem_nhds h)]
        with J hJ
      simp [h.not_ge, hJ.not_ge]
    · filter_upwards [continuous_matrix_det.continuousAt.eventually (lt_mem_nhds h)]
        with J hJ
      simp [h.le, hJ.le]
  let v0Fun : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) :=
    fun J ↦ (√(cand J ⬝ᵥ cand J))⁻¹ • cand J
  let u0Fun : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) :=
    fun J ↦ (sigmaPlus J)⁻¹ • (J *ᵥ v0Fun J)
  let ε₀ : ℝ := if 0 ≤ J₀.det then 1 else -1
  let UFun : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun J ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u0Fun J 0
      | 0, 1 => -ε₀ * u0Fun J 1
      | 1, 0 => u0Fun J 1
      | 1, 1 => ε₀ * u0Fun J 0
  let VFun : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun J ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v0Fun J 0
      | 0, 1 => -v0Fun J 1
      | 1, 0 => v0Fun J 1
      | 1, 1 => v0Fun J 0
  have hv0_cont : ContinuousAt v0Fun J₀ := by
    refine ContinuousAt.smul (ContinuousAt.inv₀ hcand_dot_cont.sqrt.continuousAt ?_)
      hcand_cont.continuousAt
    exact Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by
      simp only [Matrix.vec2_dotProduct, Fin.isValue]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm hcand_ne₀))
  have hu0_cont : ContinuousAt u0Fun J₀ := by
    refine ContinuousAt.smul (continuous_sigmaPlus.continuousAt.inv₀ hs0_ne) ?_
    exact continuous_matrix_mulVec.continuousAt.comp (continuousAt_id.prodMk hv0_cont)
  have hUFun_cont : ContinuousAt UFun J₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [UFun, Matrix.of_apply]
    · exact (continuousAt_apply 0 _).comp hu0_cont
    · exact continuousAt_const.mul ((continuousAt_apply 1 _).comp hu0_cont)
    · exact (continuousAt_apply 1 _).comp hu0_cont
    · exact continuousAt_const.mul ((continuousAt_apply 0 _).comp hu0_cont)
  have hVFun_cont : ContinuousAt VFun J₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [VFun, Matrix.of_apply]
    · exact (continuousAt_apply 0 _).comp hv0_cont
    · exact ((continuousAt_apply 1 _).comp hv0_cont).neg
    · exact (continuousAt_apply 1 _).comp hv0_cont
    · exact (continuousAt_apply 0 _).comp hv0_cont
  refine ⟨orientedFullSVD2x2 w₀, isFullSVD_orientedFullSVD2x2 w₀, hUFun_cont.congr ?_,
    hVFun_cont.congr ?_⟩
  · filter_upwards [hev_cand, hev_s0, hev_det_sign] with J hcandJ hs0J hsignJ
    rw [orientedFullSVD2x2_U_of_ne_zero w₀ J hcandJ hs0J]
    have heps_eq : (if 0 ≤ J₀.det then (1 : ℝ) else -1) = (if 0 ≤ J.det then 1 else -1) := by
      simp only [hsignJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [UFun, u0Fun, v0Fun, ε₀, cand, Matrix.of_apply, heps_eq]
  · filter_upwards [hev_cand] with J hcandJ
    rw [orientedFullSVD2x2_V_of_ne_zero w₀ J hcandJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [VFun, v0Fun, cand, Matrix.of_apply]

end ConstructiveSVD2x2

/-! ### 4. Symmetric Matrix Eigenvalue-Singular Value Coincidence -/

section SymmetricCoincidence

/-- For a symmetric `2 × 2` real matrix `J` (`Jᵀ = J`), the squared singular values equal the
squares of the eigenvalues `(eigenvaluePlus J)^2` and `(eigenvalueMinus J)^2`, and the singular
values coincide with `{|eigenvaluePlus J|, |eigenvalueMinus J|}` ordered descendingly. -/
theorem sigmaPlus_sigmaMinus_of_isSymm {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : Jᵀ = J) :
    sigmaPlus J = max |eigenvaluePlus J| |eigenvalueMinus J| ∧
    sigmaMinus J = min |eigenvaluePlus J| |eigenvalueMinus J| := by
  have h10 : J 1 0 = J 0 1 := by
    have := congrFun (congrFun hJ 0) 1
    simpa [Matrix.transpose_apply] using this
  have hdisc : 0 ≤ J.trace ^ 2 - 4 * J.det := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h10]
    nlinarith [sq_nonneg (J 0 0 - J 1 1), sq_nonneg (J 0 1)]
  have hG_tr : (Jᵀ * J).trace = J.trace ^ 2 - 2 * J.det := by
    rw [hJ, Matrix.trace_fin_two, Matrix.det_fin_two, h10, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have hG_det : (Jᵀ * J).det = J.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
  let l1 := eigenvaluePlus J
  let l2 := eigenvalueMinus J
  have hl_sum : l1 + l2 = J.trace := by
    dsimp [l1, l2]; rw [eigenvaluePlus_def, eigenvalueMinus_def]; ring
  have hl_prod : l1 * l2 = J.det := by
    have hsq : √(J.trace ^ 2 - 4 * J.det) ^ 2 = J.trace ^ 2 - 4 * J.det := Real.sq_sqrt hdisc
    dsimp [l1, l2]; rw [eigenvaluePlus_def, eigenvalueMinus_def]; linarith
  have hl_sq_sum : l1 ^ 2 + l2 ^ 2 = (Jᵀ * J).trace := by
    rw [hG_tr]
    calc l1 ^ 2 + l2 ^ 2 = (l1 + l2) ^ 2 - 2 * (l1 * l2) := by ring
      _ = J.trace ^ 2 - 2 * J.det := by rw [hl_sum, hl_prod]
  have hl_sq_prod : l1 ^ 2 * l2 ^ 2 = (Jᵀ * J).det := by
    rw [hG_det, ← mul_pow, hl_prod]
  have hdisc_G : (Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det = (l1 ^ 2 - l2 ^ 2) ^ 2 := by
    rw [← hl_sq_sum, ← hl_sq_prod]; ring
  have hs_plus_sq : sigmaPlus J ^ 2 = max (l1 ^ 2) (l2 ^ 2) := by
    rw [sigmaPlus_sq_eq, hdisc_G, Real.sqrt_sq_eq_abs, ← hl_sq_sum]
    rcases le_total (l1 ^ 2) (l2 ^ 2) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
  have hs_minus_sq : sigmaMinus J ^ 2 = min (l1 ^ 2) (l2 ^ 2) := by
    rw [sigmaMinus_sq_eq, hdisc_G, Real.sqrt_sq_eq_abs, ← hl_sq_sum]
    rcases le_total (l1 ^ 2) (l2 ^ 2) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hmax_sq : (max |l1| |l2|) ^ 2 = max (l1 ^ 2) (l2 ^ 2) := by
    rcases le_total |l1| |l2| with h | h
    · have h2 : l1 ^ 2 ≤ l2 ^ 2 := sq_le_sq.mpr h
      rw [max_eq_right h, max_eq_right h2, sq_abs]
    · have h2 : l2 ^ 2 ≤ l1 ^ 2 := sq_le_sq.mpr h
      rw [max_eq_left h, max_eq_left h2, sq_abs]
  have hmin_sq : (min |l1| |l2|) ^ 2 = min (l1 ^ 2) (l2 ^ 2) := by
    rcases le_total |l1| |l2| with h | h
    · have h2 : l1 ^ 2 ≤ l2 ^ 2 := sq_le_sq.mpr h
      rw [min_eq_left h, min_eq_left h2, sq_abs]
    · have h2 : l2 ^ 2 ≤ l1 ^ 2 := sq_le_sq.mpr h
      rw [min_eq_right h, min_eq_right h2, sq_abs]
  constructor
  · exact (sq_eq_sq₀ (sigmaPlus_nonneg J) (le_max_of_le_left (abs_nonneg _))).mp
      (hs_plus_sq.trans hmax_sq.symm)
  · exact (sq_eq_sq₀ (sigmaMinus_nonneg J) (le_min (abs_nonneg _) (abs_nonneg _))).mp
      (hs_minus_sq.trans hmin_sq.symm)

end SymmetricCoincidence

end Papers.arxiv_2204_09941
