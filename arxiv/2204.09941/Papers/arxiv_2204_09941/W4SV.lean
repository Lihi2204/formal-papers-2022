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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2204_09941.SVD2x2
public import Papers.arxiv_2204_09941.W4Method

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The W4SV Method: Preconditioners, Linearized Spectra, and Two-Step Singular Increment

Formalizes Definition 1 (`\label{eq:hatSigma}`), the nonsingular and singular spectral
reductions (Proposition 1 algebraic core and Lemma 4, `\label{lem:w4sv_singular}`), and the
two-step singular increment and alignment characterization (Proposition 2,
`\label{prop:w4sv_singular}`, `\label{eq:condition}`) from Section 2.3 of
Okawa et al., *Singularity-Avoiding Multi-Dimensional Root-Finder* (`arXiv:2204.09941v1`).

## Main declarations

- **Preconditioners and iteration map**: `hatSigmaInv`, `w4svX`, `w4svY`, `w4svLinearMatrix`,
  `w4svStep`, `w4svIter`, together with `_def`, `_apply`, `_fst`, `_snd`, `_zero`, and `_succ`
  API lemmas.
- **Nonsingular W4SV spectrum**: `w4svY_mul_J_mul_w4svX_of_det_ne_zero`,
  `eval_charpoly_w4svLinearMatrix_of_det_ne_zero`, `charpoly_w4svLinearMatrix_of_det_ne_zero`,
  `isRoot_charpoly_map_w4svLinearMatrix_iff`.
- **Singular W4SV spectrum and Lemma 4 determinant note**: `w4svY_mul_J_mul_w4svX_of_det_eq_zero`,
  `eval_charpoly_w4svLinearMatrix_of_det_eq_zero`, `charpoly_w4svLinearMatrix_of_det_eq_zero`,
  `isRoot_charpoly_one_of_det_eq_zero`, `w4svLinearMatrix_mulVec_one_eigenvector`,
  `lem4_proof_formula_counterexample`.
- **Two-step singular increment and alignment**: `w4svIter_two_step_increment_half`,
  `w4svIter_two_step_increment_singular_basis`, `w4svIter_two_step_increment_inner_ne_zero`,
  `exists_angles_of_isFullSVD_of_det_eq`, `w4svIter_two_step_increment_trig`,
  `w4sv_singular_alignment_iff`, `w4sv_singular_alignment_arctan_iff`,
  `w4sv_singular_generic_nonaligned`.

## Source correspondence

- `draft_W4SV_v5.tex`, Section 2.3 (`\label{ssec:W4}`):
  - Definition (`\label{eq:hatSigma}`, lines 434–452): `hatSigmaInv`, `w4svX`, `w4svY`,
    `w4svStep`, `w4svIter`.
  - Proposition 1 (`\label{prop:w4sv_nonsingular}`, characteristic polynomial computation,
    lines 463–478): `w4svY_mul_J_mul_w4svX_of_det_ne_zero`,
    `eval_charpoly_w4svLinearMatrix_of_det_ne_zero`, `charpoly_w4svLinearMatrix_of_det_ne_zero`,
    `isRoot_charpoly_map_w4svLinearMatrix_iff`.
  - Lemma 4 (`\label{lem:w4sv_singular}`, lines 484–551):
    `w4svY_mul_J_mul_w4svX_of_det_eq_zero`, `eval_charpoly_w4svLinearMatrix_of_det_eq_zero`,
    `charpoly_w4svLinearMatrix_of_det_eq_zero`, `isRoot_charpoly_one_of_det_eq_zero`,
    `w4svLinearMatrix_mulVec_one_eigenvector`, `lem4_proof_formula_counterexample`.
  - Proposition 2 (`\label{prop:w4sv_singular}`, `\label{eq:condition}`,
    lines 552–613): `w4svIter_two_step_increment_half`,
    `w4svIter_two_step_increment_singular_basis`, `w4svIter_two_step_increment_inner_ne_zero`,
    `exists_angles_of_isFullSVD_of_det_eq`, `w4svIter_two_step_increment_trig`,
    `w4sv_singular_alignment_iff`, `w4sv_singular_alignment_arctan_iff`,
    `w4sv_singular_generic_nonaligned`.

## Formalization notes

- `draft_W4SV_v5.tex`, Section 2.3, proof of Lemma 4 (`\label{lem:w4sv_singular}`, lines
  542–550): the proof writes `\det[W - d_W I] = (1 - d_W)(1 - \Delta\tau - d_W)^3` and lists
  only `d_W = 1` and `d_W = 1 - \Delta\tau`. Because the `(2, 2)` entry of `Y J X` is `0`, the
  exact reduced determinant is `(1 - d_W)(1 - 2\Delta\tau - d_W)(1 - \Delta\tau - d_W)^2`
  (`eval_charpoly_w4svLinearMatrix_of_det_eq_zero`), which carries the additional eigenvalue
  `1 - 2\Delta\tau`. `lem4_proof_formula_counterexample` explicitly refutes `(1 - d)(1 - Δτ - d)^3`
  at `J = diag(1, 0)`, `Δτ = 1 / 2`, `d = 0` (`0 ≠ 1 / 8`). The headline conclusion (`1` is an
  eigenvalue) remains true (`isRoot_charpoly_one_of_det_eq_zero`).
- `draft_W4SV_v5.tex`, `\label{eq:condition}` (line 609): the tangent relation
  `\phi = \tan^{-1}(\sigma_+ \tan\theta)` holds modulo `\pi` whenever `\cos\theta \neq 0` and
  `\cos\phi \neq 0` (`w4sv_singular_alignment_iff`, `w4sv_singular_alignment_arctan_iff`).
-/

public section

namespace Papers.arxiv_2204_09941

open scoped Matrix RealInnerProductSpace

/-! ### 1. W4SV Preconditioners and Iteration Map -/

section W4SVDefinition

/-- Regularized inverse singular-value diagonal matrix `\hat{\Sigma}^{-1}`: equals
`\mathrm{diag}[\sigma_+^{-1}, \sigma_-^{-1}]` when `\sigma_- \ne 0`, and
`\mathrm{diag}[\sigma_+^{-1}, 1]` when `\sigma_- = 0` and `\sigma_+ \ne 0` (also setting
`\sigma_+ = 0` entries to `1` so the diagonal guard never introduces `0⁻¹ = 0`). -/
@[expose] noncomputable def hatSigmaInv (D : Matrix.FullSVD 2 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![if D.s (0 : Fin 2) = 0 then 1 else (D.s (0 : Fin 2))⁻¹,
      if D.s (1 : Fin 2) = 0 then 1 else (D.s (1 : Fin 2))⁻¹]

/-- W4SV position preconditioner `X = V`. -/
@[expose] def w4svX (D : Matrix.FullSVD 2 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  D.V

/-- W4SV momentum preconditioner `Y = \hat{\Sigma}^{-1} U^{-1}`. -/
@[expose] noncomputable def w4svY (D : Matrix.FullSVD 2 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  hatSigmaInv D * D.U⁻¹

/-- Linearized `4 × 4` block matrix of the W4SV method using `X = w4svX D` and `Y = w4svY D`. -/
@[expose] noncomputable def w4svLinearMatrix (D : Matrix.FullSVD 2 2)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (Δτ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  w4LinearMatrix (w4svX D) (w4svY D) J Δτ

/-- Single step of the `2`-dimensional W4SV iteration with residual `F`, Jacobian field `J`,
SVD selector `svd`, and step size `Δτ`. -/
@[expose] noncomputable def w4svStep
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let D := svd (J z.1)
  w4Step F (w4svX D) (w4svY D) Δτ z

/-- The `n`-fold iterate of `w4svStep` starting from initial state `z₀`. -/
@[expose] noncomputable def w4svIter
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  Nat.iterate (w4svStep F J svd Δτ) n z₀

/-- Definitional unfolding of `hatSigmaInv`. -/
lemma hatSigmaInv_def (D : Matrix.FullSVD 2 2) :
    hatSigmaInv D = Matrix.diagonal
      ![if D.s (0 : Fin 2) = 0 then 1 else (D.s (0 : Fin 2))⁻¹,
        if D.s (1 : Fin 2) = 0 then 1 else (D.s (1 : Fin 2))⁻¹] := rfl

/-- When both singular values are nonzero, `hatSigmaInv D = diagonal ![σ₊⁻¹, σ₋⁻¹]`. -/
theorem hatSigmaInv_of_ne_zero {D : Matrix.FullSVD 2 2}
    (hs0 : D.s (0 : Fin 2) ≠ 0) (hs1 : D.s (1 : Fin 2) ≠ 0) :
    hatSigmaInv D = Matrix.diagonal ![(D.s (0 : Fin 2))⁻¹, (D.s (1 : Fin 2))⁻¹] := by
  rw [hatSigmaInv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hs1]

/-- When `σ₊ ≠ 0` and `σ₋ = 0`, `hatSigmaInv D = diagonal ![σ₊⁻¹, 1]`. -/
theorem hatSigmaInv_of_sigmaMinus_eq_zero {D : Matrix.FullSVD 2 2}
    (hs0 : D.s (0 : Fin 2) ≠ 0) (hs1 : D.s (1 : Fin 2) = 0) :
    hatSigmaInv D = Matrix.diagonal ![(D.s (0 : Fin 2))⁻¹, 1] := by
  rw [hatSigmaInv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
    ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]

/-- When both singular values vanish (`J = 0`), `hatSigmaInv D = 1`. -/
theorem hatSigmaInv_of_eq_zero {D : Matrix.FullSVD 2 2}
    (hs0 : D.s (0 : Fin 2) = 0) (hs1 : D.s (1 : Fin 2) = 0) :
    hatSigmaInv D = 1 := by
  rw [hatSigmaInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h,
    ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `w4svX`. -/
lemma w4svX_def (D : Matrix.FullSVD 2 2) : w4svX D = D.V := rfl

/-- Definitional unfolding of `w4svY`. -/
lemma w4svY_def (D : Matrix.FullSVD 2 2) : w4svY D = hatSigmaInv D * D.U⁻¹ := rfl

/-- For any full SVD `D` of `J`, `w4svY D = hatSigmaInv D * D.Uᵀ`. -/
theorem w4svY_eq_hatSigmaInv_mul_transpose {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) :
    w4svY D = hatSigmaInv D * D.Uᵀ := by
  rw [w4svY_def, fullSVD_U_inv hD]

/-- Definitional unfolding of `w4svLinearMatrix`. -/
lemma w4svLinearMatrix_def (D : Matrix.FullSVD 2 2) (J : Matrix (Fin 2) (Fin 2) ℝ) (Δτ : ℝ) :
    w4svLinearMatrix D J Δτ = w4LinearMatrix (w4svX D) (w4svY D) J Δτ := rfl

/-- Definitional unfolding of `w4svStep`. -/
lemma w4svStep_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    w4svStep F J svd Δτ z =
      w4Step F (w4svX (svd (J z.1))) (w4svY (svd (J z.1))) Δτ z := rfl

/-- First component of a single W4SV step. -/
@[simp, grind =]
theorem w4svStep_fst (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (w4svStep F J svd Δτ z).1 =
      z.1 + Δτ • (Matrix.toEuclideanLin (w4svX (svd (J z.1)))) z.2 := rfl

/-- Second component of a single W4SV step. -/
@[simp, grind =]
theorem w4svStep_snd (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (w4svStep F J svd Δτ z).2 =
      (1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1) := rfl

/-- Definitional unfolding of `w4svIter`. -/
lemma w4svIter_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    w4svIter F J svd Δτ z₀ n = Nat.iterate (w4svStep F J svd Δτ) n z₀ := rfl

/-- Zero-step W4SV iterate is the initial state `z₀`. -/
@[simp, grind =]
theorem w4svIter_zero (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    w4svIter F J svd Δτ z₀ 0 = z₀ := rfl

/-- Successor-step recurrence for `w4svIter`. -/
@[simp, grind =]
theorem w4svIter_succ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    w4svIter F J svd Δτ z₀ (n + 1) = w4svStep F J svd Δτ (w4svIter F J svd Δτ z₀ n) :=
  Function.iterate_succ_apply' (w4svStep F J svd Δτ) n z₀

end W4SVDefinition

/-! ### 2. Nonsingular W4SV Spectrum -/

section NonsingularSpectrum

/-- For any full SVD `D` of a nonsingular `2 × 2` matrix `J` (`J.det ≠ 0`),
`w4svY D * J * w4svX D = 1`. -/
theorem w4svY_mul_J_mul_w4svX_of_det_ne_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det ≠ 0) :
    w4svY D * J * w4svX D = 1 := by
  have hprod := sigmaPlus_mul_sigmaMinus_eq_abs_det J
  have hmul_ne : sigmaPlus J * sigmaMinus J ≠ 0 := by
    rw [hprod]
    exact abs_ne_zero.mpr hdet
  have hs0 : D.s (0 : Fin 2) ≠ 0 := by
    rw [fullSVD_s_zero_eq hD]
    exact (mul_ne_zero_iff.mp hmul_ne).1
  have hs1 : D.s (1 : Fin 2) ≠ 0 := by
    rw [fullSVD_s_one_eq hD]
    exact (mul_ne_zero_iff.mp hmul_ne).2
  calc w4svY D * J * w4svX D
      = (hatSigmaInv D * D.Uᵀ) * J * D.V := by
        rw [w4svY_eq_hatSigmaInv_mul_transpose hD, w4svX_def]
    _ = hatSigmaInv D * (D.Uᵀ * J * D.V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ![(D.s (0 : Fin 2))⁻¹, (D.s (1 : Fin 2))⁻¹] *
          Matrix.diagonal ![D.s (0 : Fin 2), D.s (1 : Fin 2)] := by
        rw [hatSigmaInv_of_ne_zero hs0 hs1, fullSVD_U_transpose_mul_J_mul_V hD]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hs0, hs1]

/-- Evaluation of the characteristic polynomial of `w4svLinearMatrix D J Δτ` at any `d : ℝ` when
`J.det ≠ 0` equals `(1 - Δτ - d) ^ 4`. -/
theorem eval_charpoly_w4svLinearMatrix_of_det_ne_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det ≠ 0) (Δτ d : ℝ) :
    (w4svLinearMatrix D J Δτ).charpoly.eval d = (1 - Δτ - d) ^ 4 := by
  rw [w4svLinearMatrix_def, eval_charpoly_w4LinearMatrix,
    w4svY_mul_J_mul_w4svX_of_det_ne_zero hD hdet]
  have hmat :
      ((1 - d) * (1 - 2 * Δτ - d)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Δτ ^ 2) • 1 =
        ((1 - Δτ - d) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← add_smul]
    congr 1
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  ring

/-- Exact characteristic polynomial `(X - C (1 - Δτ)) ^ 4` of `w4svLinearMatrix D J Δτ` when
`J.det ≠ 0`. -/
theorem charpoly_w4svLinearMatrix_of_det_ne_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det ≠ 0) (Δτ : ℝ) :
    (w4svLinearMatrix D J Δτ).charpoly =
      (Polynomial.X - Polynomial.C (1 - Δτ)) ^ 4 := by
  refine Polynomial.funext fun d ↦ ?_
  rw [eval_charpoly_w4svLinearMatrix_of_det_ne_zero hD hdet Δτ d]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Over `ℂ`, every eigenvalue of `w4svLinearMatrix D J Δτ` for nonsingular `J` equals
`(1 - Δτ : ℂ)`. -/
theorem isRoot_charpoly_map_w4svLinearMatrix_iff {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det ≠ 0) (Δτ : ℝ) (z : ℂ) :
    ((w4svLinearMatrix D J Δτ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z = ((1 - Δτ : ℝ) : ℂ) := by
  rw [charpoly_w4svLinearMatrix_of_det_ne_zero hD hdet Δτ, Polynomial.IsRoot.def]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff (by norm_num : 4 ≠ 0), sub_eq_zero]
  rfl

end NonsingularSpectrum

/-! ### 3. Singular W4SV Spectrum (Lemma 4) -/

section SingularSpectrum

/-- For any full SVD `D` of a singular nonzero `2 × 2` matrix `J` (`J.det = 0`, `0 < sigmaPlus J`),
`w4svY D * J * w4svX D = Matrix.diagonal ![1, 0]`. -/
theorem w4svY_mul_J_mul_w4svX_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det = 0)
    (hs0 : 0 < sigmaPlus J) :
    w4svY D * J * w4svX D = Matrix.diagonal ![1, 0] := by
  have hs0' : D.s (0 : Fin 2) ≠ 0 := (fullSVD_s_zero_eq hD).symm ▸ hs0.ne'
  have hs1' : D.s (1 : Fin 2) = 0 :=
    (fullSVD_s_one_eq hD).trans (sigmaMinus_eq_zero_of_det_eq_zero hdet)
  calc w4svY D * J * w4svX D
      = (hatSigmaInv D * D.Uᵀ) * J * D.V := by
        rw [w4svY_eq_hatSigmaInv_mul_transpose hD, w4svX_def]
    _ = hatSigmaInv D * (D.Uᵀ * J * D.V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ![(D.s (0 : Fin 2))⁻¹, 1] *
          Matrix.diagonal ![D.s (0 : Fin 2), 0] := by
        rw [hatSigmaInv_of_sigmaMinus_eq_zero hs0' hs1', fullSVD_U_transpose_mul_J_mul_V hD, hs1']
    _ = Matrix.diagonal ![1, 0] := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hs0']

/-- When `J = 0` (`sigmaPlus J = 0`), `w4svY D * J * w4svX D = 0`. -/
theorem w4svY_mul_J_mul_w4svX_of_eq_zero {D : Matrix.FullSVD 2 2} :
    w4svY D * (0 : Matrix (Fin 2) (Fin 2) ℝ) * w4svX D = 0 := by
  simp

/-- Exact evaluation of the characteristic polynomial of `w4svLinearMatrix D J Δτ` when
`J.det = 0` and `0 < sigmaPlus J`:
`det(W - d I) = (1 - d) * (1 - 2 * Δτ - d) * (1 - Δτ - d) ^ 2`. -/
theorem eval_charpoly_w4svLinearMatrix_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det = 0)
    (hs0 : 0 < sigmaPlus J) (Δτ d : ℝ) :
    (w4svLinearMatrix D J Δτ).charpoly.eval d =
      (1 - d) * (1 - 2 * Δτ - d) * (1 - Δτ - d) ^ 2 := by
  rw [w4svLinearMatrix_def, eval_charpoly_w4LinearMatrix,
    w4svY_mul_J_mul_w4svX_of_det_eq_zero hD hdet hs0]
  have hdiag :
      ((1 - d) * (1 - 2 * Δτ - d)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Δτ ^ 2) • Matrix.diagonal ![1, 0] =
        Matrix.diagonal ![(1 - Δτ - d) ^ 2, (1 - d) * (1 - 2 * Δτ - d)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp; ring
    · simp
    · simp
    · simp
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact characteristic polynomial of `w4svLinearMatrix D J Δτ` when `J.det = 0` and
`0 < sigmaPlus J`. -/
theorem charpoly_w4svLinearMatrix_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det = 0)
    (hs0 : 0 < sigmaPlus J) (Δτ : ℝ) :
    (w4svLinearMatrix D J Δτ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 - 2 * Δτ)) *
        (Polynomial.X - Polynomial.C (1 - Δτ)) ^ 2 := by
  refine Polynomial.funext fun d ↦ ?_
  rw [eval_charpoly_w4svLinearMatrix_of_det_eq_zero hD hdet hs0 Δτ d]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  ring

/-- For every singular `2 × 2` matrix `J` (`J.det = 0`, including `J = 0`), `1` is a root of
`(w4svLinearMatrix D J Δτ).charpoly`. -/
theorem isRoot_charpoly_one_of_det_eq_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (D : Matrix.FullSVD 2 2) (hdet : J.det = 0) (Δτ : ℝ) :
    (w4svLinearMatrix D J Δτ).charpoly.IsRoot 1 := by
  rw [Polynomial.IsRoot.def, w4svLinearMatrix_def, eval_charpoly_w4LinearMatrix]
  have h1 : (1 - (1 : ℝ)) * (1 - 2 * Δτ - 1) = 0 := by ring
  rw [h1, zero_smul, zero_add]
  have hprod_det : (w4svY D * J * w4svX D).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul]
  rw [Matrix.det_smul, Fintype.card_fin, hprod_det, mul_zero]

/-- Explicit unit-eigenvalue eigenvector `Sum.elim (D.V.col 1) 0` for `w4svLinearMatrix D J Δτ`
whenever `J.det = 0`. -/
theorem w4svLinearMatrix_mulVec_one_eigenvector {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det = 0) (Δτ : ℝ) :
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (D.V.col 1) 0
    v ≠ 0 ∧ w4svLinearMatrix D J Δτ *ᵥ v = v := by
  intro v
  have hv_dot : D.V.col 1 ⬝ᵥ D.V.col 1 = 1 := by
    simpa [Matrix.one_apply] using Matrix.col_dotProduct_col_of_mem_orthogonalGroup hD.2.1 1 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcol : D.V.col 1 = 0 := by
      ext i
      exact congrFun h0 (Sum.inl i)
    rw [hcol, dotProduct_zero] at hv_dot
    norm_num at hv_dot
  refine ⟨hv_ne, ?_⟩
  have hJv : J *ᵥ D.V.col 1 = 0 := by
    rw [fullSVD_mulVec_col_V hD 1, fullSVD_s_one_eq hD, sigmaMinus_eq_zero_of_det_eq_zero hdet,
      zero_smul]
  ext x
  rcases x with i | i
  · simp [v, w4svLinearMatrix_def, w4LinearMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply]
  · simp only [v, Sum.elim_inr, w4svLinearMatrix_def, w4LinearMatrix_def, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hmul : ∑ j : Fin 2, ((Δτ • w4svY D) * J) i j * D.V.col 1 j =
        (((Δτ • w4svY D) * J) *ᵥ D.V.col 1) i := rfl
    rw [hmul, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_zero, Pi.zero_apply]

/-- Explicit counterexample refuting the simplified polynomial `(1 - d)(1 - Δτ - d)^3` for the
reduced singular W4SV determinant: for `J = Matrix.diagonal ![1, 0]`, `D = ⟨1, ![1, 0], 1⟩`,
`Δτ = 1 / 2`, and `d = 0`, `D.IsFullSVD J` and `J.det = 0`, yet the true characteristic polynomial
evaluates to `0` while `(1 - d)(1 - Δτ - d)^3 = 1 / 8`. -/
theorem lem4_proof_formula_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
    D.IsFullSVD J ∧ J.det = 0 ∧ 0 < sigmaPlus J ∧
      (w4svLinearMatrix D J (1 / 2)).charpoly.eval 0 = 0 ∧
      (1 - (0 : ℝ)) * (1 - (1 / 2 : ℝ) - 0) ^ 3 = (1 / 8 : ℝ) ∧
      (w4svLinearMatrix D J (1 / 2)).charpoly.eval 0 ≠
        (1 - (0 : ℝ)) * (1 - (1 / 2 : ℝ) - 0) ^ 3 := by
  intro J D
  have hD : D.IsFullSVD J := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [D]
    · fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
    · rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, J]
  have hdet : J.det = 0 := by simp [J]
  have hs0 : 0 < sigmaPlus J := by
    rw [← fullSVD_s_zero_eq hD]
    norm_num [D]
  have heval : (w4svLinearMatrix D J (1 / 2)).charpoly.eval 0 = 0 := by
    rw [eval_charpoly_w4svLinearMatrix_of_det_eq_zero hD hdet hs0 (1 / 2) 0]
    norm_num
  refine ⟨hD, hdet, hs0, heval, by norm_num, ?_⟩
  rw [heval]; norm_num

end SingularSpectrum

/-! ### 4. Two-Step Singular Increment and Alignment Condition (Proposition 2) -/

section TwoStepSingularIncrement

private lemma toEuclideanLin_mulVec_basis (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin Q w =
      w 0 • WithLp.toLp 2 (Q.col 0) + w 1 • WithLp.toLp 2 (Q.col 1) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.col_apply, mul_comm]

private lemma inner_toLp_col_eq_toEuclideanLin_transpose (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    inner ℝ (WithLp.toLp 2 (Q.col k)) v = (Matrix.toEuclideanLin Qᵀ) v k := by
  rw [PiLp.inner_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.col_apply, Matrix.transpose_apply]
  ring

private lemma inner_col_orth_self {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (k : Fin 2) :
    inner ℝ (WithLp.toLp 2 (Q.col k)) (WithLp.toLp 2 (Q.col k)) = 1 := by
  rw [PiLp.inner_apply]
  have h := Matrix.col_dotProduct_col_of_mem_orthogonalGroup hQ k k
  simpa [dotProduct, Matrix.one_apply, sq] using h

private lemma inner_col_orth_ne {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    inner ℝ (WithLp.toLp 2 (Q.col j)) (WithLp.toLp 2 (Q.col k)) = 0 := by
  rw [PiLp.inner_apply]
  have h := Matrix.col_dotProduct_col_of_mem_orthogonalGroup hQ j k
  simpa [dotProduct, Matrix.one_apply, hjk, mul_comm] using h

private lemma eq_sum_inner_col_of_orth {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    w = inner ℝ (WithLp.toLp 2 (Q.col 0)) w • WithLp.toLp 2 (Q.col 0) +
      inner ℝ (WithLp.toLp 2 (Q.col 1)) w • WithLp.toLp 2 (Q.col 1) := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ
  have h1 : w = Matrix.toEuclideanLin (Q * Qᵀ) w := by
    rw [hQQ]
    ext i
    simp [Matrix.toEuclideanLin]
  conv_lhs => rw [h1]
  have hmul : Matrix.toEuclideanLin (Q * Qᵀ) w =
      Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Qᵀ w) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, toEuclideanLin_mulVec_basis, inner_toLp_col_eq_toEuclideanLin_transpose,
    inner_toLp_col_eq_toEuclideanLin_transpose]

private lemma trig_increment_expand (Fnorm σ θ φ : ℝ) (vp vm : EuclideanSpace ℝ (Fin 2))
    (hσ : σ ≠ 0) :
    -((Fnorm * Real.cos θ / (4 * σ)) • (Real.cos φ • vp - Real.sin φ • vm)) -
      ((Fnorm * Real.sin θ / 4) • (Real.sin φ • vp + Real.cos φ • vm)) =
      -(Fnorm / (4 * σ) * (Real.cos θ * Real.cos φ + σ * Real.sin θ * Real.sin φ)) • vp +
      (Fnorm / (4 * σ) * (Real.cos θ * Real.sin φ - σ * Real.sin θ * Real.cos φ)) • vm := by
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hσ]
  ring

private lemma toEuclideanLin_diagonal_fin2 (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (Matrix.diagonal ![a, b]) v =
      WithLp.toLp 2 ![a * v 0, b * v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- At `Δτ = 1 / 2`, a single W4SV step sets `p^{(n+1)} = -(1/2) w4svY D_n (F x^{(n)})`. -/
theorem w4svStep_half_snd (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (w4svStep F J svd (1 / 2) z).2 =
      -(1 / 2 : ℝ) • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1) := by
  rw [w4svStep_snd]
  have h0 : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num
  rw [h0, zero_smul, zero_sub, neg_smul]

/-- For `Δτ = 1 / 2`, any `n : ℕ`, and `Dₙ = svd (J xₙ)` a full SVD of `J xₙ`, the two-step
position increment is `xₙ₊₂ - xₙ₊₁ = -(1 / 4) (Dₙ₊₁.V * hatSigmaInv Dₙ * Dₙ.Uᵀ) (F xₙ)`. -/
theorem w4svIter_two_step_increment_half
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1)) :
    let zn := w4svIter F J svd (1 / 2) z₀ n
    let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
    let zn2 := w4svIter F J svd (1 / 2) z₀ (n + 2)
    let Dn := svd (J zn.1)
    let Dn1 := svd (J zn1.1)
    zn2.1 - zn1.1 =
      -(1 / 4 : ℝ) •
        (Matrix.toEuclideanLin (Dn1.V * hatSigmaInv Dn * Dn.Uᵀ)) (F zn.1) := by
  intro zn zn1 zn2 Dn Dn1
  have hzn1 : zn1 = w4svStep F J svd (1 / 2) zn := w4svIter_succ F J svd (1 / 2) z₀ n
  have hzn2 : zn2 = w4svStep F J svd (1 / 2) zn1 := w4svIter_succ F J svd (1 / 2) z₀ (n + 1)
  have hdx : zn2.1 - zn1.1 = (1 / 2 : ℝ) • (Matrix.toEuclideanLin (w4svX Dn1)) zn1.2 := by
    rw [hzn2, w4svStep_fst]
    exact add_sub_cancel_left _ _
  have hp : zn1.2 = -(1 / 2 : ℝ) • (Matrix.toEuclideanLin (w4svY Dn)) (F zn.1) := by
    rw [hzn1, w4svStep_half_snd]
  rw [hdx, hp, map_smul, smul_smul, w4svX_def, w4svY_eq_hatSigmaInv_mul_transpose hDn]
  have h14 : (1 / 2 : ℝ) * -(1 / 2) = -(1 / 4) := by norm_num
  rw [h14]
  congr 1
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, WithLp.ofLp_toLp]
  dsimp only [Dn]
  rw [Matrix.mul_assoc]

/-- Singular-basis expansion of the two-step increment: when `(J xₙ).det = 0` and
`0 < sigmaPlus (J xₙ)` with full SVDs `Dₙ` at step `n` and `Dₙ₊₁` at step `n + 1`, the two-step
increment at `Δτ = 1 / 2` expands explicitly in `(v₊^{(n+1)}, v₋^{(n+1)})` and yields exact
inner products along the singular directions `v₊^{(n)}` and `v₋^{(n)}`. -/
theorem w4svIter_two_step_increment_singular_basis
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hdet : (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0)
    (hs0 : 0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1)) :
    let zn := w4svIter F J svd (1 / 2) z₀ n
    let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
    let zn2 := w4svIter F J svd (1 / 2) z₀ (n + 2)
    let Dn := svd (J zn.1)
    let Dn1 := svd (J zn1.1)
    let up := WithLp.toLp 2 (Dn.U.col 0)
    let um := WithLp.toLp 2 (Dn.U.col 1)
    let vp := WithLp.toLp 2 (Dn.V.col 0)
    let vm := WithLp.toLp 2 (Dn.V.col 1)
    let vp1 := WithLp.toLp 2 (Dn1.V.col 0)
    let vm1 := WithLp.toLp 2 (Dn1.V.col 1)
    let σ := sigmaPlus (J zn.1)
    let Δx := zn2.1 - zn1.1
    Δx = -(inner ℝ up (F zn.1) / (4 * σ)) • vp1 - (inner ℝ um (F zn.1) / 4) • vm1 ∧
    inner ℝ vp Δx =
      -((inner ℝ up (F zn.1) * inner ℝ vp vp1 + σ * inner ℝ um (F zn.1) * inner ℝ vp vm1) /
        (4 * σ)) ∧
    inner ℝ vm Δx =
      -((inner ℝ up (F zn.1) * inner ℝ vm vp1 + σ * inner ℝ um (F zn.1) * inner ℝ vm vm1) /
        (4 * σ)) := by
  intro zn zn1 zn2 Dn Dn1 up um vp vm vp1 vm1 σ Δx
  have hs0' : Dn.s (0 : Fin 2) ≠ 0 := (fullSVD_s_zero_eq hDn).symm ▸ hs0.ne'
  have hs1' : Dn.s (1 : Fin 2) = 0 :=
    (fullSVD_s_one_eq hDn).trans (sigmaMinus_eq_zero_of_det_eq_zero hdet)
  have hσ_eq : Dn.s (0 : Fin 2) = σ := fullSVD_s_zero_eq hDn
  have hinc := w4svIter_two_step_increment_half F J svd z₀ n hDn
  have hmat_mulVec :
      Matrix.toEuclideanLin (Dn1.V * hatSigmaInv Dn * Dn.Uᵀ) (F zn.1) =
        Matrix.toEuclideanLin Dn1.V
          (Matrix.toEuclideanLin (hatSigmaInv Dn) (Matrix.toEuclideanLin Dn.Uᵀ (F zn.1))) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hhat :
      Matrix.toEuclideanLin (hatSigmaInv Dn) (Matrix.toEuclideanLin Dn.Uᵀ (F zn.1)) =
        WithLp.toLp 2 ![σ⁻¹ * inner ℝ up (F zn.1), inner ℝ um (F zn.1)] := by
    rw [hatSigmaInv_of_sigmaMinus_eq_zero hs0' hs1', hσ_eq, toEuclideanLin_diagonal_fin2,
      ← inner_toLp_col_eq_toEuclideanLin_transpose, ← inner_toLp_col_eq_toEuclideanLin_transpose,
      one_mul]
  have hΔx_eq : Δx = -(inner ℝ up (F zn.1) / (4 * σ)) • vp1 - (inner ℝ um (F zn.1) / 4) • vm1 := by
    dsimp only [Δx]
    rw [hinc, hmat_mulVec, hhat, toEuclideanLin_mulVec_basis]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, neg_smul, smul_smul, vp1, vm1]
    rw [sub_eq_add_neg]
    congr 1
    · rw [← neg_smul]; congr 1; field_simp [hs0.ne']
    · rw [← neg_smul]; congr 1; ring
  have hσ_ne : σ ≠ 0 := hs0.ne'
  refine ⟨hΔx_eq, ?_, ?_⟩
  · rw [hΔx_eq, inner_sub_right, inner_smul_right, inner_smul_right]
    field_simp [hσ_ne]
    ring
  · rw [hΔx_eq, inner_sub_right, inner_smul_right, inner_smul_right]
    field_simp [hσ_ne]
    ring

/-- Coordinate-free orthogonal characterization of a nonzero `v₋^{(n)}`-increment at
`Δτ = 1 / 2`: for any singular `2 × 2` Jacobian `J xₙ` with `det (J xₙ) = 0` and
`0 < sigmaPlus (J xₙ)`, `inner ℝ v₋^{(n)} (xₙ₊₂ - xₙ₊₁) ≠ 0` holds without orientation-parity
restrictions on `Dₙ.V, Dₙ₊₁.V` if and only if
`⟪u₊^{(n)}, F xₙ⟫ ⟪v₋^{(n)}, v₊^{(n+1)}⟫ + σ₊^{(n)} ⟪u₋^{(n)}, F xₙ⟫ ⟪v₋^{(n)}, v₋^{(n+1)}⟫ ≠ 0`.
-/
theorem w4svIter_two_step_increment_inner_ne_zero
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hdet : (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0)
    (hs0 : 0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1)) :
    inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
        ((w4svIter F J svd (1 / 2) z₀ (n + 2)).1 - (w4svIter F J svd (1 / 2) z₀ (n + 1)).1) ≠ 0 ↔
      inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 0))
          (F (w4svIter F J svd (1 / 2) z₀ n).1) *
          inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
            (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 0)) +
        sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1) *
          inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 1))
            (F (w4svIter F J svd (1 / 2) z₀ n).1) *
          inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
            (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 1)) ≠ 0 := by
  obtain ⟨_, _, hvm_eq⟩ := w4svIter_two_step_increment_singular_basis F J svd z₀ n hDn hdet hs0
  rw [hvm_eq, neg_ne_zero, div_ne_zero_iff]
  exact and_iff_left (by positivity)

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have hb_le : b ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg a]
  by_cases ha : 0 ≤ a
  · refine ⟨Real.arcsin b, ?_, Real.sin_arcsin hb_le.1 hb_le.2⟩
    have hcos_nonneg : 0 ≤ Real.cos (Real.arcsin b) := Real.cos_arcsin_nonneg b
    have hsin_eq : Real.sin (Real.arcsin b) = b := Real.sin_arcsin hb_le.1 hb_le.2
    have hsq : Real.cos (Real.arcsin b) ^ 2 + Real.sin (Real.arcsin b) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    rw [hsin_eq] at hsq
    nlinarith
  · push Not at ha
    refine ⟨Real.pi - Real.arcsin b, ?_, ?_⟩
    · rw [Real.cos_pi_sub]
      have hcos_nonneg : 0 ≤ Real.cos (Real.arcsin b) := Real.cos_arcsin_nonneg b
      have hsin_eq : Real.sin (Real.arcsin b) = b := Real.sin_arcsin hb_le.1 hb_le.2
      have hsq : Real.cos (Real.arcsin b) ^ 2 + Real.sin (Real.arcsin b) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      rw [hsin_eq] at hsq
      nlinarith
    · rw [Real.sin_pi_sub]
      exact Real.sin_arcsin hb_le.1 hb_le.2

/-- Existence of planar rotation angles `(θ, φ)` parameterizing `Fval` in `(Dₙ.U.col 0, Dₙ.U.col 1)`
and `Dₙ₊₁.V` relative to `Dₙ.V` whenever `Dₙ.V` and `Dₙ₊₁.V` share the same determinant sign. -/
theorem exists_angles_of_isFullSVD_of_det_eq {J₀ J₁ : Matrix (Fin 2) (Fin 2) ℝ}
    {Dn Dn1 : Matrix.FullSVD 2 2} (hDn : Dn.IsFullSVD J₀) (hDn1 : Dn1.IsFullSVD J₁)
    (hdetV : Dn1.V.det = Dn.V.det) (Fval : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ φ : ℝ,
      inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) Fval = ‖Fval‖ * Real.cos θ ∧
      inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) Fval = ‖Fval‖ * Real.sin θ ∧
      WithLp.toLp 2 (Dn1.V.col 0) =
        Real.cos φ • WithLp.toLp 2 (Dn.V.col 0) - Real.sin φ • WithLp.toLp 2 (Dn.V.col 1) ∧
      WithLp.toLp 2 (Dn1.V.col 1) =
        Real.sin φ • WithLp.toLp 2 (Dn.V.col 0) + Real.cos φ • WithLp.toLp 2 (Dn.V.col 1) := by
  have hθ : ∃ θ : ℝ,
      inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) Fval = ‖Fval‖ * Real.cos θ ∧
      inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) Fval = ‖Fval‖ * Real.sin θ := by
    by_cases hF0 : Fval = 0
    · refine ⟨0, ?_, ?_⟩ <;> simp [hF0]
    · have hnorm_ne : ‖Fval‖ ≠ 0 := norm_ne_zero_iff.mpr hF0
      set u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Dn.U.col 0)
      set u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Dn.U.col 1)
      have hparseval : (inner ℝ u0 Fval) ^ 2 + (inner ℝ u1 Fval) ^ 2 = ‖Fval‖ ^ 2 := by
        have hi0 : inner ℝ u0 Fval = Dn.U 0 0 * Fval 0 + Dn.U 1 0 * Fval 1 := by
          simp [u0, PiLp.inner_apply, Fin.sum_univ_two]; ring
        have hi1 : inner ℝ u1 Fval = Dn.U 0 1 * Fval 0 + Dn.U 1 1 * Fval 1 := by
          simp [u1, PiLp.inner_apply, Fin.sum_univ_two]; ring
        rw [hi0, hi1, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
        have hid :
            (Dn.U 0 0 * Fval 0 + Dn.U 1 0 * Fval 1) ^ 2 +
              (Dn.U 0 1 * Fval 0 + Dn.U 1 1 * Fval 1) ^ 2 =
            (Dn.U 0 0 ^ 2 + Dn.U 0 1 ^ 2) * Fval 0 ^ 2 +
              (Dn.U 1 0 ^ 2 + Dn.U 1 1 ^ 2) * Fval 1 ^ 2 +
              2 * (Dn.U 0 0 * Dn.U 1 0 + Dn.U 0 1 * Dn.U 1 1) * Fval 0 * Fval 1 := by ring
        have hU_mul_T : Dn.U * Dn.Uᵀ = 1 := fullSVD_U_mul_transpose_self hDn
        have hR00 : Dn.U 0 0 ^ 2 + Dn.U 0 1 ^ 2 = 1 := by
          have h := congrFun (congrFun hU_mul_T 0) 0
          simp [Matrix.mul_apply, Fin.sum_univ_two] at h; nlinarith
        have hR11 : Dn.U 1 0 ^ 2 + Dn.U 1 1 ^ 2 = 1 := by
          have h := congrFun (congrFun hU_mul_T 1) 1
          simp [Matrix.mul_apply, Fin.sum_univ_two] at h; nlinarith
        have hR01 : Dn.U 0 0 * Dn.U 1 0 + Dn.U 0 1 * Dn.U 1 1 = 0 := by
          have h := congrFun (congrFun hU_mul_T 0) 1
          simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
        rw [hid, hR00, hR11, hR01]
        ring
      have hab : (inner ℝ u0 Fval / ‖Fval‖) ^ 2 + (inner ℝ u1 Fval / ‖Fval‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hparseval, div_self (pow_ne_zero 2 hnorm_ne)]
      obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hab
      refine ⟨θ, ?_, ?_⟩
      · rw [hcos, mul_div_cancel₀ _ hnorm_ne]
      · rw [hsin, mul_div_cancel₀ _ hnorm_ne]
  have hφ : ∃ φ : ℝ,
      WithLp.toLp 2 (Dn1.V.col 0) =
        Real.cos φ • WithLp.toLp 2 (Dn.V.col 0) - Real.sin φ • WithLp.toLp 2 (Dn.V.col 1) ∧
      WithLp.toLp 2 (Dn1.V.col 1) =
        Real.sin φ • WithLp.toLp 2 (Dn.V.col 0) + Real.cos φ • WithLp.toLp 2 (Dn.V.col 1) := by
    let R : Matrix (Fin 2) (Fin 2) ℝ := Dn.Vᵀ * Dn1.V
    have hV_orth : Dn.Vᵀ * Dn.V = 1 := fullSVD_V_transpose_mul_self hDn
    have hV_mul_T : Dn.V * Dn.Vᵀ = 1 := fullSVD_V_mul_transpose_self hDn
    have hV1_orth : Dn1.Vᵀ * Dn1.V = 1 := fullSVD_V_transpose_mul_self hDn1
    have hR_orth : Rᵀ * R = 1 := by
      calc (Dn.Vᵀ * Dn1.V)ᵀ * (Dn.Vᵀ * Dn1.V)
          = Dn1.Vᵀ * (Dn.V * Dn.Vᵀ) * Dn1.V := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
                Matrix.mul_assoc Dn1.Vᵀ]
        _ = 1 := by rw [hV_mul_T, Matrix.mul_one, hV1_orth]
    have hVdet_sq : Dn.V.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hV_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      nlinarith
    have hR_det : R.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_transpose, hdetV, ← sq, hVdet_sq]
    have hR00 : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
      have h := congrFun (congrFun hR_orth 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; nlinarith
    have hR11 : R 0 1 ^ 2 + R 1 1 ^ 2 = 1 := by
      have h := congrFun (congrFun hR_orth 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; nlinarith
    have hR01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 := by
      have h := congrFun (congrFun hR_orth 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hdet2 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hR_det
    have hdiag : R 1 1 = R 0 0 ∧ R 0 1 = -R 1 0 := by
      have hsq_sum : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
      have h1 : R 0 0 - R 1 1 = 0 := by
        nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
      have h2 : R 0 1 + R 1 0 = 0 := by
        nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
      exact ⟨by linarith, by linarith⟩
    have hR00_neg : R 0 0 ^ 2 + (-R 1 0) ^ 2 = 1 := by
      linarith [hR00, show (-R 1 0) ^ 2 = R 1 0 ^ 2 by ring]
    obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hR00_neg
    have hVR : Dn.V * R = Dn1.V := by
      dsimp only [R]; rw [← Matrix.mul_assoc, hV_mul_T, Matrix.one_mul]
    refine ⟨φ, ?_, ?_⟩
    · ext i
      have hcol := congrFun (congrFun hVR i) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hcol
      simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.col_apply, smul_eq_mul, hcos, hsin]
      linarith
    · ext i
      have hcol := congrFun (congrFun hVR i) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hcol
      rw [hdiag.1, hdiag.2] at hcol
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.col_apply, smul_eq_mul, hcos, hsin]
      linarith
  obtain ⟨θ, h1, h2⟩ := hθ
  obtain ⟨φ, h3, h4⟩ := hφ
  exact ⟨θ, φ, h1, h2, h3, h4⟩

/-- Trigonometric expansion of the two-step singular increment: under angle parameterizations `θ`
(between `F xₙ` and `u₊^{(n)}`) and `φ` (between `v₊^{(n)}` and `v₊^{(n+1)}`), the two-step
increment at `Δτ = 1 / 2` expands explicitly in `(v₊^{(n)}, v₋^{(n)})`. -/
theorem w4svIter_two_step_increment_trig
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hdet : (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0)
    (hs0 : 0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (θ φ : ℝ)
    (hFu : inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 0))
        (F (w4svIter F J svd (1 / 2) z₀ n).1) =
      ‖F (w4svIter F J svd (1 / 2) z₀ n).1‖ * Real.cos θ)
    (hFum : inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 1))
        (F (w4svIter F J svd (1 / 2) z₀ n).1) =
      ‖F (w4svIter F J svd (1 / 2) z₀ n).1‖ * Real.sin θ)
    (hvp : WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 0) =
      Real.cos φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 0) -
        Real.sin φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
    (hvm : WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 1) =
      Real.sin φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 0) +
        Real.cos φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1)) :
    let zn := w4svIter F J svd (1 / 2) z₀ n
    let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
    let zn2 := w4svIter F J svd (1 / 2) z₀ (n + 2)
    let Dn := svd (J zn.1)
    let vp := WithLp.toLp 2 (Dn.V.col 0)
    let vm := WithLp.toLp 2 (Dn.V.col 1)
    let σ := sigmaPlus (J zn.1)
    let Fnorm := ‖F zn.1‖
    let Δx := zn2.1 - zn1.1
    Δx =
      -(Fnorm / (4 * σ) * (Real.cos θ * Real.cos φ + σ * Real.sin θ * Real.sin φ)) • vp +
      (Fnorm / (4 * σ) * (Real.cos θ * Real.sin φ - σ * Real.sin θ * Real.cos φ)) • vm ∧
    inner ℝ vp Δx =
      -(Fnorm / (4 * σ) * (Real.cos θ * Real.cos φ + σ * Real.sin θ * Real.sin φ)) ∧
    inner ℝ vm Δx =
      Fnorm / (4 * σ) * (Real.cos θ * Real.sin φ - σ * Real.sin θ * Real.cos φ) := by
  intro zn zn1 zn2 Dn vp vm σ Fnorm Δx
  obtain ⟨hΔx, _, _⟩ := w4svIter_two_step_increment_singular_basis F J svd z₀ n hDn hdet hs0
  have hvp_dot : inner ℝ vp vp = 1 := inner_col_orth_self hDn.2.1 0
  have hvm_dot : inner ℝ vm vm = 1 := inner_col_orth_self hDn.2.1 1
  have hvpm_dot : inner ℝ vp vm = 0 := inner_col_orth_ne hDn.2.1 (by decide)
  have hvmp_dot : inner ℝ vm vp = 0 := inner_col_orth_ne hDn.2.1 (by decide)
  have hΔx_trig :
      Δx =
        -(Fnorm / (4 * σ) * (Real.cos θ * Real.cos φ + σ * Real.sin θ * Real.sin φ)) • vp +
        (Fnorm / (4 * σ) * (Real.cos θ * Real.sin φ - σ * Real.sin θ * Real.cos φ)) • vm := by
    have h1 : Δx =
        -((Fnorm * Real.cos θ / (4 * σ)) • (Real.cos φ • vp - Real.sin φ • vm)) -
          ((Fnorm * Real.sin θ / 4) • (Real.sin φ • vp + Real.cos φ • vm)) := by
      dsimp only [Δx, Fnorm, σ, vp, vm, zn, Dn]
      rw [hΔx, hFu, hFum, hvp, hvm]
      simp only [neg_smul]
    exact h1.trans (trig_increment_expand Fnorm σ θ φ vp vm hs0.ne')
  refine ⟨hΔx_trig, ?_, ?_⟩
  · rw [hΔx_trig, inner_add_right, inner_smul_right, inner_smul_right, hvp_dot, hvpm_dot,
      mul_one, mul_zero, add_zero]
  · rw [hΔx_trig, inner_add_right, inner_smul_right, inner_smul_right, hvmp_dot, hvm_dot,
      mul_zero, mul_one, zero_add]

/-- For `σ > 0` and `Fnorm ≠ 0`, the `v₋^{(n)}` coefficient
`Fnorm / (4 * σ) * (cos θ * sin φ - σ * sin θ * cos φ)` vanishes if and only if either
`(cos θ = 0 ∧ cos φ = 0)` or `(cos θ ≠ 0 ∧ cos φ ≠ 0 ∧ tan φ = σ * tan θ)`. -/
theorem w4sv_singular_alignment_iff {σ Fnorm θ φ : ℝ} (hσ : 0 < σ) (hF : Fnorm ≠ 0) :
    Fnorm / (4 * σ) * (Real.cos θ * Real.sin φ - σ * Real.sin θ * Real.cos φ) = 0 ↔
      (Real.cos θ = 0 ∧ Real.cos φ = 0) ∨
      (Real.cos θ ≠ 0 ∧ Real.cos φ ≠ 0 ∧ Real.tan φ = σ * Real.tan θ) := by
  have hpref : Fnorm / (4 * σ) ≠ 0 := div_ne_zero hF (by positivity)
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero]
  by_cases hct : Real.cos θ = 0 <;> by_cases hcp : Real.cos φ = 0
  · simp [hct, hcp]
  · have hst : Real.sin θ ≠ 0 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [hct] at h
      norm_num at h
      rcases h with h | h <;> rw [h] <;> norm_num
    simp only [hct, zero_mul, hcp, false_and, ne_eq, not_true_eq_false]
    constructor
    · intro h
      have : σ * Real.sin θ * Real.cos φ = 0 := h.symm
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hσ.ne'
        · exact absurd h2 hst
      · exact absurd h1 hcp
    · intro h; simp at h
  · have hsp : Real.sin φ ≠ 0 := by
      have h := Real.sin_sq_add_cos_sq φ
      rw [hcp] at h
      norm_num at h
      rcases h with h | h <;> rw [h] <;> norm_num
    simp only [hcp, mul_zero, hct, false_and, ne_eq, not_true_eq_false, false_or]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hct
      · exact absurd h1 hsp
    · intro h; simp at h
  · simp only [hct, hcp, and_self, false_or, ne_eq, not_false_eq_true, true_and]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    constructor
    · intro h
      field_simp [hcp, hct]
      linarith
    · intro h
      field_simp [hcp, hct] at h
      linarith

/-- Modulo-`π` arctangent formulation of alignment condition (ii) (`\label{eq:condition}`,
line 609): whenever `Real.cos φ ≠ 0`, `Real.tan φ = σ * Real.tan θ` holds if and only if
`φ = Real.arctan (σ * Real.tan θ) + k * Real.pi` for some integer `k : ℤ`. -/
theorem w4sv_singular_alignment_arctan_iff {σ θ φ : ℝ} (hcp : Real.cos φ ≠ 0) :
    Real.tan φ = σ * Real.tan θ ↔
      ∃ k : ℤ, φ = Real.arctan (σ * Real.tan θ) + k * Real.pi := by
  let α : ℝ := Real.arctan (σ * Real.tan θ)
  have htanα : Real.tan α = σ * Real.tan θ := Real.tan_arctan _
  have hcosα : Real.cos α ≠ 0 := (Real.cos_arctan_pos _).ne'
  constructor
  · intro htan
    have htan_eq : Real.tan φ = Real.tan α := htan.trans htanα.symm
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_eq
    have hsin_sub : Real.sin (φ - α) = 0 := by
      rw [Real.sin_sub]
      field_simp [hcp, hcosα] at htan_eq
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    rw [Real.tan_add_int_mul_pi, htanα]

/-- For any singular `2 × 2` Jacobian (`J xₙ` with `det = 0` and `0 < σ₊`), nonzero residual
`F xₙ ≠ 0`, and full SVD `Dₙ`, there exists an orthogonal right-singular matrix
`Vₙ₊₁ ∈ orthogonalGroup (Fin 2) ℝ` (explicitly `Dₙ.V` rotated by angle `0` or `π / 4`) such that
the resulting two-step increment `-(1/4) Vₙ₊₁ \hat\Sigmaₙ⁻¹ Dₙ.Uᵀ F xₙ` has strictly nonzero inner
products with both `v₊^{(n)}` and `v₋^{(n)}`. -/
theorem w4sv_singular_generic_nonaligned {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix.FullSVD 2 2} (hD : D.IsFullSVD J) (hdet : J.det = 0)
    (hs0 : 0 < sigmaPlus J) {Fval : EuclideanSpace ℝ (Fin 2)} (hF : Fval ≠ 0) :
    ∃ V₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      let Δx := -(1 / 4 : ℝ) •
        (Matrix.toEuclideanLin (V₁ * hatSigmaInv D * D.Uᵀ)) Fval
      inner ℝ (WithLp.toLp 2 (D.V.col 0)) Δx ≠ 0 ∧
      inner ℝ (WithLp.toLp 2 (D.V.col 1)) Δx ≠ 0 := by
  let up := WithLp.toLp 2 (D.U.col 0)
  let um := WithLp.toLp 2 (D.U.col 1)
  let vp := WithLp.toLp 2 (D.V.col 0)
  let vm := WithLp.toLp 2 (D.V.col 1)
  let a : ℝ := inner ℝ up Fval
  let b : ℝ := inner ℝ um Fval
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hab
    have hF_exp := eq_sum_inner_col_of_orth hD.1 Fval
    have ha0 : inner ℝ up Fval = 0 := hab.1
    have hb0 : inner ℝ um Fval = 0 := hab.2
    rw [show WithLp.toLp 2 (D.U.col 0) = up from rfl,
      show WithLp.toLp 2 (D.U.col 1) = um from rfl,
      ha0, hb0, zero_smul, zero_smul, add_zero] at hF_exp
    exact hF hF_exp
  have hs0' : D.s (0 : Fin 2) ≠ 0 := (fullSVD_s_zero_eq hD).symm ▸ hs0.ne'
  have hs1' : D.s (1 : Fin 2) = 0 :=
    (fullSVD_s_one_eq hD).trans (sigmaMinus_eq_zero_of_det_eq_zero hdet)
  have hσ_eq : D.s (0 : Fin 2) = sigmaPlus J := fullSVD_s_zero_eq hD
  have hvp_dot : inner ℝ vp vp = 1 := inner_col_orth_self hD.2.1 0
  have hvm_dot : inner ℝ vm vm = 1 := inner_col_orth_self hD.2.1 1
  have hvpm_dot : inner ℝ vp vm = 0 := inner_col_orth_ne hD.2.1 (by decide)
  have hvmp_dot : inner ℝ vm vp = 0 := inner_col_orth_ne hD.2.1 (by decide)
  have hcompute : ∀ (V₁ : Matrix (Fin 2) (Fin 2) ℝ),
      -(1 / 4 : ℝ) • (Matrix.toEuclideanLin (V₁ * hatSigmaInv D * D.Uᵀ)) Fval =
        -(a / (4 * sigmaPlus J)) • WithLp.toLp 2 (V₁.col 0) -
        (b / 4) • WithLp.toLp 2 (V₁.col 1) := by
    intro V₁
    have hhat :
        Matrix.toEuclideanLin (hatSigmaInv D) (Matrix.toEuclideanLin D.Uᵀ Fval) =
          WithLp.toLp 2 ![(sigmaPlus J)⁻¹ * a, b] := by
      rw [hatSigmaInv_of_sigmaMinus_eq_zero hs0' hs1', hσ_eq, toEuclideanLin_diagonal_fin2,
        ← inner_toLp_col_eq_toEuclideanLin_transpose, ← inner_toLp_col_eq_toEuclideanLin_transpose,
        one_mul]
    have hmul :
        Matrix.toEuclideanLin (V₁ * hatSigmaInv D * D.Uᵀ) Fval =
          Matrix.toEuclideanLin V₁
            (Matrix.toEuclideanLin (hatSigmaInv D) (Matrix.toEuclideanLin D.Uᵀ Fval)) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, hhat, toEuclideanLin_mulVec_basis]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
    rw [sub_eq_add_neg]
    congr 1
    · congr 1; field_simp [hs0.ne']
    · rw [← neg_smul]; congr 1; ring
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rcases hab_ne with h | h
      · exact absurd ha h
      · exact h
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => √2 / 2 | 0, 1 => √2 / 2 | 1, 0 => -(√2 / 2) | 1, 1 => √2 / 2
    have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        norm_num
    let V₁ : Matrix (Fin 2) (Fin 2) ℝ := D.V * R
    have hV₁ : V₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
      Submonoid.mul_mem _ hD.2.1 hR
    refine ⟨V₁, hV₁, ?_⟩
    dsimp only
    rw [hcompute V₁, ha, zero_div, neg_zero, zero_smul, zero_sub]
    have hcol1 : WithLp.toLp 2 (V₁.col 1) = (√2 / 2) • vp + (√2 / 2) • vm := by
      ext i
      simp [V₁, R, vp, vm, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hcol1]
    have hs2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
    constructor
    · rw [inner_neg_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        hvp_dot, hvpm_dot, mul_one, mul_zero, add_zero]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hb (by norm_num)) hs2)
    · rw [inner_neg_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        hvmp_dot, hvm_dot, mul_zero, mul_one, zero_add]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hb (by norm_num)) hs2)
  · by_cases hb : b = 0
    · let R : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => √2 / 2 | 0, 1 => √2 / 2 | 1, 0 => -(√2 / 2) | 1, 1 => √2 / 2
      have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff']
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
          norm_num
      let V₁ : Matrix (Fin 2) (Fin 2) ℝ := D.V * R
      have hV₁ : V₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
        Submonoid.mul_mem _ hD.2.1 hR
      refine ⟨V₁, hV₁, ?_⟩
      dsimp only
      rw [hcompute V₁, hb, zero_div, zero_smul, sub_zero]
      have hcol0 : WithLp.toLp 2 (V₁.col 0) = (√2 / 2) • vp - (√2 / 2) • vm := by
        ext i
        simp [V₁, R, vp, vm, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
        ring
      rw [hcol0]
      have hs2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
      have ha4 : a / (4 * sigmaPlus J) ≠ 0 := div_ne_zero ha (by positivity)
      constructor
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hvp_dot, hvpm_dot, mul_one, mul_zero, sub_zero, neg_mul, neg_ne_zero]
        exact mul_ne_zero ha4 hs2
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hvmp_dot, hvm_dot, mul_zero, mul_one, zero_sub, mul_neg, neg_mul, neg_neg]
        exact mul_ne_zero ha4 hs2
    · refine ⟨D.V, hD.2.1, ?_⟩
      dsimp only
      rw [hcompute D.V]
      have ha4 : a / (4 * sigmaPlus J) ≠ 0 := div_ne_zero ha (by positivity)
      have hb4 : b / 4 ≠ 0 := div_ne_zero hb (by norm_num)
      constructor
      · rw [inner_sub_right, inner_smul_right, inner_smul_right,
          show WithLp.toLp 2 (D.V.col 0) = vp from rfl,
          show WithLp.toLp 2 (D.V.col 1) = vm from rfl,
          hvp_dot, hvpm_dot, mul_one, mul_zero, sub_zero, neg_ne_zero]
        exact ha4
      · rw [inner_sub_right, inner_smul_right, inner_smul_right,
          show WithLp.toLp 2 (D.V.col 0) = vp from rfl,
          show WithLp.toLp 2 (D.V.col 1) = vm from rfl,
          hvmp_dot, hvm_dot, mul_zero, mul_one, zero_sub, neg_ne_zero]
        exact hb4

end TwoStepSingularIncrement

end Papers.arxiv_2204_09941
