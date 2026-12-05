module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v1), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2212_04587.LinearGaussianDefs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear-Gaussian Matrix Algebra and Quadratic Functionals (`arXiv:2212.04587`)

Matrix positivity, Woodbury and Hua covariance identities, quadratic functional completions of
the square, and algebraic MUD/MAP characterizations for Section 4.1,
Section 4.3, Theorem 4.1, and Appendix A of Michael
Pilosov, Carlos del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter
Estimation with Maximal Updated Densities* (`arXiv:2212.04587`,
`main.tex`). All results in this module rely only on standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_04587.posDef_predCov`,
  `Papers.arxiv_2212_04587.posDef_predCov_of_rank_eq`: positive definiteness of `predCov`.
* `Papers.arxiv_2212_04587.dciFunctional_eq_effectiveReg`,
  `Papers.arxiv_2212_04587.effectiveRegularization_posSemidef`,
  `Papers.arxiv_2212_04587.effectiveRegularization_mul_initCov_mul_transpose`,
  `Papers.arxiv_2212_04587.effectiveRegularization_eq_zero_of_rank_eq`: properties of
  `effectiveRegularization`.
* `Papers.arxiv_2212_04587.posDef_mapCov`,
  `Papers.arxiv_2212_04587.mapCov_eq_woodbury`,
  `Papers.arxiv_2212_04587.tikhonovFunctional_eq_mahalanobisForm_mapCov`,
  `Papers.arxiv_2212_04587.isUniqueMin_tikhonovFunctional`: Bayesian MAP covariance and
  Tikhonov minimization.
* `Papers.arxiv_2212_04587.updatedCov_eq_inv_add_effectiveReg`,
  `Papers.arxiv_2212_04587.posDef_effectiveReg_add_pullback`,
  `Papers.arxiv_2212_04587.posDef_updatedCov`,
  `Papers.arxiv_2212_04587.updatedCov_eq_hua_woodbury`,
  `Papers.arxiv_2212_04587.det_updatedCov_eq`,
  `Papers.arxiv_2212_04587.mudPoint_eq_updatedCov_alt`,
  `Papers.arxiv_2212_04587.qoiAffine_mudPoint`,
  `Papers.arxiv_2212_04587.mudPoint_eq_inv_sub`,
  `Papers.arxiv_2212_04587.updatedCov_eq_inv_mul_transpose_inv`,
  `Papers.arxiv_2212_04587.dciFunctional_eq_mahalanobisForm_updatedCov`: updated covariance,
  Hua-Woodbury identity, and DCI quadratic form.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### Matrix Positivity, Woodbury/Hua Identities, and Quadratic Functionals -/

section MatrixAndFunctionalTheorems

section QuadHelpers
variable {k : ℕ}
private lemma posDef_det_isUnit {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
private lemma inner_toEuclideanLin_symm {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin k)) : ⟪P.toEuclideanLin x, y⟫ = ⟪x, P.toEuclideanLin y⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]
private lemma matrixQuadForm_sub_left (M N : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    matrixQuadForm (M - N) x = matrixQuadForm M x - matrixQuadForm N x := by
  simp only [matrixQuadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
private lemma matrixQuadForm_add_left (M N : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    matrixQuadForm (M + N) x = matrixQuadForm M x + matrixQuadForm N x := by
  simp only [matrixQuadForm_def, map_add, LinearMap.add_apply, inner_add_right]
private lemma matrixQuadForm_complete_square {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsHermitian)
    (x d : EuclideanSpace ℝ (Fin k)) : matrixQuadForm P (x - d) =
      matrixQuadForm P x - 2 * ⟪x, P.toEuclideanLin d⟫ + matrixQuadForm P d := by
  have hsym : ⟪d, P.toEuclideanLin x⟫ = ⟪x, P.toEuclideanLin d⟫ := by
    rw [real_inner_comm]; exact inner_toEuclideanLin_symm hP x d
  rw [matrixQuadForm_def, matrixQuadForm_def, matrixQuadForm_def, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, hsym]; ring
end QuadHelpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
private lemma matrixQuadForm_toEuclideanLin {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    matrixQuadForm M (A.toEuclideanLin x) = matrixQuadForm (Aᵀ * M * A) x := by
  rw [matrixQuadForm_def, matrixQuadForm_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.inner_toEuclideanLin_toEuclideanLin A M x

private lemma quad_obs_complete_square {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    {R : Matrix (Fin p) (Fin p) ℝ} (hP : (Aᵀ * S_obs⁻¹ * A + R).PosDef)
    {d : EuclideanSpace ℝ (Fin p)}
    (hPd : (Aᵀ * S_obs⁻¹ * A + R).toEuclideanLin d =
      (Aᵀ * S_obs⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀))
    (z : EuclideanSpace ℝ (Fin p)) :
    mahalanobisForm S_obs (qoiAffine A b z - y) + matrixQuadForm R (z - lam₀) =
      matrixQuadForm (Aᵀ * S_obs⁻¹ * A + R) (z - (lam₀ + d)) +
        (mahalanobisForm S_obs (y - b - A.toEuclideanLin lam₀) -
          matrixQuadForm (Aᵀ * S_obs⁻¹ * A + R) d) := by
  set r := y - b - A.toEuclideanLin lam₀
  have hsym₁ : ⟪A.toEuclideanLin (z - lam₀), S_obs⁻¹.toEuclideanLin r⟫ =
      ⟪z - lam₀, (Aᵀ * S_obs⁻¹).toEuclideanLin r⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_mul_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [show qoiAffine A b z - y = A.toEuclideanLin (z - lam₀) - r by
      simp only [qoiAffine_apply, map_sub, r]; abel,
    mahalanobisForm_def, map_sub S_obs⁻¹.toEuclideanLin, inner_sub_left, inner_sub_right,
    inner_sub_right, hsym₁, show ⟪r, S_obs⁻¹.toEuclideanLin (A.toEuclideanLin (z - lam₀))⟫ =
      ⟪z - lam₀, (Aᵀ * S_obs⁻¹).toEuclideanLin r⟫ by
      rw [real_inner_comm, inner_toEuclideanLin_symm hS_obs.inv.isHermitian, hsym₁],
    show ⟪A.toEuclideanLin (z - lam₀), S_obs⁻¹.toEuclideanLin (A.toEuclideanLin (z - lam₀))⟫ =
      matrixQuadForm (Aᵀ * S_obs⁻¹ * A) (z - lam₀) by
      rw [← matrixQuadForm_def, matrixQuadForm_toEuclideanLin],
    show z - (lam₀ + d) = (z - lam₀) - d by abel,
    matrixQuadForm_complete_square hP.isHermitian (z - lam₀) d, hPd, matrixQuadForm_add_left,
    mahalanobisForm_def]; ring

/-- If `A.vecMul` is injective and `S_init` is positive definite, then `predCov A S_init` is
positive definite. -/
theorem posDef_predCov {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : Function.Injective A.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) : (predCov A S_init).PosDef := by
  rw [predCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact hS.mul_mul_conjTranspose_same hA

/-- Positive definiteness of `predCov A S_init` under full row rank `A.rank = m`. -/
theorem posDef_predCov_of_rank_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) : (predCov A S_init).PosDef :=
  posDef_predCov ((Matrix.rank_eq_card_iff_vecMul_injective A).mp (by simpa using hA)) hS

/-- Alternative form of `dciFunctional` via `effectiveRegularization`. -/
theorem dciFunctional_eq_effectiveReg {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (S_obs : Matrix (Fin m) (Fin m) ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    dciFunctional A b lam₀ S_init y S_obs lam = mahalanobisForm S_obs (qoiAffine A b lam - y) +
      matrixQuadForm (effectiveRegularization A S_init) (lam - lam₀) := by
  rw [dciFunctional_apply, tikhonovFunctional_apply,
    show qoiAffine A b lam - qoiAffine A b lam₀ = A.toEuclideanLin (lam - lam₀) by
      simp only [qoiAffine_apply, map_sub]; abel]
  simp_rw [mahalanobisForm_eq_matrixQuadForm_inv]
  rw [matrixQuadForm_toEuclideanLin, effectiveRegularization_def, matrixQuadForm_sub_left]; ring

/-- Positive semidefiniteness of `effectiveRegularization A S_init` under full row rank
`A.rank = m` and positive definiteness `S_init.PosDef`. -/
theorem effectiveRegularization_posSemidef {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    (effectiveRegularization A S_init).PosSemidef := by
  have hpred := posDef_predCov_of_rank_eq hA hS_init
  let _ : Invertible S_init⁻¹ := hS_init.inv.isUnit.invertible
  let _ : Invertible (predCov A S_init) := hpred.isUnit.invertible
  have hblk : (Matrix.fromBlocks S_init⁻¹ Aᵀ A (predCov A S_init)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      (Matrix.PosDef.fromBlocks₁₁ Aᵀ (predCov A S_init) hS_init.inv).mpr (by
        rw [Matrix.nonsing_inv_nonsing_inv S_init (posDef_det_isUnit hS_init), predCov_def,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, sub_self]
        exact Matrix.PosSemidef.zero)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    effectiveRegularization_def] using (Matrix.PosDef.fromBlocks₂₂ S_init⁻¹ Aᵀ hpred).mp hblk

/-- Annihilation identity `effectiveRegularization A S_init * (S_init * Aᵀ) = 0` under full row
rank `A.rank = m` and `S_init.PosDef`. -/
theorem effectiveRegularization_mul_initCov_mul_transpose {m p : ℕ}
    {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    effectiveRegularization A S_init * (S_init * Aᵀ) = 0 := by
  have hpi := Matrix.nonsing_inv_mul _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))
  rw [effectiveRegularization_def, Matrix.sub_mul, ← Matrix.mul_assoc S_init⁻¹ S_init,
    Matrix.nonsing_inv_mul _ (posDef_det_isUnit hS_init), Matrix.one_mul,
    show Aᵀ * (predCov A S_init)⁻¹ * A * (S_init * Aᵀ) =
      Aᵀ * ((predCov A S_init)⁻¹ * predCov A S_init) by
      simp only [Matrix.mul_assoc, predCov_def],
    hpi, Matrix.mul_one, sub_self]

private lemma square_det_isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.rank = p) :
    IsUnit A.det ∧ IsUnit Aᵀ.det := by
  have h : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp
      ((Matrix.rank_eq_card_iff_mulVec_injective A).mp (by simpa using hA)))
  exact ⟨h, by simpa using h⟩

private lemma square_gain_eq_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.rank = p)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    S_init * Aᵀ * (predCov A S_init)⁻¹ = A⁻¹ ∧ (predCov A S_init)⁻¹ * A * S_init = (Aᵀ)⁻¹ := by
  obtain ⟨hAdet, hAtdet⟩ := square_det_isUnit hA; have hSdet := posDef_det_isUnit hS_init
  refine ⟨?_, ?_⟩ <;>
  · rw [predCov_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    first
    | rw [← Matrix.mul_assoc Aᵀ (Aᵀ)⁻¹, Matrix.mul_nonsing_inv Aᵀ hAtdet, Matrix.one_mul,
        ← Matrix.mul_assoc S_init S_init⁻¹, Matrix.mul_nonsing_inv S_init hSdet, Matrix.one_mul]
    | rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul,
        Matrix.nonsing_inv_mul S_init hSdet, Matrix.mul_one]

/-- When `A` is square (`m = p`) and full rank (`A.rank = p`), the effective regularization
matrix vanishes (`effectiveRegularization A S_init = 0`, Appendix A). -/
theorem effectiveRegularization_eq_zero_of_rank_eq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.rank = p) (S_init : Matrix (Fin p) (Fin p) ℝ) :
    effectiveRegularization A S_init = 0 := by
  obtain ⟨hAdet, hAtdet⟩ := square_det_isUnit hA
  rw [effectiveRegularization_def, predCov_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Aᵀ (Aᵀ)⁻¹, Matrix.mul_nonsing_inv Aᵀ hAtdet,
    Matrix.one_mul, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one, sub_self]

/-- Positive definiteness of the Bayesian posterior covariance `mapCov A S_init S_obs`. -/
theorem posDef_mapCov {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    (mapCov A S_init S_obs).PosDef := by
  rw [mapCov_def, add_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact (hS_init.inv.woodbury_posDef hS_obs.inv A).inv

/-- Woodbury matrix identity form of the posterior covariance
`Σ_post = Σ_init - Σ_init Aᵀ (Σ_pred + Σ_obs)⁻¹ A Σ_init`. -/
theorem mapCov_eq_woodbury {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    mapCov A S_init S_obs = S_init - S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ * A * S_init := by
  have hW := hS_init.inv.woodbury_inv_eq_sub hS_obs.inv A
  rw [Matrix.nonsing_inv_nonsing_inv S_init (posDef_det_isUnit hS_init),
    Matrix.nonsing_inv_nonsing_inv S_obs (posDef_det_isUnit hS_obs),
    Matrix.conjTranspose_eq_transpose_of_trivial A] at hW
  rw [mapCov_def, add_comm, hW, predCov_def, add_comm S_obs]

/-- Completing the square for the Tikhonov / MAP functional around `mapPoint`. -/
theorem tikhonovFunctional_eq_mahalanobisForm_mapCov {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (lam : EuclideanSpace ℝ (Fin p)) :
    tikhonovFunctional A b lam₀ S_init y S_obs lam =
      mahalanobisForm (mapCov A S_init S_obs) (lam - mapPoint A b lam₀ S_init y S_obs) +
        tikhonovFunctional A b lam₀ S_init y S_obs (mapPoint A b lam₀ S_init y S_obs) := by
  let P : Matrix (Fin p) (Fin p) ℝ := Aᵀ * S_obs⁻¹ * A + S_init⁻¹
  have hP_pd : P.PosDef := by
    rw [show P = S_init⁻¹ + Aᴴ * S_obs⁻¹ * A by
      simp [P, add_comm, Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact hS_init.inv.woodbury_posDef hS_obs.inv A
  let r := y - b - A.toEuclideanLin lam₀
  let d := (mapCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin r
  have hPd : P.toEuclideanLin d = (Aᵀ * S_obs⁻¹).toEuclideanLin r := by
    dsimp only [d]; rw [← toEuclideanLin_mul_apply, mapCov_def]
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv P (posDef_det_isUnit hP_pd),
      Matrix.one_mul]
  have h1 := quad_obs_complete_square A b lam₀ y hS_obs hP_pd hPd lam
  have h2 := quad_obs_complete_square A b lam₀ y hS_obs hP_pd hPd (mapPoint A b lam₀ S_init y S_obs)
  simp only [← tikhonovFunctional_apply, ← mahalanobisForm_eq_matrixQuadForm_inv] at h1 h2
  have hmp : lam₀ + d = mapPoint A b lam₀ S_init y S_obs := by rw [mapPoint_apply]
  rw [hmp, sub_self, matrixQuadForm_zero_right, zero_add] at h2
  rw [h1, hmp, h2, mahalanobisForm_eq_matrixQuadForm_inv (mapCov A S_init S_obs), mapCov_def,
    Matrix.nonsing_inv_nonsing_inv P (posDef_det_isUnit hP_pd)]

/-- `mapPoint` is the unique global minimizer of `tikhonovFunctional`. -/
theorem isUniqueMin_tikhonovFunctional {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    (∀ lam, tikhonovFunctional A b lam₀ S_init y S_obs (mapPoint A b lam₀ S_init y S_obs) ≤
      tikhonovFunctional A b lam₀ S_init y S_obs lam) ∧
    ∀ lam, (∀ lam', tikhonovFunctional A b lam₀ S_init y S_obs lam ≤
      tikhonovFunctional A b lam₀ S_init y S_obs lam') →
      lam = mapPoint A b lam₀ S_init y S_obs := by
  have hcov := posDef_mapCov A hS_init hS_obs
  refine ⟨fun lam ↦ ?_, fun lam hmin ↦ sub_eq_zero.mp ((mahalanobisForm_eq_zero_iff hcov _).mp
    (le_antisymm ?_ (mahalanobisForm_nonneg hcov _)))⟩
  · rw [tikhonovFunctional_eq_mahalanobisForm_mapCov A b lam₀ hS_init y hS_obs lam]
    exact le_add_of_nonneg_left (mahalanobisForm_nonneg hcov _)
  · have hle := hmin (mapPoint A b lam₀ S_init y S_obs)
    rw [tikhonovFunctional_eq_mahalanobisForm_mapCov A b lam₀ hS_init y hS_obs lam] at hle
    linarith

private lemma mul_updatedCov_left {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    A * updatedCov A S_init S_obs = S_obs * (predCov A S_init)⁻¹ * A * S_init := by
  have hpi := Matrix.mul_nonsing_inv _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))
  rw [updatedCov_def, Matrix.mul_sub]
  calc _ = A * S_init - (predCov A S_init * (predCov A S_init)⁻¹) * (predCov A S_init - S_obs) *
          (predCov A S_init)⁻¹ * A * S_init := by simp only [Matrix.mul_assoc, predCov_def]
    _ = S_obs * (predCov A S_init)⁻¹ * A * S_init := by
        rw [hpi, Matrix.one_mul]; simp only [Matrix.sub_mul, hpi, Matrix.one_mul]; abel

private lemma mul_updatedCov_eq_one {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init) * updatedCov A S_init S_obs = 1 := by
  have hSi := Matrix.nonsing_inv_mul _ (posDef_det_isUnit hS_init)
  have hSo := Matrix.nonsing_inv_mul _ (posDef_det_isUnit hS_obs)
  have hpi := Matrix.nonsing_inv_mul _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))
  have hAU := mul_updatedCov_left hA hS_init S_obs
  rw [effectiveRegularization_def, Matrix.add_mul, Matrix.sub_mul,
    show (Aᵀ * S_obs⁻¹ * A) * updatedCov A S_init S_obs = Aᵀ * (predCov A S_init)⁻¹ * A * S_init by
      rw [Matrix.mul_assoc _ A, hAU]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S_obs⁻¹ S_obs, hSo, Matrix.one_mul],
    show (Aᵀ * (predCov A S_init)⁻¹ * A) * updatedCov A S_init S_obs =
      Aᵀ * (predCov A S_init)⁻¹ * S_obs * (predCov A S_init)⁻¹ * A * S_init by
      rw [Matrix.mul_assoc _ A, hAU]; simp only [Matrix.mul_assoc],
    show S_init⁻¹ * updatedCov A S_init S_obs = 1 - Aᵀ * (predCov A S_init)⁻¹ * A * S_init +
      Aᵀ * (predCov A S_init)⁻¹ * S_obs * (predCov A S_init)⁻¹ * A * S_init by
      rw [updatedCov_def, Matrix.mul_sub, hSi]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S_init⁻¹ S_init, hSi, Matrix.one_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [← Matrix.mul_assoc (predCov A S_init)⁻¹ (predCov A S_init), hpi, Matrix.one_mul]; abel]
  abel

/-- Unconditional inverse characterization of the updated covariance:
`updatedCov A S_init S_obs = (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init)⁻¹`
(Appendix A). -/
theorem updatedCov_eq_inv_add_effectiveReg {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    updatedCov A S_init S_obs = (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init)⁻¹ :=
  (Matrix.inv_eq_right_inv (mul_updatedCov_eq_one hA hS_init hS_obs)).symm

/-- Unconditional positive definiteness of `Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init`. -/
theorem posDef_effectiveReg_add_pullback {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init).PosDef := by
  have hobs_psd : (Aᵀ * S_obs⁻¹ * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_obs.inv.posSemidef.conjTranspose_mul_mul_same A
  have hdet := congrArg Matrix.det (mul_updatedCov_eq_one hA hS_init hS_obs)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (hobs_psd.add (effectiveRegularization_posSemidef hA hS_init)).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet))

/-- Unconditional positive definiteness of `updatedCov A S_init S_obs` under `A.rank = m`,
`S_init.PosDef`, and `S_obs.PosDef`. -/
theorem posDef_updatedCov {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    (updatedCov A S_init S_obs).PosDef := by
  rw [updatedCov_eq_inv_add_effectiveReg hA hS_init hS_obs]
  exact (posDef_effectiveReg_add_pullback hA hS_init hS_obs).inv

/-- Hua-Woodbury derivation step of Appendix A: under `(predCov A S_init - S_obs).PosDef`,
the Woodbury capacitance inverse simplifies via Hua's identity to `updatedCov A S_init S_obs`. -/
theorem updatedCov_eq_hua_woodbury {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) {S_obs : Matrix (Fin m) (Fin m) ℝ}
    (hS_obs : S_obs.PosDef) (hsub : (predCov A S_init - S_obs).PosDef) :
    S_init - S_init * Aᵀ * ((S_obs⁻¹ - (predCov A S_init)⁻¹)⁻¹ + predCov A S_init)⁻¹ * A *
        S_init = updatedCov A S_init S_obs := by
  rw [Matrix.PosDef.hua_inv_eq' hS_obs hsub, updatedCov_def]; simp only [Matrix.mul_assoc]

/-- Determinant of the updated covariance:
`(updatedCov A S_init S_obs).det = S_init.det * S_obs.det / (predCov A S_init).det`. -/
theorem det_updatedCov_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    (updatedCov A S_init S_obs).det = S_init.det * S_obs.det / (predCov A S_init).det := by
  have hpi := Matrix.mul_nonsing_inv _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))
  rw [show updatedCov A S_init S_obs = S_init * (1 - (Aᵀ * (predCov A S_init)⁻¹) *
      ((predCov A S_init - S_obs) * (predCov A S_init)⁻¹ * A * S_init)) by
      rw [updatedCov_def, Matrix.mul_sub S_init 1, Matrix.mul_one]; simp only [Matrix.mul_assoc],
    Matrix.det_mul, Matrix.det_one_sub_mul_comm,
    show ((predCov A S_init - S_obs) * (predCov A S_init)⁻¹ * A * S_init) *
        (Aᵀ * (predCov A S_init)⁻¹) = 1 - S_obs * (predCov A S_init)⁻¹ by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A S_init,
        ← Matrix.mul_assoc (A * S_init), ← predCov_def A S_init, hpi, Matrix.mul_one,
        Matrix.sub_mul, hpi],
    sub_sub_cancel, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    ← mul_assoc, ← div_eq_mul_inv]

/-- Alternative formula for `mudPoint` using `updatedCov`. -/
theorem mudPoint_eq_updatedCov_alt {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    lam₀ + (updatedCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin
        (y - b - A.toEuclideanLin lam₀) = mudPoint A b lam₀ S_init y := by
  have htr := congrArg Matrix.transpose (mul_updatedCov_left hA hS_init S_obs)
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    show (updatedCov A S_init S_obs)ᵀ = updatedCov A S_init S_obs from
      (posDef_updatedCov hA hS_init hS_obs).isHermitian.eq,
    show S_initᵀ = S_init by simpa using hS_init.isHermitian.eq,
    show S_obsᵀ = S_obs by simpa using hS_obs.isHermitian.eq,
    show (predCov A S_init)ᵀ = predCov A S_init by
      simpa using (posDef_predCov_of_rank_eq hA hS_init).isHermitian.eq] at htr
  rw [show updatedCov A S_init S_obs * Aᵀ = S_init * Aᵀ * (predCov A S_init)⁻¹ * S_obs by
      simpa only [Matrix.mul_assoc] using htr, Matrix.mul_assoc _ S_obs S_obs⁻¹,
    Matrix.mul_nonsing_inv _ (posDef_det_isUnit hS_obs), Matrix.mul_one, mudPoint_apply]

/-- The MUD point exactly matches the observed mean under the QoI map: `Q(λ_MUD) = y`
(Theorem 4.1(b)). -/
theorem qoiAffine_mudPoint {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) : qoiAffine A b (mudPoint A b lam₀ S_init y) = y := by
  rw [qoiAffine_apply, mudPoint_apply, map_add, ← toEuclideanLin_mul_apply,
    show A * (S_init * Aᵀ * (predCov A S_init)⁻¹) = 1 by
      simpa only [Matrix.mul_assoc, predCov_def] using
        Matrix.mul_nonsing_inv _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]; abel

/-- Repaired square formula (`m = p`): when `A : Matrix (Fin p) (Fin p) ℝ` has `A.rank = p`,
`mudPoint A b lam₀ S_init y = A⁻¹.toEuclideanLin (y - b)` (Appendix A, Theorem 4.1(c)). -/
theorem mudPoint_eq_inv_sub {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.rank = p)
    (b : EuclideanSpace ℝ (Fin p)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin p)) : mudPoint A b lam₀ S_init y = A⁻¹.toEuclideanLin (y - b) := by
  rw [mudPoint_apply, (square_gain_eq_inv hA hS_init).1, map_sub, ← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ (square_det_isUnit hA).1]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]; abel

/-- Square-case (`m = p`) factorization of the updated covariance:
`updatedCov A S_init S_obs = A⁻¹ * S_obs * (Aᵀ)⁻¹` when `A.rank = p` (Appendix A). -/
theorem updatedCov_eq_inv_mul_transpose_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.rank = p) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (S_obs : Matrix (Fin p) (Fin p) ℝ) : updatedCov A S_init S_obs = A⁻¹ * S_obs * (Aᵀ)⁻¹ := by
  obtain ⟨hAdet, hAtdet⟩ := square_det_isUnit hA; obtain ⟨h1, h2⟩ := square_gain_eq_inv hA hS_init
  rw [updatedCov_def, show S_init * Aᵀ * (predCov A S_init)⁻¹ * (predCov A S_init - S_obs) *
      (predCov A S_init)⁻¹ * A * S_init = (S_init * Aᵀ * (predCov A S_init)⁻¹) *
        (predCov A S_init - S_obs) * ((predCov A S_init)⁻¹ * A * S_init) by
    simp only [Matrix.mul_assoc], h1, h2, predCov_def, Matrix.mul_sub, Matrix.sub_mul,
    show A⁻¹ * (A * S_init * Aᵀ) * (Aᵀ)⁻¹ = S_init by
      simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv _ hAtdet, Matrix.mul_one,
        ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]]
  abel

/-- Exact quadratic identity for the data-consistent functional:
`dciFunctional A b lam₀ S_init y S_obs lam =`
`mahalanobisForm (updatedCov A S_init S_obs) (lam - mudPoint A b lam₀ S_init y)`. -/
theorem dciFunctional_eq_mahalanobisForm_updatedCov {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (lam : EuclideanSpace ℝ (Fin p)) :
    dciFunctional A b lam₀ S_init y S_obs lam =
      mahalanobisForm (updatedCov A S_init S_obs) (lam - mudPoint A b lam₀ S_init y) := by
  let r := y - b - A.toEuclideanLin lam₀
  let d := (S_init * Aᵀ * (predCov A S_init)⁻¹).toEuclideanLin r
  have hAd : A.toEuclideanLin d = r := by
    dsimp only [d]; rw [← toEuclideanLin_mul_apply, show A * (S_init * Aᵀ * (predCov A S_init)⁻¹) =
      1 by simpa only [Matrix.mul_assoc, predCov_def] using
        Matrix.mul_nonsing_inv _ (posDef_det_isUnit (posDef_predCov_of_rank_eq hA hS_init))]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hP_pd := posDef_effectiveReg_add_pullback hA hS_init hS_obs
  have hPd : (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init).toEuclideanLin d =
      (Aᵀ * S_obs⁻¹).toEuclideanLin r := by
    rw [map_add, LinearMap.add_apply, show (effectiveRegularization A S_init).toEuclideanLin d = 0
      by dsimp only [d]; rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
        effectiveRegularization_mul_initCov_mul_transpose hA hS_init, Matrix.zero_mul, map_zero,
        LinearMap.zero_apply],
      add_zero, toEuclideanLin_mul_apply, hAd]
  rw [dciFunctional_eq_effectiveReg, quad_obs_complete_square A b lam₀ y hS_obs hP_pd hPd lam,
    show matrixQuadForm (Aᵀ * S_obs⁻¹ * A + effectiveRegularization A S_init) d =
      mahalanobisForm S_obs r by
      rw [matrixQuadForm_def, hPd, toEuclideanLin_mul_apply,
        ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hAd,
        mahalanobisForm_def], sub_self, add_zero, mahalanobisForm_eq_matrixQuadForm_inv,
    updatedCov_eq_inv_add_effectiveReg hA hS_init hS_obs,
    Matrix.nonsing_inv_nonsing_inv _ (posDef_det_isUnit hP_pd), mudPoint_apply]

end MatrixAndFunctionalTheorems

end Papers.arxiv_2212_04587

end

end
