module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Feasibility and method of
   multi-step Hermitization of crypto-Hermitian quantum Hamiltonians", arXiv:2203.02674 (v1),
   https://arxiv.org/abs/2203.02674, DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02674.RefactorizationAndMatrixBridge

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized Dyson Maps and Multi-Step Metric Refactorization (Lemma 1, Lemma 2, Theorem 3)

Formalization of Section 6 of Miloslav Znojil, *"Feasibility and method of multi-step
Hermitization of crypto-Hermitian quantum Hamiltonians"* (`arXiv:2203.02674v1`).

## Main declarations

* `Papers.arxiv_2203_02674.dysonStep_implies_isLevelStrictlyPositive`: compatibility of the
  step factorization ansatz `Z j = levelAdjoint Z N j (Ω j) ∘L Ω j` with level-`j`
  self-adjointness and strict positivity.
* `Papers.arxiv_2203_02674.lemma1_k3_dysonComposition`,
  `Papers.arxiv_2203_02674.lemma1_k3_matrix`: Lemma 1 (, Eq. ),
  two-step composition `Θ_2 = Z 2 ∘L Z 1 = Ω_{21}† ∘L Ω_{21}` with `Ω_{21} = Ω 2 ∘L Ω 1` at
  `K = 3` (`N = 2`), for both bounded Hilbert-space operators and matrices.
* `Papers.arxiv_2203_02674.lemma2_k4_dysonComposition`,
  `Papers.arxiv_2203_02674.lemma2_k4_matrix`: Lemma 2 (, Eq. ),
  three-step composition `Θ_3 = Z 3 ∘L Z 2 ∘L Z 1 = Ω_{321}† ∘L Ω_{321}` with
  `Ω_{321} = Ω 3 ∘L Ω 2 ∘L Ω 1` at `K = 4` (`N = 3`), including the intermediate relegations
  `Z 2 ∘L Ω 1^{\ddagger(1)} = Ω 1^{\ddagger(2)} ∘L Z 2` and
  `Z 3 ∘L Ω 1^{\ddagger(2)} = Ω 1† ∘L Z 3`.
* `Papers.arxiv_2203_02674.theorem1_general_k_operators`,
  `Papers.arxiv_2203_02674.theorem1_constructive_refactorization_operators`,
  `Papers.arxiv_2203_02674.theorem1_unrestricted_operators`,
  `Papers.arxiv_2203_02674.theorem1_hermitization_operators`: Theorem 3 (,
  Eqs. , ) for bounded operators on an arbitrary complete Hilbert
  space at arbitrary `K ≥ 2` (`N = K - 1 ≥ 1`), including constructive refactorization and
  similarity Hermitization equivalence (`Z 0` Hermitization proved unconditionally in `K`).
* `Papers.arxiv_2203_02674.theorem1_general_k_matrices`,
  `Papers.arxiv_2203_02674.theorem1_constructive_refactorization_matrices`,
  `Papers.arxiv_2203_02674.theorem1_hermitization_matrices`: finite-dimensional matrix
  versions of Theorem 3 on `Matrix n n 𝕜` transferred via
  `Matrix.toEuclideanCLM`.

## Source correspondence

* Section 6.2, Eq. (49): multi-step Dyson factorization ansatz
  `Z_j = Ω_j^{\ddagger(j)} Ω_j`.
* Lemma 1, Eq. (50): `K = 3` composition
  `Θ_2 = Ω_{21}† Ω_{21}`.
* Lemma 2, Eqs. (51)–(53):
  `K = 4` composition `Θ_3 = Ω_{321}† Ω_{321}`.
* Theorem 3, Eqs. (54)–(55): general `K ≥ 2`
  equivalence, constructive refactorization, and Hamiltonian Hermitization. (In the source LaTeX,
  `\begin{thm}` shares the theorem counter after Lemmas 1–2 and therefore appears
  as Theorem 3.)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped ComplexOrder InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2203_02674

section OperatorComposition

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Step compatibility (Eq. ): if `Ω j` is invertible for `1 ≤ j ≤ N` and
`Z j = levelAdjoint Z N j (Ω j) ∘L Ω j`, then each `Z j` is level-`j` self-adjoint and
level-`j` strictly positive, and `levelMetric Z N j` is strictly positive for all `j ≤ N`. -/
theorem dysonStep_implies_isLevelStrictlyPositive {Z Ω : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hΩ : ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) :
    (∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) ∧
      (∀ j ≤ N, IsStrictlyPositive (levelMetric Z N j)) := by
  have hpos := (adjoint_descendProd_comp_descendProd hΩ).2.2
  exact ⟨hpos, isStrictlyPositive_levelMetric hpos⟩

/-- Lemma 1 (, Eq. ) at `K = 3` (`N = 2`): if `Ω 1, Ω 2` are
invertible and `Z j = levelAdjoint Z 2 j (Ω j) ∘L Ω j` for `j = 1, 2`, then setting
`Ω_21 = Ω 2 ∘L Ω 1` and `Θ_2 = Z 2 ∘L Z 1`, `Ω_21` is invertible and
`Θ_2 = levelAdjoint Z 2 2 Ω_21 ∘L Ω_21 = Ω_21.adjoint ∘L Ω_21`. -/
theorem lemma1_k3_dysonComposition {Z Ω : ℕ → (E →L[𝕜] E)}
    (hΩ1 : IsUnit (Ω 1) ∧ Z 1 = levelAdjoint Z 2 1 (Ω 1) ∘L Ω 1)
    (hΩ2 : IsUnit (Ω 2) ∧ Z 2 = levelAdjoint Z 2 2 (Ω 2) ∘L Ω 2) :
    IsUnit (Ω 2 ∘L Ω 1) ∧
      Z 2 ∘L Z 1 = levelAdjoint Z 2 2 (Ω 2 ∘L Ω 1) ∘L (Ω 2 ∘L Ω 1) ∧
      Z 2 ∘L Z 1 = (Ω 2 ∘L Ω 1).adjoint ∘L (Ω 2 ∘L Ω 1) := by
  have hΩ : ∀ j ∈ Set.Icc 1 2, IsUnit (Ω j) ∧ Z j = levelAdjoint Z 2 j (Ω j) ∘L Ω j := by
    intro j hj
    rcases hj with ⟨hj1, hj2⟩
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl
    · exact hΩ1
    · exact hΩ2
  obtain ⟨hunit, heq, _⟩ := adjoint_descendProd_comp_descendProd hΩ
  have hΩprod : descendProd Ω 2 0 = Ω 2 ∘L Ω 1 := by
    rw [descendProd_two_zero, mul_def]
  have hZprod : levelMetric Z 2 0 = Z 2 ∘L Z 1 := by
    rw [levelMetric_def, descendProd_two_zero, mul_def]
  rw [hΩprod] at hunit heq
  rw [hZprod] at heq
  refine ⟨hunit, ?_, heq.symm⟩
  rw [levelAdjoint_self, heq]

/-- Lemma 2 (, Eqs. , , ) at `K = 4`
(`N = 3`): if `Ω 1, Ω 2, Ω 3` are invertible and `Z j = levelAdjoint Z 3 j (Ω j) ∘L Ω j` for
`j = 1, 2, 3`, then:
* `Z 2 ∘L levelAdjoint Z 3 1 (Ω 1) = levelAdjoint Z 3 2 (Ω 1) ∘L Z 2`;
* `Z 3 ∘L levelAdjoint Z 3 2 (Ω 1) = (Ω 1).adjoint ∘L Z 3`;
* setting `Ω_321 = Ω 3 ∘L Ω 2 ∘L Ω 1` and `Θ_3 = Z 3 ∘L Z 2 ∘L Z 1`, `Ω_321` is invertible and
  `Θ_3 = levelAdjoint Z 3 3 Ω_321 ∘L Ω_321 = Ω_321.adjoint ∘L Ω_321`. -/
theorem lemma2_k4_dysonComposition {Z Ω : ℕ → (E →L[𝕜] E)}
    (hΩ1 : IsUnit (Ω 1) ∧ Z 1 = levelAdjoint Z 3 1 (Ω 1) ∘L Ω 1)
    (hΩ2 : IsUnit (Ω 2) ∧ Z 2 = levelAdjoint Z 3 2 (Ω 2) ∘L Ω 2)
    (hΩ3 : IsUnit (Ω 3) ∧ Z 3 = levelAdjoint Z 3 3 (Ω 3) ∘L Ω 3) :
    (Z 2 ∘L levelAdjoint Z 3 1 (Ω 1) = levelAdjoint Z 3 2 (Ω 1) ∘L Z 2) ∧
      (Z 3 ∘L levelAdjoint Z 3 2 (Ω 1) = (Ω 1).adjoint ∘L Z 3) ∧
      IsUnit (Ω 3 ∘L Ω 2 ∘L Ω 1) ∧
      Z 3 ∘L Z 2 ∘L Z 1 =
        levelAdjoint Z 3 3 (Ω 3 ∘L Ω 2 ∘L Ω 1) ∘L (Ω 3 ∘L Ω 2 ∘L Ω 1) ∧
      Z 3 ∘L Z 2 ∘L Z 1 = (Ω 3 ∘L Ω 2 ∘L Ω 1).adjoint ∘L (Ω 3 ∘L Ω 2 ∘L Ω 1) := by
  have hΩ : ∀ j ∈ Set.Icc 1 3, IsUnit (Ω j) ∧ Z j = levelAdjoint Z 3 j (Ω j) ∘L Ω j := by
    intro j hj
    rcases hj with ⟨hj1, hj2⟩
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hΩ1
    · exact hΩ2
    · exact hΩ3
  obtain ⟨hunit, heq, hZpos⟩ := adjoint_descendProd_comp_descendProd hΩ
  have hZ1_unit : IsUnit (Z 1) := (hZpos 1 ⟨by omega, by omega⟩).2.1
  have hZ2_unit : IsUnit (Z 2) := (hZpos 2 ⟨by omega, by omega⟩).2.1
  have hZ3_unit : IsUnit (Z 3) := (hZpos 3 ⟨by omega, by omega⟩).2.1
  have h3124 : Z 2 ∘L levelAdjoint Z 3 1 (Ω 1) = levelAdjoint Z 3 2 (Ω 1) ∘L Z 2 := by
    have hrec := levelAdjoint_succ_right (Z := Z) (N := 3) (j := 1) (by omega)
      (fun k hk1 hk2 ↦ by
        have hk : k = 2 ∨ k = 3 := by omega
        rcases hk with rfl | rfl <;> assumption) (Ω 1)
    rw [show (1 : ℕ) + 1 = 2 by rfl] at hrec
    rw [hrec, ← comp_assoc, ← mul_def (Z 2) (Ring.inverse (Z 2)),
      Ring.mul_inverse_cancel (Z 2) hZ2_unit, one_def, id_comp]
  have h3224 : Z 3 ∘L levelAdjoint Z 3 2 (Ω 1) = (Ω 1).adjoint ∘L Z 3 := by
    have hrec := levelAdjoint_succ_right (Z := Z) (N := 3) (j := 2) (by omega)
      (fun k hk1 hk2 ↦ by
        obtain rfl : k = 3 := by omega
        exact hZ3_unit) (Ω 1)
    rw [show (2 : ℕ) + 1 = 3 by rfl, levelAdjoint_self] at hrec
    rw [hrec, ← comp_assoc, ← mul_def (Z 3) (Ring.inverse (Z 3)),
      Ring.mul_inverse_cancel (Z 3) hZ3_unit, one_def, id_comp]
  have hΩprod : descendProd Ω 3 0 = Ω 3 ∘L Ω 2 ∘L Ω 1 := by
    rw [descendProd_three_zero, mul_def, mul_def, comp_assoc]
  have hZprod : levelMetric Z 3 0 = Z 3 ∘L Z 2 ∘L Z 1 := by
    rw [levelMetric_def, descendProd_three_zero, mul_def, mul_def, comp_assoc]
  rw [hΩprod] at hunit heq
  rw [hZprod] at heq
  refine ⟨h3124, h3224, hunit, ?_, heq.symm⟩
  rw [levelAdjoint_self, heq]

/-- Theorem 3 (, Eqs. , ) for bounded operators on
a complete Hilbert space `E` at arbitrary `K ≥ 2` (`N = K - 1 ≥ 1`): when each `Z j` (`1 ≤ j ≤ N`)
is level-`j` strictly positive, existence of invertible step factors `Ω 1, ..., Ω N` satisfying
`Z j = levelAdjoint Z N j (Ω j) ∘L Ω j` is equivalent to existence of an invertible composite
Dyson map `Ω_tot` satisfying `Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0`. -/
theorem theorem1_general_k_operators {Z : ℕ → (E →L[𝕜] E)} {K : ℕ} (hK : 2 ≤ K)
    (hZ : ∀ j ∈ Set.Icc 1 (K - 1), IsLevelStrictlyPositive Z (K - 1) j (Z j)) :
    (∃ Ω : ℕ → (E →L[𝕜] E), ∀ j ∈ Set.Icc 1 (K - 1),
        IsUnit (Ω j) ∧ Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j) ↔
      (∃ Ω_tot : E →L[𝕜] E,
        IsUnit Ω_tot ∧ Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0) :=
  chainedFactorization_iff (by omega) hZ

/-- Constructive refactorization part of Theorem 3: any invertible composite
Dyson map `Ω_tot` satisfying `Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0` factors
constructively as `descendProd Ω (K - 1) 0 = Ω_tot` with invertible step factors `Ω j` satisfying
`Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j` for all `1 ≤ j ≤ K - 1`. -/
theorem theorem1_constructive_refactorization_operators {Z : ℕ → (E →L[𝕜] E)} {K : ℕ}
    (hK : 2 ≤ K) (hZ : ∀ j ∈ Set.Icc 1 (K - 1), IsLevelStrictlyPositive Z (K - 1) j (Z j))
    {Ω_tot : E →L[𝕜] E} (hΩunit : IsUnit Ω_tot)
    (hΩeq : Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0) :
    ∃ Ω : ℕ → (E →L[𝕜] E),
      descendProd Ω (K - 1) 0 = Ω_tot ∧
        ∀ j ∈ Set.Icc 1 (K - 1), IsUnit (Ω j) ∧ Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j :=
  exists_chainedFactorization_eq_of_factor (by omega) hZ hΩunit hΩeq

/-- Unrestricted Theorem 3 without prior positivity assumptions on `Z`. -/
theorem theorem1_unrestricted_operators (Z : ℕ → (E →L[𝕜] E)) {K : ℕ} (hK : 2 ≤ K) :
    (∃ Ω : ℕ → (E →L[𝕜] E), ∀ j ∈ Set.Icc 1 (K - 1),
        IsUnit (Ω j) ∧ Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j) ↔
      (∀ j ∈ Set.Icc 1 (K - 1), IsLevelStrictlyPositive Z (K - 1) j (Z j)) ∧
        (∃ Ω_tot : E →L[𝕜] E,
          IsUnit Ω_tot ∧ Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0) :=
  chainedFactorization_iff_unrestricted Z (by omega)

/-- Multi-step Hermitization theorem (`K : ℕ`): if `Ω 1, ..., Ω (K - 1)` are invertible and
`Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j` for `1 ≤ j ≤ K - 1`, then
`Ω_tot = descendProd Ω (K - 1) 0` is invertible with
`Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0`, and for any `H = Z 0`,
`IsSelfAdjoint (dysonTransform Ω_tot (Z 0)) ↔ IsLevelSelfAdjoint Z (K - 1) 0 (Z 0)`. -/
theorem theorem1_hermitization_operators {Z Ω : ℕ → (E →L[𝕜] E)} {K : ℕ}
    (hΩ : ∀ j ∈ Set.Icc 1 (K - 1),
      IsUnit (Ω j) ∧ Z j = levelAdjoint Z (K - 1) j (Ω j) ∘L Ω j) :
    let Ω_tot := descendProd Ω (K - 1) 0
    IsUnit Ω_tot ∧
      Ω_tot.adjoint ∘L Ω_tot = levelMetric Z (K - 1) 0 ∧
      (IsSelfAdjoint (dysonTransform Ω_tot (Z 0)) ↔ IsLevelSelfAdjoint Z (K - 1) 0 (Z 0)) := by
  dsimp only
  obtain ⟨hunit_tot, heq_tot, hZpos⟩ := adjoint_descendProd_comp_descendProd hΩ
  have hunitsZ : ∀ k ∈ Set.Icc 1 (K - 1), IsUnit (Z k) := fun k hk ↦ (hZpos k hk).2.1
  refine ⟨hunit_tot, heq_tot, ?_⟩
  rw [dysonTransform_def, isSelfAdjoint_conj_of_adjoint_comp_eq hunit_tot heq_tot,
    ← isCryptoHermitian_iff, ← observability_iff_cryptoHermitian hunitsZ (Z 0)]

end OperatorComposition

section MatrixComposition

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma isUnit_conjTranspose_mat {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero, star_ne_zero,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact hA

private lemma isUnit_inv_mat {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit A⁻¹ := by
  rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)),
    toEuclideanCLM_inv hA]
  exact ((MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hA).ringInverse

/-- Finite-dimensional matrix Lemma 1 (, Eq. ) at `K = 3`. -/
theorem lemma1_k3_matrix {Z Ω : ℕ → Matrix n n 𝕜}
    (hZ1 : IsMatrixLevelPosDef Z 2 1 (Z 1)) (hZ2 : IsMatrixLevelPosDef Z 2 2 (Z 2))
    (hΩ1 : IsUnit (Ω 1) ∧ Z 1 = matrixLevelAdjoint Z 2 1 (Ω 1) * Ω 1)
    (hΩ2 : IsUnit (Ω 2) ∧ Z 2 = matrixLevelAdjoint Z 2 2 (Ω 2) * Ω 2) :
    IsUnit (Ω 2 * Ω 1) ∧
      Z 2 * Z 1 = matrixLevelAdjoint Z 2 2 (Ω 2 * Ω 1) * (Ω 2 * Ω 1) ∧
      Z 2 * Z 1 = (Ω 2 * Ω 1)ᴴ * (Ω 2 * Ω 1) := by
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  let Ωop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Ω k)
  have hZop : ∀ j ∈ Set.Icc 1 2, IsLevelStrictlyPositive Zop 2 j (Zop j) := by
    refine isMatrixLevelPosDef_iff_operator.mp fun j hj ↦ ?_
    rcases hj with ⟨hj1, hj2⟩
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> assumption
  have hMsp : ∀ j ≤ 2, IsStrictlyPositive (levelMetric Zop 2 j) :=
    isStrictlyPositive_levelMetric hZop
  have hM1 : IsUnit (matrixLevelMetric Z 2 1) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      rw [toEuclideanCLM_matrixLevelMetric]
      exact (hMsp 1 (by omega)).isUnit)
  have hM2 : IsUnit (matrixLevelMetric Z 2 2) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      rw [toEuclideanCLM_matrixLevelMetric]
      exact (hMsp 2 le_rfl).isUnit)
  have hΩop1 : IsUnit (Ωop 1) ∧ Zop 1 = levelAdjoint Zop 2 1 (Ωop 1) ∘L Ωop 1 := by
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩ1.1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint hM1 (Ω 1), ← mul_def, ← map_mul, ← hΩ1.2]
  have hΩop2 : IsUnit (Ωop 2) ∧ Zop 2 = levelAdjoint Zop 2 2 (Ωop 2) ∘L Ωop 2 := by
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩ2.1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint hM2 (Ω 2), ← mul_def, ← map_mul, ← hΩ2.2]
  obtain ⟨hu_op, _, heq_op⟩ := lemma1_k3_dysonComposition hΩop1 hΩop2
  have hu_mat : IsUnit (Ω 2 * Ω 1) := by
    rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)), map_mul, mul_def]
    exact hu_op
  have heq_mat : Z 2 * Z 1 = (Ω 2 * Ω 1)ᴴ * (Ω 2 * Ω 1) := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
    rw [map_mul, map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_def, mul_def, map_mul, mul_def]
    exact heq_op
  refine ⟨hu_mat, ?_, heq_mat⟩
  rw [matrixLevelAdjoint_self, heq_mat]

/-- Finite-dimensional matrix Lemma 2 (, Eq. ) at `K = 4`. -/
theorem lemma2_k4_matrix {Z Ω : ℕ → Matrix n n 𝕜}
    (hZ1 : IsMatrixLevelPosDef Z 3 1 (Z 1)) (hZ2 : IsMatrixLevelPosDef Z 3 2 (Z 2))
    (hZ3 : IsMatrixLevelPosDef Z 3 3 (Z 3))
    (hΩ1 : IsUnit (Ω 1) ∧ Z 1 = matrixLevelAdjoint Z 3 1 (Ω 1) * Ω 1)
    (hΩ2 : IsUnit (Ω 2) ∧ Z 2 = matrixLevelAdjoint Z 3 2 (Ω 2) * Ω 2)
    (hΩ3 : IsUnit (Ω 3) ∧ Z 3 = matrixLevelAdjoint Z 3 3 (Ω 3) * Ω 3) :
    IsUnit (Ω 3 * Ω 2 * Ω 1) ∧
      Z 3 * Z 2 * Z 1 =
        matrixLevelAdjoint Z 3 3 (Ω 3 * Ω 2 * Ω 1) * (Ω 3 * Ω 2 * Ω 1) ∧
      Z 3 * Z 2 * Z 1 = (Ω 3 * Ω 2 * Ω 1)ᴴ * (Ω 3 * Ω 2 * Ω 1) := by
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  let Ωop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Ω k)
  have hZop : ∀ j ∈ Set.Icc 1 3, IsLevelStrictlyPositive Zop 3 j (Zop j) := by
    refine isMatrixLevelPosDef_iff_operator.mp fun j hj ↦ ?_
    rcases hj with ⟨hj1, hj2⟩
    rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl <;> assumption
  have hMsp : ∀ j ≤ 3, IsStrictlyPositive (levelMetric Zop 3 j) :=
    isStrictlyPositive_levelMetric hZop
  have hM1 : IsUnit (matrixLevelMetric Z 3 1) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      rw [toEuclideanCLM_matrixLevelMetric]
      exact (hMsp 1 (by omega)).isUnit)
  have hM2 : IsUnit (matrixLevelMetric Z 3 2) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      rw [toEuclideanCLM_matrixLevelMetric]
      exact (hMsp 2 (by omega)).isUnit)
  have hM3 : IsUnit (matrixLevelMetric Z 3 3) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      rw [toEuclideanCLM_matrixLevelMetric]
      exact (hMsp 3 le_rfl).isUnit)
  have hΩop1 : IsUnit (Ωop 1) ∧ Zop 1 = levelAdjoint Zop 3 1 (Ωop 1) ∘L Ωop 1 := by
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩ1.1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint hM1 (Ω 1), ← mul_def, ← map_mul, ← hΩ1.2]
  have hΩop2 : IsUnit (Ωop 2) ∧ Zop 2 = levelAdjoint Zop 3 2 (Ωop 2) ∘L Ωop 2 := by
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩ2.1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint hM2 (Ω 2), ← mul_def, ← map_mul, ← hΩ2.2]
  have hΩop3 : IsUnit (Ωop 3) ∧ Zop 3 = levelAdjoint Zop 3 3 (Ωop 3) ∘L Ωop 3 := by
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩ3.1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint hM3 (Ω 3), ← mul_def, ← map_mul, ← hΩ3.2]
  obtain ⟨_, _, hu_op, _, heq_op⟩ := lemma2_k4_dysonComposition hΩop1 hΩop2 hΩop3
  have hu_mat : IsUnit (Ω 3 * Ω 2 * Ω 1) := by
    rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)), map_mul, map_mul,
      mul_def, mul_def]
    exact hu_op
  have heq_mat : Z 3 * Z 2 * Z 1 = (Ω 3 * Ω 2 * Ω 1)ᴴ * (Ω 3 * Ω 2 * Ω 1) := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
    simp only [map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_def]
    exact heq_op
  refine ⟨hu_mat, ?_, heq_mat⟩
  rw [matrixLevelAdjoint_self, heq_mat]

/-- Constructive matrix refactorization part of Theorem 3: for `K ≥ 2` and
positive-definite steps `Z_j` (`1 ≤ j ≤ K - 1`), any invertible `Ω_tot` satisfying
`Ω_totᴴ * Ω_tot = matrixLevelMetric Z (K - 1) 0` refactors as `descendProd Ω (K - 1) 0 = Ω_tot`
with invertible step matrices `Ω j` satisfying
`Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j`. -/
theorem theorem1_constructive_refactorization_matrices {Z : ℕ → Matrix n n 𝕜} {K : ℕ}
    (hK : 2 ≤ K) (hZ : ∀ j ∈ Set.Icc 1 (K - 1), IsMatrixLevelPosDef Z (K - 1) j (Z j))
    {Ω_tot : Matrix n n 𝕜} (hΩunit : IsUnit Ω_tot)
    (hΩeq : Ω_totᴴ * Ω_tot = matrixLevelMetric Z (K - 1) 0) :
    ∃ Ω : ℕ → Matrix n n 𝕜,
      descendProd Ω (K - 1) 0 = Ω_tot ∧
        ∀ j ∈ Set.Icc 1 (K - 1),
          IsUnit (Ω j) ∧ Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j := by
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  have hZop : ∀ j ∈ Set.Icc 1 (K - 1), IsLevelStrictlyPositive Zop (K - 1) j (Zop j) :=
    isMatrixLevelPosDef_iff_operator.mp hZ
  have hMunit : ∀ j ≤ K - 1, IsUnit (matrixLevelMetric Z (K - 1) j) := fun j hj ↦
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp (by
      simpa [toEuclideanCLM_matrixLevelMetric] using
        (isStrictlyPositive_levelMetric hZop j hj).isUnit)
  have hunit_op : IsUnit (Matrix.toEuclideanCLM (𝕜 := 𝕜) Ω_tot) :=
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hΩunit
  have heq_op : (Matrix.toEuclideanCLM (𝕜 := 𝕜) Ω_tot).adjoint ∘L
      Matrix.toEuclideanCLM (𝕜 := 𝕜) Ω_tot = levelMetric Zop (K - 1) 0 := by
    rw [Matrix.adjoint_toEuclideanCLM, ← mul_def, ← map_mul, hΩeq, toEuclideanCLM_matrixLevelMetric]
  obtain ⟨Ωop, hprodeq, hΩop⟩ :=
    exists_chainedFactorization_eq_of_factor (by omega) hZop hunit_op heq_op
  refine ⟨fun k ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm (Ωop k), ?_, fun j hj ↦ ?_⟩
  · rw [← toEuclideanCLM_symm_descendProd Ωop (K - 1) 0, hprodeq, StarAlgEquiv.symm_apply_apply]
  · obtain ⟨huj, hzj⟩ := hΩop j hj
    refine ⟨?_, ?_⟩
    · rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)),
        StarAlgEquiv.apply_symm_apply]
      exact huj
    · apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
      rw [map_mul, mul_def, toEuclideanCLM_matrixLevelAdjoint (hMunit j hj.2),
        StarAlgEquiv.apply_symm_apply]
      exact hzj

/-- Finite-dimensional matrix Theorem 3 (, Eqs. , )
at arbitrary `K ≥ 2`: for `Z : ℕ → Matrix n n 𝕜` with
`(matrixLevelMetric Z (K - 1) j * Z j).PosDef` (`1 ≤ j ≤ K - 1`), multi-step refactorization
`Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j` is equivalent to composite refactorization
`Ω_totᴴ * Ω_tot = matrixLevelMetric Z (K - 1) 0`. -/
theorem theorem1_general_k_matrices {Z : ℕ → Matrix n n 𝕜} {K : ℕ} (hK : 2 ≤ K)
    (hZ : ∀ j ∈ Set.Icc 1 (K - 1), IsMatrixLevelPosDef Z (K - 1) j (Z j)) :
    (∃ Ω : ℕ → Matrix n n 𝕜, ∀ j ∈ Set.Icc 1 (K - 1),
        IsUnit (Ω j) ∧ Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j) ↔
      (∃ Ω_tot : Matrix n n 𝕜,
        IsUnit Ω_tot ∧ Ω_totᴴ * Ω_tot = matrixLevelMetric Z (K - 1) 0) := by
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  have hZop : ∀ j ∈ Set.Icc 1 (K - 1), IsLevelStrictlyPositive Zop (K - 1) j (Zop j) :=
    isMatrixLevelPosDef_iff_operator.mp hZ
  have hMsp : ∀ j ≤ K - 1, IsStrictlyPositive (levelMetric Zop (K - 1) j) :=
    isStrictlyPositive_levelMetric hZop
  have hMunit : ∀ j ≤ K - 1, IsUnit (matrixLevelMetric Z (K - 1) j) := fun j hj ↦
    (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mp
      (by simpa [toEuclideanCLM_matrixLevelMetric] using (hMsp j hj).isUnit)
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, hΩ⟩
    let Ωop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
      fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Ω k)
    have hΩop : ∀ j ∈ Set.Icc 1 (K - 1),
        IsUnit (Ωop j) ∧ Zop j = levelAdjoint Zop (K - 1) j (Ωop j) ∘L Ωop j := by
      intro j hj
      refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr (hΩ j hj).1, ?_⟩
      rw [← toEuclideanCLM_matrixLevelAdjoint (hMunit j hj.2) (Ω j), ← mul_def, ← map_mul,
        ← (hΩ j hj).2]
    obtain ⟨hunit_op, heq_op, _⟩ := adjoint_descendProd_comp_descendProd hΩop
    refine ⟨descendProd Ω (K - 1) 0, ?_, ?_⟩
    · rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)),
        toEuclideanCLM_descendProd]
      exact hunit_op
    · apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
      rw [map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_def, toEuclideanCLM_descendProd, heq_op,
        ← toEuclideanCLM_matrixLevelMetric]
  · rintro ⟨Ω_tot, hunit_tot, heq_tot⟩
    obtain ⟨Ω, _, hΩ⟩ :=
      theorem1_constructive_refactorization_matrices hK hZ hunit_tot heq_tot
    exact ⟨Ω, hΩ⟩

/-- Finite-dimensional matrix Hermitization theorem (`K : ℕ`): if `Ω 1, ..., Ω (K - 1)` are
invertible matrices with `Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j` (`1 ≤ j ≤ K - 1`),
then `Ω_tot = descendProd Ω (K - 1) 0` is invertible, `Ω_totᴴ * Ω_tot = Θ_{K-1}`, and for any
`H = Z 0`, `(Ω_tot * Z 0 * Ω_tot⁻¹)ᴴ = Ω_tot * Z 0 * Ω_tot⁻¹ ↔ (Z 0)ᴴ * Θ_{K-1} = Θ_{K-1} * Z 0`. -/
theorem theorem1_hermitization_matrices {Z Ω : ℕ → Matrix n n 𝕜} {K : ℕ}
    (hΩ : ∀ j ∈ Set.Icc 1 (K - 1),
      IsUnit (Ω j) ∧ Z j = matrixLevelAdjoint Z (K - 1) j (Ω j) * Ω j) :
    let Ω_tot := descendProd Ω (K - 1) 0
    let Θ := matrixLevelMetric Z (K - 1) 0
    IsUnit Ω_tot ∧
      Ω_totᴴ * Ω_tot = Θ ∧
      ((Ω_tot * Z 0 * Ω_tot⁻¹)ᴴ = Ω_tot * Z 0 * Ω_tot⁻¹ ↔ (Z 0)ᴴ * Θ = Θ * Z 0) := by
  dsimp only
  have hMunit : ∀ j ≤ K - 1, IsUnit (matrixLevelMetric Z (K - 1) j) := by
    have hrec : ∀ d j : ℕ, j + d = K - 1 → IsUnit (matrixLevelMetric Z (K - 1) j) := by
      intro d
      induction d with
      | zero =>
          intro j hd
          have hjN : j = K - 1 := by omega
          rw [hjN, matrixLevelMetric_self]
          exact isUnit_one
      | succ d ih =>
          intro j hd
          have hM1 : IsUnit (matrixLevelMetric Z (K - 1) (j + 1)) := ih (j + 1) (by omega)
          obtain ⟨hΩ1, hZ1⟩ := hΩ (j + 1) ⟨by omega, by omega⟩
          have hZ1_unit : IsUnit (Z (j + 1)) := by
            rw [hZ1, matrixLevelAdjoint_def]
            exact (((isUnit_inv_mat hM1).mul (isUnit_conjTranspose_mat hΩ1)).mul hM1).mul hΩ1
          rw [matrixLevelMetric_def, descendProd_eq_mul_succ_right Z (by omega)]
          exact hM1.mul hZ1_unit
    intro j hj
    exact hrec (K - 1 - j) j (by omega)
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  let Ωop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Ω k)
  have hΩop : ∀ j ∈ Set.Icc 1 (K - 1),
      IsUnit (Ωop j) ∧ Zop j = levelAdjoint Zop (K - 1) j (Ωop j) ∘L Ωop j := by
    intro j hj
    refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr (hΩ j hj).1, ?_⟩
    rw [← toEuclideanCLM_matrixLevelAdjoint (hMunit j hj.2) (Ω j), ← mul_def, ← map_mul,
      ← (hΩ j hj).2]
  obtain ⟨hunit_op, heq_op, hherm_op⟩ := theorem1_hermitization_operators hΩop
  have hunit_mat : IsUnit (descendProd Ω (K - 1) 0) := by
    rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)), toEuclideanCLM_descendProd]
    exact hunit_op
  have heq_mat : (descendProd Ω (K - 1) 0)ᴴ * descendProd Ω (K - 1) 0 =
      matrixLevelMetric Z (K - 1) 0 := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
    rw [map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_def, toEuclideanCLM_descendProd, heq_op,
      toEuclideanCLM_matrixLevelMetric]
  have hunitsZ : ∀ k ∈ Set.Icc 1 (K - 1), IsUnit (Zop k) := by
    intro k hk
    have hMk : IsUnit (matrixLevelMetric Z (K - 1) k) := hMunit k hk.2
    have hk_unit : IsUnit (Z k) := by
      rw [(hΩ k hk).2, matrixLevelAdjoint_def]
      exact (((isUnit_inv_mat hMk).mul
        (isUnit_conjTranspose_mat (hΩ k hk).1)).mul hMk).mul (hΩ k hk).1
    exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hk_unit
  refine ⟨hunit_mat, heq_mat, ?_⟩
  calc
    (descendProd Ω (K - 1) 0 * Z 0 * (descendProd Ω (K - 1) 0)⁻¹)ᴴ =
        descendProd Ω (K - 1) 0 * Z 0 * (descendProd Ω (K - 1) 0)⁻¹
        ↔ Matrix.toEuclideanCLM (𝕜 := 𝕜)
            ((descendProd Ω (K - 1) 0 * Z 0 * (descendProd Ω (K - 1) 0)⁻¹)ᴴ) =
          Matrix.toEuclideanCLM (𝕜 := 𝕜)
            (descendProd Ω (K - 1) 0 * Z 0 * (descendProd Ω (K - 1) 0)⁻¹) :=
          (EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).eq_iff.symm
    _ ↔ IsSelfAdjoint (dysonTransform (descendProd Ωop (K - 1) 0) (Zop 0)) := by
          rw [dysonTransform_def, isSelfAdjoint_iff']
          simp only [← Matrix.adjoint_toEuclideanCLM, map_mul, toEuclideanCLM_inv hunit_mat,
            toEuclideanCLM_descendProd, mul_def, comp_assoc]
          rfl
    _ ↔ IsLevelSelfAdjoint Zop (K - 1) 0 (Zop 0) := hherm_op
    _ ↔ (Zop 0).adjoint ∘L levelMetric Zop (K - 1) 0 = levelMetric Zop (K - 1) 0 ∘L Zop 0 := by
          rw [observability_iff_cryptoHermitian hunitsZ (Zop 0), isCryptoHermitian_iff]
    _ ↔ (Z 0)ᴴ * matrixLevelMetric Z (K - 1) 0 = matrixLevelMetric Z (K - 1) 0 * Z 0 := by
          rw [← toEuclideanCLM_matrixLevelMetric, Matrix.adjoint_toEuclideanCLM, ← mul_def,
            ← mul_def, ← map_mul, ← map_mul,
            (EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).eq_iff]

end MatrixComposition

end Papers.arxiv_2203_02674
