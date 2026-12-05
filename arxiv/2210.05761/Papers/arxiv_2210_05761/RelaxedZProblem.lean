module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.BlockSchurVariational
public import Papers.arxiv_2210_05761.ClassicalZProblem
public import Papers.arxiv_2210_05761.HilbertZProblem

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Relaxed Finite-Dimensional Hilbert Z-Problems and Generalized Dirichlet Minimization

Generalized Schur-complement effective operators for finite-dimensional Hilbert-space `Z`-problems
with possibly singular `(1, 1)` block, complete necessary and sufficient conditions for solution
uniqueness and effective-operator existence under upper-left `2 × 2` self-adjointness,
self-adjointness and adjoint equivariance of the relaxed effective operator, the generalized
Dirichlet minimization principle and minimizer affine subspace, and positivity sufficient
conditions yielding two-sided Loewner bounds, formalized under standard Lean axioms.

## Main declarations

* `relaxedEffectiveOp`, `relaxedEffectiveOp_def`, `relaxedEffectiveOp_eq_sub`,
  `relaxedEffectiveOp_apply`, `relaxedEffectiveOp_eq_classical_of_isUnit`:
  generalized Schur-complement effective operator `σ₀₀ - σ₀₁ σ₁₁⁺ σ₁₀` on `↥U` and agreement with
  the classical Schur complement when `σ₁₁` is invertible.
* `isZSolution_iff_relaxed`, `exists_zSolution_of_ker_le_ker`,
  `isEffectiveOp_relaxedEffectiveOp`, `isEffectiveOp_iff_eq_relaxedEffectiveOp`,
  `existsUnique_effectiveOp_relaxed`, `effectiveOpOfKerLeKer_eq_relaxedEffectiveOp`:
  explicit affine solution parametrization and unique effective operator under upper-left `2 × 2`
  self-adjointness and `ker σ₁₁ ≤ ker σ₀₁`.
* `isUnit_zBlock11_iff_ker_eq_bot`, `exists_existsUnique_zSolution_iff_ker_eq_bot`,
  `forall_existsUnique_zSolution_iff_ker_eq_bot`, `unique_zSolution_tfae`,
  `exists_isEffectiveOp_iff_ker_le_ker`: necessary and sufficient conditions for unique
  solvability and effective-operator existence under upper-left `2 × 2` self-adjointness.
* `relaxedEffectiveOp_adjoint`, `isSelfAdjoint_relaxedEffectiveOp`,
  `relaxedEffectiveOp_adjoint_eq_self`: adjoint equivariance and self-adjointness of `σ_*`.
* `isLeast_inner_relaxedEffectiveOp`,
  `isLeast_re_inner_relaxedEffectiveOp`, `inner_add_eq_relaxedEffectiveOp_iff`,
  `re_inner_add_eq_relaxedEffectiveOp_iff`, `existsUnique_isSelfAdjoint_relaxedDirichletMin`,
  `relaxedEffectiveOp_le_zBlock00`: generalized Dirichlet minimization principle, minimizer set,
  and Loewner upper bound `σ_* ≤ σ₀₀`.
* `isSelfAdjoint_zBlockUpperLeft_of_nonneg`,
  `zBlock11_nonneg_of_zBlockUpperLeft_nonneg`,
  `ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg`,
  `relaxedEffectiveOp_nonneg_and_le_of_zBlockUpperLeft_nonneg`,
  `relaxedEffectiveOp_nonneg_and_le_of_nonneg`: sufficient conditions `0 ≤ zBlockUpperLeft hH σ`
  and `0 ≤ σ` with two-sided Loewner bounds `0 ≤ σ_* ≤ σ₀₀`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{ThmZProbSol}` (`\label{ThmZProbSolSelfAdjHyp}`,
  `\label{ThmZProbSolSelfAdjHypPart1}`--`\label{ThmZProbSolSelfAdjHypPart3}`):
  `relaxedEffectiveOp`, `isZSolution_iff_relaxed`, `exists_zSolution_of_ker_le_ker`,
  `isEffectiveOp_relaxedEffectiveOp`, `existsUnique_effectiveOp_relaxed`.
* `\label{ThmFullAnswersToiAndiiForSelfAdjFiniteDimHyps}`:
  `exists_existsUnique_zSolution_iff_ker_eq_bot`,
  `forall_existsUnique_zSolution_iff_ker_eq_bot`, `unique_zSolution_tfae`,
  `exists_isEffectiveOp_iff_ker_le_ker`.
* `\label{CorGenClassicalBasicPropEffOp}`: `relaxedEffectiveOp_adjoint`,
  `isSelfAdjoint_relaxedEffectiveOp`, `relaxedEffectiveOp_adjoint_eq_self`.
* `\label{ThmGenClassicalDiriMinPrin}`:
  `isLeast_inner_relaxedEffectiveOp`,
  `isLeast_re_inner_relaxedEffectiveOp`, `inner_add_eq_relaxedEffectiveOp_iff`,
  `re_inner_add_eq_relaxedEffectiveOp_iff`, `existsUnique_isSelfAdjoint_relaxedDirichletMin`,
  `relaxedEffectiveOp_le_zBlock00`.
* `\label{CorSuffCondForTrueThmGenClassicalDiriMinPrin}`:
  `zBlock11_nonneg_of_zBlockUpperLeft_nonneg`,
  `ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg`,
  `relaxedEffectiveOp_nonneg_and_le_of_zBlockUpperLeft_nonneg`,
  `relaxedEffectiveOp_nonneg_and_le_of_nonneg`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule

/-! ### Section 1: Generalized Schur-Complement Effective Operator & Direct `Z`-Problem -/

section DirectRelaxedZProblem
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] {U E J : Submodule 𝕜 H}

/-- Generalized Schur-complement effective operator `σ_* := (zBlockUpperLeft hH σ) / σ₁₁` on `↥U`
for a finite-dimensional Hilbert-space `Z`-problem `(H, U, E, J, σ)`. -/
def relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥U :=
  genSchurComp11 (zBlockUpperLeft hH σ)

/-- Definitional unfolding of `relaxedEffectiveOp` as `genSchurComp11 (zBlockUpperLeft hH σ)`. -/
theorem relaxedEffectiveOp_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedEffectiveOp hH σ = genSchurComp11 (zBlockUpperLeft hH σ) := by
  rw [relaxedEffectiveOp]

/-- Explicit Moore–Penrose Schur-complement formula `σ₀₀ - σ₀₁ ∘L pinv σ₁₁ ∘L σ₁₀` for
`relaxedEffectiveOp`. -/
theorem relaxedEffectiveOp_eq_sub (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedEffectiveOp hH σ =
      zBlock00 hH σ - zBlock01 hH σ ∘L pinv (zBlock11 hH σ) ∘L zBlock10 hH σ := by
  rw [relaxedEffectiveOp_def, zBlockUpperLeft_def, genSchurComp11_blockOp]

/-- Pointwise evaluation formula for `relaxedEffectiveOp`. -/
@[simp, grind =]
theorem relaxedEffectiveOp_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    relaxedEffectiveOp hH σ E₀ =
      zBlock00 hH σ E₀ - zBlock01 hH σ (pinv (zBlock11 hH σ) (zBlock10 hH σ E₀)) := by
  rw [relaxedEffectiveOp_eq_sub]
  rfl

/-- When `zBlock11 hH σ` is invertible, `relaxedEffectiveOp hH σ` coincides with the classical
Schur complement `classicalEffectiveOp hH σ`. -/
theorem relaxedEffectiveOp_eq_classical_of_isUnit (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (h₁₁ : IsUnit (zBlock11 hH σ)) :
    relaxedEffectiveOp hH σ = classicalEffectiveOp hH σ := by
  rw [relaxedEffectiveOp_eq_sub, classicalEffectiveOp_eq_sub,
    ringInverse_eq_pinv_of_isUnit h₁₁]

/-- Complete parametrization of solutions `(J₀, E', J')` to the direct `Z`-problem at `E₀` under
self-adjointness of the upper-left `2 × 2` block and `ker σ₁₁ ≤ ker σ₀₁`. -/
theorem isZSolution_iff_relaxed (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (E₀ J₀ : ↥U) (E' : ↥E) (J' : ↥J) :
    IsZSolution hH σ E₀ (J₀, E', J') ↔
      J₀ = relaxedEffectiveOp hH σ E₀ ∧
      (∃ K ∈ LinearMap.ker (zBlock11 hH σ).toLinearMap,
        E' = -pinv (zBlock11 hH σ) (zBlock10 hH σ E₀) + K) ∧
      J' = zBlock20 hH σ E₀ + zBlock21 hH σ E' := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hudl := (eq_aitken_udl_pinv_iff hsa).mpr (by
    simpa only [blockEntry22_zBlockUpperLeft, blockEntry12_zBlockUpperLeft] using hker)
  have hconst := apply_toLp_eq_toLp_zero_iff_of_udl hudl E₀ J₀ E'
  simp only [blockEntry22_zBlockUpperLeft, blockEntry21_zBlockUpperLeft] at hconst
  have hpair : zBlockUpperLeft hH σ (WithLp.toLp 2 (E₀, E')) = WithLp.toLp 2 (J₀, (0 : ↥E)) ↔
      zBlock00 hH σ E₀ + zBlock01 hH σ E' = J₀ ∧
      zBlock10 hH σ E₀ + zBlock11 hH σ E' = 0 := by
    rw [zBlockUpperLeft_apply]
    exact ⟨fun h ↦ Prod.mk.inj (congrArg WithLp.ofLp h),
      fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext h1 h2)⟩
  have hmp : (pinv (zBlock11 hH σ) ∘L zBlock11 hH σ ∘L
      (pinv (zBlock11 hH σ) ∘L zBlock10 hH σ)) E₀ =
      pinv (zBlock11 hH σ) (zBlock10 hH σ E₀) := by
    simpa only [comp_apply] using
      DFunLike.congr_fun (pinv_comp_pinv (zBlock11 hH σ)) (zBlock10 hH σ E₀)
  rw [hpair, ← relaxedEffectiveOp_def, hmp] at hconst
  rw [isZSolution_iff_blocks, ← and_assoc, hconst, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Under upper-left `2 × 2` self-adjointness and `ker σ₁₁ ≤ ker σ₀₁`, the direct `Z`-problem
admits a solution at every `E₀ ∈ ↥U`. -/
theorem exists_zSolution_of_ker_le_ker (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (E₀ : ↥U) :
    ∃ sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol := by
  let E' : ↥E := -pinv (zBlock11 hH σ) (zBlock10 hH σ E₀)
  refine ⟨(relaxedEffectiveOp hH σ E₀, E', zBlock20 hH σ E₀ + zBlock21 hH σ E'), ?_⟩
  exact (isZSolution_iff_relaxed hH hsa hker _ _ _ _).mpr
    ⟨rfl, ⟨0, Submodule.zero_mem _, (add_zero _).symm⟩, rfl⟩

/-- Under upper-left `2 × 2` self-adjointness and `ker σ₁₁ ≤ ker σ₀₁`, `relaxedEffectiveOp hH σ`
is an effective operator of the `Z`-problem `(H, U, E, J, σ)`. -/
theorem isEffectiveOp_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap) :
    IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) := by
  rw [isEffectiveOp_iff]
  intro E₀ J₀ E' J' hsol
  exact ((isZSolution_iff_relaxed hH hsa hker E₀ J₀ E' J').mp hsol).1

/-- Under upper-left `2 × 2` self-adjointness and `ker σ₁₁ ≤ ker σ₀₁`, `σ_star` is an effective
operator of `(H, U, E, J, σ)` if and only if `σ_star = relaxedEffectiveOp hH σ`. -/
theorem isEffectiveOp_iff_eq_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (σ_star : ↥U →L[𝕜] ↥U) :
    IsEffectiveOp hH σ σ_star ↔ σ_star = relaxedEffectiveOp hH σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isEffectiveOp_relaxedEffectiveOp hH hsa hker⟩
  ext E₀
  obtain ⟨⟨J₀, E', J'⟩, hsol⟩ := exists_zSolution_of_ker_le_ker hH hsa hker E₀
  have h1 := h E₀ J₀ E' J' hsol
  have h2 := isEffectiveOp_relaxedEffectiveOp hH hsa hker E₀ J₀ E' J' hsol
  exact congrArg Subtype.val (h1.symm.trans h2)

/-- Existence and uniqueness of the effective operator under upper-left `2 × 2` self-adjointness
and `ker σ₁₁ ≤ ker σ₀₁`, realized by `relaxedEffectiveOp hH σ`. -/
theorem existsUnique_effectiveOp_relaxed (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap) :
    ∃! σ_star : ↥U →L[𝕜] ↥U, IsEffectiveOp hH σ σ_star :=
  ⟨relaxedEffectiveOp hH σ, isEffectiveOp_relaxedEffectiveOp hH hsa hker, fun σ_star h ↦
    (isEffectiveOp_iff_eq_relaxedEffectiveOp hH hsa hker σ_star).mp h⟩

/-- Compatibility bridge identifying the vector-space-derived effective operator
`effectiveOpOfKerLeKer` with the generalized Schur complement `relaxedEffectiveOp`. -/
theorem effectiveOpOfKerLeKer_eq_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap) :
    effectiveOpOfKerLeKer hH σ hsa hker = relaxedEffectiveOp hH σ := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa_clm : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    isSelfAdjoint_iff_isSymmetric.mpr hsa
  exact (isEffectiveOp_iff_eq_relaxedEffectiveOp hH hsa_clm hker _).mp
    (isEffectiveOp_effectiveOpOfKerLeKer hH σ hsa hker)

/-! ### Section 2: Necessary & Sufficient Conditions Under Upper-Left Self-Adjointness -/

/-- On a finite-dimensional Hilbert space, `zBlock11 hH σ` is invertible as a bounded operator if
and only if its kernel is trivial. -/
theorem isUnit_zBlock11_iff_ker_eq_bot (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsUnit (zBlock11 hH σ) ↔ LinearMap.ker (zBlock11 hH σ).toLinearMap = ⊥ := by
  have := hH.completeSpace₁
  rw [isUnit_iff_bijective, LinearMap.ker_eq_bot, coe_coe]
  exact ⟨fun h ↦ h.1, fun hinj ↦
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- Necessary and sufficient condition for existence of an effective operator of a
finite-dimensional Hilbert `Z`-problem with self-adjoint upper-left `2 × 2` block: an effective
operator exists if and only if `ker σ₁₁ ≤ ker σ₀₁`. -/
theorem exists_isEffectiveOp_iff_ker_le_ker (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    (∃ σ_star : ↥U →L[𝕜] ↥U, IsEffectiveOp hH σ σ_star) ↔
      LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
        LinearMap.ker (zBlock01 hH σ).toLinearMap := by
  refine ⟨?_, fun hker ↦ ⟨relaxedEffectiveOp hH σ, isEffectiveOp_relaxedEffectiveOp hH hsa hker⟩⟩
  rintro ⟨σ_star, hσ⟩ E' hE'
  rw [LinearMap.mem_ker, coe_coe] at hE' ⊢
  have hsol : IsZSolution hH σ 0 (zBlock01 hH σ E', E', zBlock21 hH σ E') := by
    rw [isZSolution_iff_blocks]
    simp [hE']
  have h0 := hσ 0 (zBlock01 hH σ E') E' (zBlock21 hH σ E') hsol
  simpa only [map_zero] using h0

/-- Necessary and sufficient condition for the `Z`-problem to admit a unique solution at some
`E₀ ∈ ↥U` under upper-left `2 × 2` self-adjointness: `ker σ₁₁ = ⊥`. -/
theorem exists_existsUnique_zSolution_iff_ker_eq_bot (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    (∃ E₀ : ↥U, ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol) ↔
      LinearMap.ker (zBlock11 hH σ).toLinearMap = ⊥ := by
  constructor
  · rintro ⟨E₀, ⟨J₀, E₁, J₁⟩, hsol, huniq⟩
    rw [eq_bot_iff]
    intro E' hE'
    rw [Submodule.mem_bot]
    rw [LinearMap.mem_ker, coe_coe] at hE'
    obtain ⟨h0, h1, h2⟩ := (isZSolution_iff_blocks hH σ E₀ (J₀, E₁, J₁)).mp hsol
    have hsol_sub : IsZSolution hH σ E₀
        (J₀ - zBlock01 hH σ E', E₁ - E', J₁ - zBlock21 hH σ E') := by
      rw [isZSolution_iff_blocks]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_sub, ← add_sub_assoc, h0]
      · rw [map_sub, hE', sub_zero, h1]
      · rw [map_sub, ← add_sub_assoc, h2]
    have heq := huniq _ hsol_sub
    have hE_eq : E₁ - E' = E₁ := congrArg (fun t : ↥U × ↥E × ↥J ↦ t.2.1) heq
    exact sub_eq_self.mp hE_eq
  · intro hbot
    have hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
        LinearMap.ker (zBlock01 hH σ).toLinearMap := hbot.symm ▸ bot_le
    refine ⟨0, (0, 0, 0), ?_, ?_⟩
    · dsimp only
      rw [isZSolution_iff_blocks]
      simp
    · rintro ⟨J₀, E', J'⟩ hsol
      obtain ⟨hJ₀, ⟨K, hK, rfl⟩, hJ'⟩ :=
        (isZSolution_iff_relaxed hH hsa hker 0 J₀ E' J').mp hsol
      rw [hbot, Submodule.mem_bot] at hK
      subst hK
      have hE' : -pinv (zBlock11 hH σ) (zBlock10 hH σ 0) + (0 : ↥E) = 0 := by simp
      rw [map_zero] at hJ₀
      rw [hE'] at hJ' ⊢
      simp only [map_zero, add_zero] at hJ'
      exact Prod.ext hJ₀ (Prod.ext rfl hJ')

/-- Under upper-left `2 × 2` self-adjointness, the `Z`-problem admits a unique solution at every
`E₀ ∈ ↥U` if and only if `ker σ₁₁ = ⊥`. -/
theorem forall_existsUnique_zSolution_iff_ker_eq_bot (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    (∀ E₀ : ↥U, ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol) ↔
      LinearMap.ker (zBlock11 hH σ).toLinearMap = ⊥ := by
  refine ⟨fun h ↦ (exists_existsUnique_zSolution_iff_ker_eq_bot hH hsa).mp ⟨0, h 0⟩,
    fun hbot E₀ ↦ ?_⟩
  have hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap := hbot.symm ▸ bot_le
  let E₁ : ↥E := -pinv (zBlock11 hH σ) (zBlock10 hH σ E₀)
  refine ⟨(relaxedEffectiveOp hH σ E₀, E₁, zBlock20 hH σ E₀ + zBlock21 hH σ E₁), ?_, ?_⟩
  · exact (isZSolution_iff_relaxed hH hsa hker _ _ _ _).mpr
      ⟨rfl, ⟨0, Submodule.zero_mem _, (add_zero _).symm⟩, rfl⟩
  · rintro ⟨J₀, E', J'⟩ hsol
    obtain ⟨hJ₀, ⟨K, hK, hE'⟩, hJ'⟩ :=
      (isZSolution_iff_relaxed hH hsa hker E₀ J₀ E' J').mp hsol
    rw [hbot, Submodule.mem_bot] at hK
    subst hK
    rw [add_zero] at hE'
    subst hE'
    exact Prod.ext hJ₀ (Prod.ext rfl hJ')

/-- Four-way `List.TFAE` equivalence for unique solvability of a finite-dimensional Hilbert
`Z`-problem with self-adjoint upper-left `2 × 2` block: unique solvability at some `E₀`, unique
solvability at all `E₀`, `ker σ₁₁ = ⊥`, and `IsUnit σ₁₁`. -/
theorem unique_zSolution_tfae (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    [∃ E₀ : ↥U, ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol,
     ∀ E₀ : ↥U, ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol,
     LinearMap.ker (zBlock11 hH σ).toLinearMap = ⊥,
     IsUnit (zBlock11 hH σ)].TFAE := by
  tfae_have 1 ↔ 3 := exists_existsUnique_zSolution_iff_ker_eq_bot hH hsa
  tfae_have 2 ↔ 3 := forall_existsUnique_zSolution_iff_ker_eq_bot hH hsa
  tfae_have 4 ↔ 3 := isUnit_zBlock11_iff_ker_eq_bot hH σ
  tfae_finish

/-! ### Section 3: Adjoint Equivariance & Self-Adjointness of `relaxedEffectiveOp` -/

/-- Adjoint equivariance of `relaxedEffectiveOp`: `(σ†)_* = (σ_*)†` for every bounded operator
`σ : H →L[𝕜] H`. -/
@[simp, grind =]
theorem relaxedEffectiveOp_adjoint (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    relaxedEffectiveOp hH (adjoint σ) = adjoint (relaxedEffectiveOp hH σ) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  rw [relaxedEffectiveOp_eq_sub, relaxedEffectiveOp_eq_sub, map_sub, adjoint_comp, adjoint_comp,
    zBlock00_adjoint, zBlock01_adjoint, zBlock11_adjoint, zBlock10_adjoint, pinv_adjoint,
    comp_assoc]

/-- Self-adjointness of `relaxedEffectiveOp hH σ` when the upper-left `2 × 2` block
`zBlockUpperLeft hH σ` is self-adjoint. -/
theorem isSelfAdjoint_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    IsSelfAdjoint (relaxedEffectiveOp hH σ) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  exact isSelfAdjoint_genSchurComp11 hsa

/-- Under upper-left `2 × 2` self-adjointness, the relaxed effective operators of `σ` and `σ†`
coincide. -/
theorem relaxedEffectiveOp_adjoint_eq_self (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ)) :
    relaxedEffectiveOp hH (adjoint σ) = relaxedEffectiveOp hH σ := by
  rw [relaxedEffectiveOp_adjoint, (isSelfAdjoint_relaxedEffectiveOp hH hsa).adjoint_eq]

/-! ### Section 4: Generalized Dirichlet Minimization Principle -/

private lemma coe_re_inner_self_of_isSelfAdjoint_local {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {T : K →L[𝕜] K} (hT : IsSelfAdjoint T) (x : K) :
    (RCLike.re ⟪x, T x⟫_𝕜 : 𝕜) = ⟪x, T x⟫_𝕜 := by
  have hsym : T.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hT
  rw [inner_re_symm]
  exact (hsym.coe_re_inner_apply_self x).trans (by simpa using hsym x x)

/-- Generalized Dirichlet minimization principle in `ComplexOrder`: under upper-left `2 × 2`
self-adjointness, `ker σ₁₁ ≤ ker σ₀₁`, and `0 ≤ σ₁₁`, `⟪E₀, σ_* E₀⟫_𝕜` is the minimum of
`⟪E₀ + E', σ (E₀ + E')⟫_𝕜` over `E' : ↥E`. -/
theorem isLeast_inner_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) (E₀ : ↥U) :
    IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
      ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜 := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  simp_rw [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀]
  exact isLeast_inner_genSchurComp11 hsa
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp] using h₁₁)
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry12_blockOp] using hker)
    E₀

/-- Real-part generalized Dirichlet minimization principle: under upper-left `2 × 2`
self-adjointness, `ker σ₁₁ ≤ ker σ₀₁`, and `0 ≤ σ₁₁`, `RCLike.re ⟪E₀, σ_* E₀⟫_𝕜` is the minimum
of `RCLike.re ⟪E₀ + E', σ (E₀ + E')⟫_𝕜` over `E' : ↥E`. -/
theorem isLeast_re_inner_relaxedEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) (E₀ : ↥U) :
    IsLeast (Set.range fun E' : ↥E ↦ RCLike.re ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
      (RCLike.re ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  simp_rw [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀]
  exact isLeast_re_inner_genSchurComp11 hsa
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp] using h₁₁)
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry12_blockOp] using hker)
    E₀

/-- Exact characterization of the minimizer affine subspace for the generalized Dirichlet
minimization principle in `ComplexOrder`. -/
theorem inner_add_eq_relaxedEffectiveOp_iff (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) (E₀ : ↥U) (E' : ↥E) :
    ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
        ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜 ↔
      ∃ K ∈ LinearMap.ker (zBlock11 hH σ).toLinearMap,
        E' = -pinv (zBlock11 hH σ) (zBlock10 hH σ E₀) + K := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  rw [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀ E', relaxedEffectiveOp_def]
  simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry21_blockOp] using
    inner_apply_toLp_eq_genSchurComp11_iff hsa
      (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp] using h₁₁)
      (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry12_blockOp] using hker)
      E₀ E'

/-- Real-part characterization of the minimizer affine subspace for the generalized Dirichlet
minimization principle. -/
theorem re_inner_add_eq_relaxedEffectiveOp_iff (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) (E₀ : ↥U) (E' : ↥E) :
    RCLike.re ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
        RCLike.re ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜 ↔
      ∃ K ∈ LinearMap.ker (zBlock11 hH σ).toLinearMap,
        E' = -pinv (zBlock11 hH σ) (zBlock10 hH σ E₀) + K := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hSsa := isSelfAdjoint_relaxedEffectiveOp hH hsa
  rw [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀ E', ← RCLike.ofReal_inj (K := 𝕜),
    coe_re_inner_self_of_isSelfAdjoint_local hsa,
    coe_re_inner_self_of_isSelfAdjoint_local hSsa,
    ← inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀ E']
  exact inner_add_eq_relaxedEffectiveOp_iff hH hsa hker h₁₁ E₀ E'

/-- `relaxedEffectiveOp hH σ` is the unique self-adjoint operator on `↥U` satisfying the
generalized Dirichlet minimization principle. -/
theorem existsUnique_isSelfAdjoint_relaxedDirichletMin (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) :
    ∃! T : ↥U →L[𝕜] ↥U, IsSelfAdjoint T ∧
      ∀ E₀ : ↥U,
        IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
          ⟪E₀, T E₀⟫_𝕜 := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  simp_rw [inner_apply_add_coe_eq_zBlockUpperLeft hH σ]
  exact existsUnique_isSelfAdjoint_isLeast_genSchurComp11 hsa
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp] using h₁₁)
    (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry12_blockOp] using hker)

/-- Loewner upper bound `relaxedEffectiveOp hH σ ≤ zBlock00 hH σ` under the generalized Dirichlet
hypotheses. -/
theorem relaxedEffectiveOp_le_zBlock00 (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : IsSelfAdjoint (zBlockUpperLeft hH σ))
    (hker : LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap)
    (h₁₁ : 0 ≤ zBlock11 hH σ) :
    relaxedEffectiveOp hH σ ≤ zBlock00 hH σ := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  simpa only [relaxedEffectiveOp_def, zBlockUpperLeft_def, blockEntry11_blockOp] using
    genSchurComp11_le_blockEntry11 hsa
      (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp] using h₁₁)
      (by simpa only [zBlockUpperLeft_def, blockEntry22_blockOp, blockEntry12_blockOp] using hker)

/-! ### Section 5: Positivity Sufficient Conditions & Two-Sided Loewner Bounds -/

/-- Positivity `0 ≤ zBlockUpperLeft hH σ` implies `IsSelfAdjoint (zBlockUpperLeft hH σ)`. -/
theorem isSelfAdjoint_zBlockUpperLeft_of_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hUL : 0 ≤ zBlockUpperLeft hH σ) :
    IsSelfAdjoint (zBlockUpperLeft hH σ) :=
  (nonneg_iff_isPositive.mp hUL).isSelfAdjoint

omit [FiniteDimensional 𝕜 H] in
/-- Positivity `0 ≤ zBlockUpperLeft hH σ` implies `0 ≤ zBlock11 hH σ`. -/
theorem zBlock11_nonneg_of_zBlockUpperLeft_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hUL : 0 ≤ zBlockUpperLeft hH σ) :
    0 ≤ zBlock11 hH σ := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa : IsSelfAdjoint
      (blockOp (zBlock00 hH σ) (zBlock01 hH σ) (zBlock10 hH σ) (zBlock11 hH σ)) := by
    rw [← zBlockUpperLeft_def]
    exact (nonneg_iff_isPositive.mp hUL).isSelfAdjoint
  have h01 := (isSelfAdjoint_blockOp_iff.mp hsa).2.2
  have hblk : 0 ≤ blockOp (zBlock00 hH σ) ((zBlock10 hH σ)†) (zBlock10 hH σ) (zBlock11 hH σ) := by
    rwa [← h01, ← zBlockUpperLeft_def]
  exact nonneg_right_of_blockOp_nonneg hblk

omit [FiniteDimensional 𝕜 H] in
/-- Positivity `0 ≤ zBlockUpperLeft hH σ` implies the kernel inclusion `ker σ₁₁ ≤ ker σ₀₁`. -/
theorem ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hUL : 0 ≤ zBlockUpperLeft hH σ) :
    LinearMap.ker (zBlock11 hH σ).toLinearMap ≤
      LinearMap.ker (zBlock01 hH σ).toLinearMap := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  simpa only [blockEntry22_zBlockUpperLeft, blockEntry12_zBlockUpperLeft] using
    ker_blockEntry22_le_ker_blockEntry12_of_nonneg hUL

/-- Under `0 ≤ zBlockUpperLeft hH σ`, `relaxedEffectiveOp hH σ` is the unique effective operator,
is self-adjoint, satisfies the generalized Dirichlet minimization principle, and obeys the
two-sided Loewner bounds `0 ≤ relaxedEffectiveOp hH σ ≤ zBlock00 hH σ`. -/
theorem relaxedEffectiveOp_nonneg_and_le_of_zBlockUpperLeft_nonneg
    (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (hUL : 0 ≤ zBlockUpperLeft hH σ) :
    IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) ∧
      IsSelfAdjoint (relaxedEffectiveOp hH σ) ∧
      (∀ E₀ : ↥U,
        IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
          ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜) ∧
      0 ≤ relaxedEffectiveOp hH σ ∧
      relaxedEffectiveOp hH σ ≤ zBlock00 hH σ := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa := isSelfAdjoint_zBlockUpperLeft_of_nonneg hH hUL
  have h11 := zBlock11_nonneg_of_zBlockUpperLeft_nonneg hH hUL
  have hker := ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg hH hUL
  obtain ⟨h0, hle⟩ := nonneg_genSchurComp11_of_nonneg hUL
  refine ⟨isEffectiveOp_relaxedEffectiveOp hH hsa hker,
    isSelfAdjoint_relaxedEffectiveOp hH hsa,
    isLeast_inner_relaxedEffectiveOp hH hsa hker h11, ?_, ?_⟩
  · rwa [relaxedEffectiveOp_def]
  · rw [relaxedEffectiveOp_def]
    simpa only [blockEntry11_zBlockUpperLeft] using hle

/-- Under `0 ≤ σ`, `relaxedEffectiveOp hH σ` is the unique effective operator, is self-adjoint,
satisfies the generalized Dirichlet minimization principle, and obeys the two-sided Loewner
bounds `0 ≤ relaxedEffectiveOp hH σ ≤ zBlock00 hH σ`. -/
theorem relaxedEffectiveOp_nonneg_and_le_of_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    IsEffectiveOp hH σ (relaxedEffectiveOp hH σ) ∧
      IsSelfAdjoint (relaxedEffectiveOp hH σ) ∧
      (∀ E₀ : ↥U,
        IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
          ⟪E₀, relaxedEffectiveOp hH σ E₀⟫_𝕜) ∧
      0 ≤ relaxedEffectiveOp hH σ ∧
      relaxedEffectiveOp hH σ ≤ zBlock00 hH σ :=
  relaxedEffectiveOp_nonneg_and_le_of_zBlockUpperLeft_nonneg hH (zBlockUpperLeft_nonneg hH hσ)

end DirectRelaxedZProblem

end Papers.arxiv_2210_05761
