module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Kruse, Christian Seifert, "A note
   on the Lumer--Phillips theorem for bi-continuous semigroups", arXiv:2206.00887,
   https://arxiv.org/abs/2206.00887, DOI: https://doi.org/10.4171/ZAA/1709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.MixedTopology
public import PaperLib.Analysis.LocallyConvex.SubmixedTopology
public import PaperLib.Analysis.LocallyConvex.SaksCompleteness
public import PaperLib.Analysis.Semigroups.LocallyConvexDissipative
public import PaperLib.Analysis.Semigroups.BiContinuous
public import PaperLib.Analysis.Semigroups.BiContinuousGeneration

import PaperLib.Analysis.Semigroups.SemigroupLumerPhillips
import PaperLib.Analysis.Semigroups.BiContinuousYosida
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 3 (Part 2): Equicontinuity, Dissipativity, Rescaling, and Erratum 2

This module formalizes items 3.21–3.23 and the rescaling theorem in Remark 3.25 of Karsten Kruse
and Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous semigroups*
(`arXiv:2206.00887v2`, `lumer_phillips-rev01.tex`, lines 963–1080),
together with a complete formal counterexample disproving the unguarded contraction claim in Remark
3.22 and the sharp repaired versions, using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2206.00887v2`)

* Proposition 3.21 (`prop:gen_bi_cont_contraction`, lines 963–1013):
  `biContinuous_contraction_seminorms_iff_between`, and specializations
  `biContinuous_contraction_seminorms_iff_coarse`, `_submixed`, `_mixed`.
* Remark 3.22 (first part, lines 1019–1023):
  `exists_normingSeminormSystem_coarse_submixed_mixed`.
* Remark 3.22 (Erratum 2 counterexample, lines 1024–1030):
  `trivialSaks`, `erratum2Semigroup`, `erratum2Semigroup_hasType_zero`,
  `erratum2Semigroup_coarse_equicontinuous`, `erratum2Semigroup_mixed_equicontinuous`,
  `erratum2Semigroup_not_contraction`,
  `erratum2Semigroup_not_exists_normingSeminormSystem_contractive`, `erratum2_disproof`.
* Remark 3.22 (sharp repairs):
  `orbitSupSeminorm`, `orbitSupSeminormSystem`,
  `isNormingSeminormSystem_orbitSupSeminormSystem`,
  `exists_normingSeminormSystem_contractive_of_rescale`,
  `exists_normingSeminormSystem_contractive_of_exp_one_nonneg`, and specializations to `τ`, `γ_s`,
  `γ`.
* Proposition 3.23 (`prop:mixed_equi_diss`, lines 1035–1048):
  `mixed_equicontinuous_iff_exists_seminormDissipative`.
* Remark 3.25 (rescaling characterization, lines 1074–1079):
  `exists_rescale_mixed_equicontinuous_and_seminormDissipative`.

## Formalization Notes

* **Erratum 2 (`lumer_phillips-rev01.tex`, Remark 3.22, lines 1024–1030)**: The paper asserts that
  for any `τ`-bi-continuous, `υ`-equicontinuous semigroup `T` of type `ω`, the rescaled semigroup
  `t ↦ e^{-ω t} T(t)` is a `υ`-equicontinuous contraction semigroup and admits a norming directed
  system `Γ_υ` generating `υ` with `p(e^{-ω t} T(t) x) ≤ p(x)` for all `t ≥ 0`, `p ∈ Γ_υ`, and
  `x ∈ X`. Under Definition 2.8 (iii), having type `ω` only guarantees `‖T(t)‖ ≤ M e^{ω t}` for
  some `M ≥ 1` (not necessarily `M = 1`), and `υ`-equicontinuity of `e^{-ω t} T(t)` can also fail
  when `ω < 0`. Even for `ω = 0` on the complete finite-dimensional Saks space `trivialSaks = (ℝ²,
  ‖·‖_∞, τ_{‖·‖})`, the semigroup `T(t)(x₀, x₁) = (x₀ + (1 - e^{-t}) x₁, e^{-t} x₁)` has type
  `0` (with `M = 2`), is `τ`- and `γ`-equicontinuous, yet satisfies `‖T(1)(1, 1)‖_∞ = 2 - e⁻¹ > 1`,
  so `T.rescale 0` is not a contraction and cannot contract any norming seminorm system for `τ`.
  The sharp repair requires `T.rescale ω` to be both a contraction and `υ`-equicontinuous (which
  holds automatically whenever `‖T(t)‖ ≤ e^{ω t}` with `M = 1` and `ω ≥ 0`, and `T` is
  `υ`-equicontinuous).
-/

public section

namespace Papers.arxiv_2206_00887

open Filter Function Set Topology LocallyConvex
open scoped NNReal

universe u v

/-- Underlying linear map of a norm-bounded linear operator (pinned to the norm topology so local
coarser topologies `υ : TopologicalSpace X` do not shadow `UniformSpace.toTopologicalSpace`). -/
def normCLMToLinearMap {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] X) : X →ₗ[𝕜] X :=
  L.toLinearMap

@[simp]
theorem normCLMToLinearMap_apply {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] X) (x : X) : normCLMToLinearMap L x = L x := by rfl

theorem normCLMToLinearMap_def {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] X) : normCLMToLinearMap L = L.toLinearMap := by rfl

/-! ### 1. Characterization of Contractive Bi-Continuous Semigroups (Proposition 3.21) -/

section Proposition321

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Proposition 3.21** (`prop:gen_bi_cont_contraction`, `lumer_phillips-rev01.tex:963–1013`):
for a sequentially complete Saks space `(X, ‖·‖, τ)`, a Hausdorff locally convex topology `υ` with
`τ ⊆ υ ⊆ τ_{‖·‖}` such that `γ`-convergent sequences are `υ`-convergent, and a bi-densely
defined operator `(A, D(A))`, `A` generates a `τ`-bi-continuous contraction semigroup contracting a
norming directed system `Γ_υ` for `υ` if and only if `λ • I - A` is surjective for some `λ > 0`
and `A` is `Γ_υ`-dissipative for some norming directed system `Γ_υ` generating `υ`. -/
theorem biContinuous_contraction_seminorms_iff_between (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {υ : TopologicalSpace X} [IsHausdorffLCS 𝕜 υ]
    (h_norm_υ : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ υ)
    (h_υ_coarse : υ ≤ S.coarseTopology)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) :
    (∃ T : BiContinuousSemigroup S, T.generator = A ∧ T.IsContraction ∧
        ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 υ Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) ↔
      (∃ lam : ℝ, 0 < lam ∧
          Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
        ∃ Γ : Set (Seminorm 𝕜 X),
          IsNormingSeminormSystem 𝕜 υ Γ ∧ A.IsSeminormDissipative Γ := by
  let _ := h_norm_υ
  let _ := ‹IsHausdorffLCS 𝕜 υ›
  have h := BiContinuousSemigroup.biContinuous_contraction_seminorms_iff h_υ_coarse h_seq hD
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨T, hgen, hT, Γ, hΓ, hcontr⟩
    exact ⟨T, Γ, hT, hgen, hΓ, hcontr⟩
  · rintro ⟨T, Γ, hT, hgen, hΓ, hcontr⟩
    exact ⟨T, hgen, hT, Γ, hΓ, hcontr⟩

/-- **Proposition 3.21** specialized to `υ = S.coarseTopology` (`τ`). -/
theorem biContinuous_contraction_seminorms_iff_coarse (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) :
    (∃ T : BiContinuousSemigroup S, T.generator = A ∧ T.IsContraction ∧
        ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.coarseTopology Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) ↔
      (∃ lam : ℝ, 0 < lam ∧
          Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
        ∃ Γ : Set (Seminorm 𝕜 X),
          IsNormingSeminormSystem 𝕜 S.coarseTopology Γ ∧ A.IsSeminormDissipative Γ :=
  biContinuous_contraction_seminorms_iff_between S S.norm_le_coarse le_rfl
    (fun _ _ hu ↦ (S.tendsto_mixedTopology_iff.mp hu).2) hD

/-- **Proposition 3.21** specialized to `υ = S.submixedTopology` (`γ_s`). -/
theorem biContinuous_contraction_seminorms_iff_submixed (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) :
    (∃ T : BiContinuousSemigroup S, T.generator = A ∧ T.IsContraction ∧
        ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.submixedTopology Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) ↔
      (∃ lam : ℝ, 0 < lam ∧
          Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
        ∃ Γ : Set (Seminorm 𝕜 X),
          IsNormingSeminormSystem 𝕜 S.submixedTopology Γ ∧ A.IsSeminormDissipative Γ := by
  have _ : IsHausdorffLCS 𝕜 S.submixedTopology := by
    rw [S.submixedTopology_def]
    exact S.isHausdorffLCS_submixedOf S.isNormingSeminormSystem_canonicalSeminorms
  exact biContinuous_contraction_seminorms_iff_between S S.norm_le_submixed S.submixed_le_coarse
    (fun _ _ hu ↦ S.tendsto_submixedTopology_iff.mpr hu) hD

/-- **Proposition 3.21** specialized to `υ = S.mixedTopology` (`γ`). -/
theorem biContinuous_contraction_seminorms_iff_mixed (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) :
    (∃ T : BiContinuousSemigroup S, T.generator = A ∧ T.IsContraction ∧
        ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.mixedTopology Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : X, p (T t x) ≤ p x) ↔
      (∃ lam : ℝ, 0 < lam ∧
          Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
        ∃ Γ : Set (Seminorm 𝕜 X),
          IsNormingSeminormSystem 𝕜 S.mixedTopology Γ ∧ A.IsSeminormDissipative Γ :=
  biContinuous_contraction_seminorms_iff_between S S.norm_le_mixed S.mixed_le_coarse
    (fun _ _ hu ↦ hu) hD

end Proposition321

/-! ### 2. Norming Systems for `τ`, `γ_s`, `γ` (Remark 3.22, Part 1) -/

section Remark322Norming

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 3.22 (first part)** (`lumer_phillips-rev01.tex:1019–1023`): for a Saks space `S`
(in particular, sequentially complete), each of the three topologies `τ = S.coarseTopology`,
`γ_s = S.submixedTopology`, and `γ = S.mixedTopology` admits a norming directed system of
continuous seminorms generating it. -/
theorem exists_normingSeminormSystem_coarse_submixed_mixed (S : SaksSpace 𝕜 X) :
    (∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) ∧
      (∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.submixedTopology Γ) ∧
      (∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.mixedTopology Γ) := by
  refine ⟨⟨S.canonicalSeminorms, S.isNormingSeminormSystem_canonicalSeminorms⟩,
    ⟨submixedUnitSeminorms 𝕜 fun _ hp ↦ S.isNormingSeminormSystem_canonicalSeminorms.le_norm_of_mem
        hp, ?_⟩,
    ⟨S.mixedCanonicalSeminorms, S.isNormingSeminormSystem_mixedCanonicalSeminorms⟩⟩
  rw [S.submixedTopology_def, S.submixedTopologyOf_def]
  exact isNormingSeminormSystem_submixedUnitSeminorms S.isNormingSeminormSystem_canonicalSeminorms

end Remark322Norming

/-! ### 3. Erratum 2 Counterexample to Remark 3.22 -/

section Erratum2

private lemma withSeminorms_singleton_norm_finTwo :
    WithSeminorms (fun p : ({normSeminorm ℝ (Fin 2 → ℝ)} : Set (Seminorm ℝ (Fin 2 → ℝ))) ↦
      p.1.comp (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).symm.toLinearMap) := by
  have h0 : WithSeminorms (fun _ : Unit ↦
      (normSeminorm ℝ (Fin 2 → ℝ)).comp (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).symm.toLinearMap) := by
    have h1 := LinearMap.withSeminorms_induced (norm_withSeminorms ℝ (Fin 2 → ℝ))
      (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).symm.toLinearMap
    exact WithSeminorms.mk (induced_id.symm.trans (h1.topology_eq_withSeminorms (topology := _)))
  refine h0.congr
    (fun p ↦ ⟨{()}, 1, fun x ↦ by
      have hp : p.1 = normSeminorm ℝ (Fin 2 → ℝ) := mem_singleton_iff.mp p.2
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      rw [hp]⟩)
    (fun _ ↦ ⟨{⟨normSeminorm ℝ (Fin 2 → ℝ), mem_singleton _⟩}, 1, fun x ↦ by
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      exact le_rfl⟩)

/-- The trivial Saks space `(Fin 2 → ℝ, ‖·‖_∞, τ_{‖·‖})` whose coarse topology is the norm
topology on `Fin 2 → ℝ`. -/
noncomputable def trivialSaks : SaksSpace ℝ (Fin 2 → ℝ) where
  coarseTopology := UniformSpace.toTopologicalSpace
  isHausdorffLCS_coarse :=
    IsHausdorffLCS.of_locallyConvexSpace (𝕜 := ℝ) (X := Fin 2 → ℝ)
      (υ := UniformSpace.toTopologicalSpace)
      inferInstance inferInstance inferInstance inferInstance
  norm_le_coarse := le_rfl
  exists_normingSystem := by
    refine ⟨{normSeminorm ℝ (Fin 2 → ℝ)}, ?_⟩
    refine isNormingSeminormSystem_iff.mpr ⟨isSeminormSystem_iff.mpr
      ⟨⟨normSeminorm ℝ (Fin 2 → ℝ), mem_singleton _⟩, fun p₁ hp₁ p₂ hp₂ ↦
        ⟨normSeminorm ℝ (Fin 2 → ℝ), mem_singleton _,
          (mem_singleton_iff.mp hp₁) ▸ le_rfl, (mem_singleton_iff.mp hp₂) ▸ le_rfl⟩,
        withSeminorms_singleton_norm_finTwo⟩, ?_, ?_⟩
    · intro p hp x
      rw [mem_singleton_iff.mp hp]
      rfl
    · intro x
      have himg : (fun p : Seminorm ℝ (Fin 2 → ℝ) ↦ p x) ''
          ({normSeminorm ℝ (Fin 2 → ℝ)} : Set (Seminorm ℝ (Fin 2 → ℝ))) = {‖x‖} := by
        ext r; simp
      rw [himg, csSup_singleton]

theorem trivialSaks_coarseTopology :
    trivialSaks.coarseTopology = UniformSpace.toTopologicalSpace := by rfl

@[simp]
theorem trivialSaks_mixedTopology :
    trivialSaks.mixedTopology = UniformSpace.toTopologicalSpace :=
  le_antisymm (trivialSaks.mixed_le_coarse.trans_eq trivialSaks_coarseTopology)
    trivialSaks.norm_le_mixed

/-- `trivialSaks` is a complete Saks space. -/
theorem completeSpace_trivialSaks_mixed : CompleteSpace trivialSaks.Mixed :=
  trivialSaks.completeSpace_mixed_of_isCompact_closedBall_coarse (isCompact_closedBall 0 1)

/-- `trivialSaks` is a C-sequential Saks space. -/
theorem isCSequential_trivialSaks_mixed : IsCSequential trivialSaks.Mixed :=
  @SaksSpace.isCSequential_mixed_of_firstCountable_coarse ℝ _ (Fin 2 → ℝ) _ _ _ trivialSaks
    _ _ (inferInstance : FirstCountableTopology (Fin 2 → ℝ))

private noncomputable def erratum2Fun (t : ℝ≥0) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 0 + (1 - Real.exp (-(t : ℝ))) * x 1 else Real.exp (-(t : ℝ)) * x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp only [Pi.add_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte,
      Fin.mk_one, one_ne_zero] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
      Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] <;> ring

private lemma erratum2Fun_norm_le (t : ℝ≥0) (x : Fin 2 → ℝ) : ‖erratum2Fun t x‖ ≤ 2 * ‖x‖ := by
  have hexp_pos : 0 < Real.exp (-(t : ℝ)) := Real.exp_pos _
  have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)
  have h1_nonneg : 0 ≤ 1 - Real.exp (-(t : ℝ)) := sub_nonneg.mpr hexp_le
  have h1_le : 1 - Real.exp (-(t : ℝ)) ≤ 1 := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  dsimp only [erratum2Fun, LinearMap.coe_mk, AddHom.coe_mk]
  have hx0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
  have hx1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
  split_ifs
  · calc |x 0 + (1 - Real.exp (-(t : ℝ))) * x 1|
        ≤ |x 0| + |(1 - Real.exp (-(t : ℝ))) * x 1| := abs_add_le _ _
      _ = |x 0| + (1 - Real.exp (-(t : ℝ))) * |x 1| := by
          rw [abs_mul, abs_of_nonneg h1_nonneg]
      _ ≤ ‖x‖ + 1 * ‖x‖ := add_le_add hx0 (mul_le_mul h1_le hx1 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖x‖ := by ring
  · calc |Real.exp (-(t : ℝ)) * x 1| = Real.exp (-(t : ℝ)) * |x 1| := by
          rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ 1 * ‖x‖ := mul_le_mul hexp_le hx1 (abs_nonneg _) zero_le_one
      _ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]

private noncomputable def erratum2CLM (t : ℝ≥0) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (erratum2Fun t).mkContinuous 2 (erratum2Fun_norm_le t)

private lemma erratum2CLM_apply (t : ℝ≥0) (x : Fin 2 → ℝ) (i : Fin 2) :
    erratum2CLM t x i =
      if i = 0 then x 0 + (1 - Real.exp (-(t : ℝ))) * x 1 else Real.exp (-(t : ℝ)) * x 1 := by
  rfl

/-- Concrete counterexample semigroup on `trivialSaks` for **Erratum 2** (Remark 3.22):
`T(t)(x₀, x₁) = (x₀ + (1 - e^{-t}) x₁, e^{-t} x₁)`. -/
noncomputable def erratum2Semigroup : BiContinuousSemigroup trivialSaks where
  toFun := erratum2CLM
  map_zero' := by
    ext x i
    rw [erratum2CLM_apply]
    simp only [NNReal.coe_zero, neg_zero, Real.exp_zero, sub_self, zero_mul, add_zero, one_mul,
      ContinuousLinearMap.id_apply]
    fin_cases i <;> simp
  map_add' t s := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply]
    rw [erratum2CLM_apply (t + s) x i, erratum2CLM_apply t (erratum2CLM s x) i, NNReal.coe_add]
    have h0 : (erratum2CLM s x) 0 = x 0 + (1 - Real.exp (-(s : ℝ))) * x 1 := by
      simp [erratum2CLM_apply]
    have h1 : (erratum2CLM s x) 1 = Real.exp (-(s : ℝ)) * x 1 := by
      simp [erratum2CLM_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h0, h1]
      rw [show -((t : ℝ) + (s : ℝ)) = -(t : ℝ) + -(s : ℝ) by ring, Real.exp_add]
      ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, h1]
      rw [show -((t : ℝ) + (s : ℝ)) = -(t : ℝ) + -(s : ℝ) by ring, Real.exp_add]
      ring
  coarse_strongly_continuous' x := by
    change Continuous (fun t : ℝ≥0 ↦ erratum2CLM t x)
    refine continuous_pi fun i ↦ ?_
    simp_rw [erratum2CLM_apply]
    have hexp : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) :=
      Real.continuous_exp.comp continuous_subtype_val.neg
    split_ifs
    · exact continuous_const.add ((continuous_const.sub hexp).mul continuous_const)
    · exact hexp.mul continuous_const
  exp_bounded' := ⟨2, 0, by norm_num, fun t ↦ by
    simpa using ContinuousLinearMap.opNorm_le_bound _ zero_le_two (erratum2Fun_norm_le t)⟩
  locally_bi_equicontinuous' T₀ u x _ hu := by
    rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero trivialSaks.Coarse,
      tendsto_comap_iff]
    have heq : ((fun p : trivialSaks.Coarse × trivialSaks.Coarse ↦ p.2 - p.1) ∘
        fun q : ℕ × ℝ≥0 ↦ ((0 : ℝ≥0 → trivialSaks.Coarse) q.2,
          toWithLinTop ℝ trivialSaks.coarseTopology (erratum2CLM q.2 (u q.1 - x)))) =
        fun q : ℕ × ℝ≥0 ↦ toWithLinTop ℝ trivialSaks.coarseTopology
          (erratum2CLM q.2 (u q.1 - x)) := by
      ext q; simp
    rw [heq]
    change Tendsto (fun q : ℕ × ℝ≥0 ↦ (erratum2CLM q.2 (u q.1 - x) : Fin 2 → ℝ))
      (atTop ×ˢ 𝓟 (Icc 0 T₀)) (𝓝 (0 : Fin 2 → ℝ))
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hu_norm : Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (sub_self x ▸ (show Tendsto u atTop (𝓝 x) from hu).sub_const x)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hu_norm).2 (ε / 2) (by positivity))
    refine mem_prod_iff.mpr ⟨Ici N, eventually_ge_atTop N, Icc 0 T₀, mem_principal_self _, ?_⟩
    rintro ⟨n, t⟩ ⟨hn, _⟩
    change dist (erratum2CLM t (u n - x)) 0 < ε
    rw [dist_zero_right]
    calc ‖erratum2CLM t (u n - x)‖ ≤ 2 * ‖u n - x‖ := erratum2Fun_norm_le t (u n - x)
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hN n hn) zero_lt_two
      _ = ε := mul_div_cancel₀ _ two_ne_zero

theorem erratum2Semigroup_def (t : ℝ≥0) (x : Fin 2 → ℝ) :
    erratum2Semigroup t x =
      fun i : Fin 2 ↦
        if i = 0 then x 0 + (1 - Real.exp (-(t : ℝ))) * x 1 else Real.exp (-(t : ℝ)) * x 1 := by
  ext i; rfl

@[simp]
theorem erratum2Semigroup_apply (t : ℝ≥0) (x : Fin 2 → ℝ) (i : Fin 2) :
    erratum2Semigroup t x i =
      if i = 0 then x 0 + (1 - Real.exp (-(t : ℝ))) * x 1 else Real.exp (-(t : ℝ)) * x 1 := by
  rfl

/-- `erratum2Semigroup` has type `ω = 0` (with constant `M = 2`). -/
theorem erratum2Semigroup_hasType_zero : erratum2Semigroup.HasType 0 :=
  (erratum2Semigroup.hasType_iff 0).mpr ⟨2, by norm_num, fun t ↦ by
    simpa using ContinuousLinearMap.opNorm_le_bound _ zero_le_two (erratum2Fun_norm_le t)⟩

private lemma erratum2Semigroup_equicontinuous_of_eq {υ : TopologicalSpace (Fin 2 → ℝ)}
    (hυ : υ = UniformSpace.toTopologicalSpace) :
    IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop ℝ υ).toLinearMap.comp
        ((normCLMToLinearMap (erratum2Semigroup t)).comp (toWithLinTop ℝ υ).symm.toLinearMap)) := by
  subst hυ
  rw [isEquicontinuousFamily_iff]
  intro q hq
  have hq₀ : @Continuous (Fin 2 → ℝ) ℝ UniformSpace.toTopologicalSpace _
      (q.comp (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).toLinearMap) := hq
  obtain ⟨C, hC_pos, hC⟩ := Seminorm.bound_of_continuous_normedSpace _ hq₀
  let Cnn : ℝ≥0 := ⟨C, hC_pos.le⟩
  let r : Seminorm ℝ (WithLinTop (UniformSpace.toTopologicalSpace :
      TopologicalSpace (Fin 2 → ℝ))) :=
    (2 * Cnn) • (normSeminorm ℝ (Fin 2 → ℝ)).comp
      (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).symm.toLinearMap
  have hr_cont : Continuous r := by
    change Continuous (fun y : WithLinTop (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ)) ↦
      ((2 * Cnn : ℝ≥0) : ℝ) * ‖(toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
        TopologicalSpace (Fin 2 → ℝ))).symm y‖)
    exact continuous_const.mul (continuous_norm.comp continuous_id)
  refine ⟨r, hr_cont, fun t x ↦ ?_⟩
  let y : Fin 2 → ℝ := (toWithLinTop ℝ (UniformSpace.toTopologicalSpace :
    TopologicalSpace (Fin 2 → ℝ))).symm x
  calc q (toWithLinTop ℝ _ (erratum2Semigroup t y))
      ≤ C * ‖erratum2Semigroup t y‖ := hC (erratum2Semigroup t y)
    _ ≤ C * (2 * ‖y‖) := mul_le_mul_of_nonneg_left (erratum2Fun_norm_le t y) hC_pos.le
    _ = ((2 * Cnn : ℝ≥0) : ℝ) * ‖y‖ := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat]; change C * (2 * ‖y‖) = 2 * C * ‖y‖; ring
    _ = r x := rfl

/-- `erratum2Semigroup` is `τ`-equicontinuous on `trivialSaks.Coarse`. -/
theorem erratum2Semigroup_coarse_equicontinuous :
    IsEquicontinuousFamily (E := trivialSaks.Coarse) ℝ≥0 (fun t ↦
      (toWithLinTop ℝ trivialSaks.coarseTopology).toLinearMap.comp
        ((erratum2Semigroup t).toLinearMap.comp
          (toWithLinTop ℝ trivialSaks.coarseTopology).symm.toLinearMap)) :=
  erratum2Semigroup_equicontinuous_of_eq trivialSaks_coarseTopology

/-- `erratum2Semigroup` is `γ`-equicontinuous on `trivialSaks.Mixed`. -/
theorem erratum2Semigroup_mixed_equicontinuous :
    IsEquicontinuousFamily (E := trivialSaks.Mixed) ℝ≥0 (fun t ↦
      (toWithLinTop ℝ trivialSaks.mixedTopology).toLinearMap.comp
        ((erratum2Semigroup t).toLinearMap.comp
          (toWithLinTop ℝ trivialSaks.mixedTopology).symm.toLinearMap)) :=
  erratum2Semigroup_equicontinuous_of_eq trivialSaks_mixedTopology

private lemma norm_ones_finTwo : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · have h0 := norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0
    simpa using h0

private lemma norm_erratum2_one_ones :
    ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ = 2 - Real.exp (-1) := by
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hval : erratum2Semigroup.rescale 0 1 ![1, 1] =
      ![2 - Real.exp (-1), Real.exp (-1)] := by
    ext i
    rw [BiContinuousSemigroup.rescale_apply_real]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, erratum2Semigroup_apply,
      NNReal.coe_one]
    fin_cases i
    · simp; ring
    · simp
  rw [hval]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs]
      rw [abs_of_pos hexp_pos]
      linarith
  · have h0 := norm_le_pi_norm (![2 - Real.exp (-1), Real.exp (-1)] : Fin 2 → ℝ) 0
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 - Real.exp (-1))] using h0

/-- **Erratum 2 (Part A)**: `erratum2Semigroup.rescale 0` is NOT a contraction semigroup, since
`‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ = 2 - e⁻¹ > 1 = ‖![1, 1]‖`. -/
theorem erratum2Semigroup_not_contraction :
    ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ = 2 - Real.exp (-1) ∧
      ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 ∧
      1 < ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ ∧
      ¬ (erratum2Semigroup.rescale 0).IsContraction := by
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnorm_eq : ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ = 2 - Real.exp (-1) :=
    norm_erratum2_one_ones
  have hgt : 1 < ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ := by linarith
  refine ⟨hnorm_eq, norm_ones_finTwo, hgt, fun hcontr ↦ ?_⟩
  have h1 := ((BiContinuousSemigroup.isContraction_iff _).mp hcontr) 1
  have hle : ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ ≤ ‖(![1, 1] : Fin 2 → ℝ)‖ :=
    ((erratum2Semigroup.rescale 0 1).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h1)
  linarith [norm_ones_finTwo]

/-- **Erratum 2 (Part B)**: there is NO norming seminorm system `Γ` generating
`trivialSaks.coarseTopology` contracted by `erratum2Semigroup.rescale 0`. -/
theorem erratum2Semigroup_not_exists_normingSeminormSystem_contractive :
    ¬ ∃ Γ : Set (Seminorm ℝ (Fin 2 → ℝ)),
        IsNormingSeminormSystem ℝ trivialSaks.coarseTopology Γ ∧
          ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : Fin 2 → ℝ, p (erratum2Semigroup.rescale 0 t x) ≤ p x := by
  rintro ⟨Γ, hΓ, hcontr⟩
  have hgt : 1 < ‖erratum2Semigroup.rescale 0 1 ![1, 1]‖ :=
    erratum2Semigroup_not_contraction.2.2.1
  obtain ⟨p, hp, hplt⟩ := hΓ.exists_lt_of_lt_norm hgt
  have h1 := hcontr 1 p hp ![1, 1]
  have h2 := hΓ.le_norm_of_mem hp ![1, 1]
  linarith [norm_ones_finTwo]

/-- **Erratum 2 summary disproof** for Remark 3.22 (`lumer_phillips-rev01.tex:1024–1030`): on the
complete, C-sequential Saks space `trivialSaks`, `erratum2Semigroup` is `τ`-bi-continuous, `τ`- and
`γ`-equicontinuous, and of type `0`, yet `erratum2Semigroup.rescale 0` is neither a contraction
nor admits a norming generating seminorm system contracted by `erratum2Semigroup.rescale 0`. -/
theorem erratum2_disproof :
    CompleteSpace trivialSaks.Mixed ∧
      IsCSequential trivialSaks.Mixed ∧
      erratum2Semigroup.HasType 0 ∧
      IsEquicontinuousFamily (E := trivialSaks.Coarse) ℝ≥0 (fun t ↦
        (toWithLinTop ℝ trivialSaks.coarseTopology).toLinearMap.comp
          ((erratum2Semigroup t).toLinearMap.comp
            (toWithLinTop ℝ trivialSaks.coarseTopology).symm.toLinearMap)) ∧
      IsEquicontinuousFamily (E := trivialSaks.Mixed) ℝ≥0 (fun t ↦
        (toWithLinTop ℝ trivialSaks.mixedTopology).toLinearMap.comp
          ((erratum2Semigroup t).toLinearMap.comp
            (toWithLinTop ℝ trivialSaks.mixedTopology).symm.toLinearMap)) ∧
      ¬ (erratum2Semigroup.rescale 0).IsContraction ∧
      ¬ ∃ Γ : Set (Seminorm ℝ (Fin 2 → ℝ)),
          IsNormingSeminormSystem ℝ trivialSaks.coarseTopology Γ ∧
            ∀ (t : ℝ≥0), ∀ p ∈ Γ, ∀ x : Fin 2 → ℝ, p (erratum2Semigroup.rescale 0 t x) ≤ p x :=
  ⟨completeSpace_trivialSaks_mixed, isCSequential_trivialSaks_mixed,
    erratum2Semigroup_hasType_zero, erratum2Semigroup_coarse_equicontinuous,
    erratum2Semigroup_mixed_equicontinuous, erratum2Semigroup_not_contraction.2.2.2,
    erratum2Semigroup_not_exists_normingSeminormSystem_contractive⟩

end Erratum2

/-! ### 4. Sharp Repairs of Remark 3.22 -/

section Remark322SharpRepair

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma bddAbove_orbit_seminorm {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) (x : X) :
    BddAbove (Set.range fun t : ℝ≥0 ↦ p (U t x)) :=
  ⟨‖x‖, by
    rintro _ ⟨t, rfl⟩
    exact (hp _).trans (((U t).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x)
        ((BiContinuousSemigroup.isContraction_iff U).mp hU t)))⟩

/-- Orbit-supremum seminorm `p_U(x) := ⨆ t : ℝ≥0, p (U t x)` for a contraction bi-continuous
semigroup `U` and a norm-bounded seminorm `p`. -/
noncomputable def orbitSupSeminorm {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) : Seminorm 𝕜 X :=
  Seminorm.ofSMulLE (𝕜 := 𝕜) (fun x ↦ ⨆ t : ℝ≥0, p (U t x))
    (by simp)
    (fun x y ↦ ciSup_le fun t ↦ by
      rw [_root_.map_add]
      exact (map_add_le_add p _ _).trans
        (add_le_add (le_ciSup (bddAbove_orbit_seminorm U hU p hp x) t)
          (le_ciSup (bddAbove_orbit_seminorm U hU p hp y) t)))
    (fun c x ↦ ciSup_le fun t ↦ by
      rw [_root_.map_smul, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_orbit_seminorm U hU p hp x) t)
        (norm_nonneg c))

theorem orbitSupSeminorm_def {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) :
    (orbitSupSeminorm U hU p hp : X → ℝ) = fun x ↦ ⨆ t : ℝ≥0, p (U t x) := by
  rfl

@[simp]
theorem orbitSupSeminorm_apply {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) (x : X) :
    orbitSupSeminorm U hU p hp x = ⨆ t : ℝ≥0, p (U t x) := by
  rfl

theorem le_orbitSupSeminorm {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) (x : X) :
    p x ≤ orbitSupSeminorm U hU p hp x := by
  rw [orbitSupSeminorm_apply]
  simpa [U.map_zero_apply] using le_ciSup (bddAbove_orbit_seminorm U hU p hp x) (0 : ℝ≥0)

theorem orbitSupSeminorm_le_norm {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) (x : X) :
    orbitSupSeminorm U hU p hp x ≤ ‖x‖ := by
  rw [orbitSupSeminorm_apply]
  exact ciSup_le fun t ↦ (hp _).trans (((U t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) ((BiContinuousSemigroup.isContraction_iff U).mp hU t)))

theorem orbitSupSeminorm_map_le {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) (p : Seminorm 𝕜 X) (hp : ∀ x : X, p x ≤ ‖x‖) (t : ℝ≥0) (x : X) :
    orbitSupSeminorm U hU p hp (U t x) ≤ orbitSupSeminorm U hU p hp x := by
  rw [orbitSupSeminorm_apply, orbitSupSeminorm_apply]
  refine ciSup_le fun s ↦ ?_
  rw [← U.map_add_apply]
  exact le_ciSup (bddAbove_orbit_seminorm U hU p hp x) (s + t)

theorem orbitSupSeminorm_mono {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) {p₁ p₂ : Seminorm 𝕜 X} (hp₁ : ∀ x : X, p₁ x ≤ ‖x‖)
    (hp₂ : ∀ x : X, p₂ x ≤ ‖x‖) (hle : p₁ ≤ p₂) :
    orbitSupSeminorm U hU p₁ hp₁ ≤ orbitSupSeminorm U hU p₂ hp₂ := by
  intro x
  rw [orbitSupSeminorm_apply, orbitSupSeminorm_apply]
  exact ciSup_le fun t ↦ (hle (U t x)).trans (le_ciSup (bddAbove_orbit_seminorm U hU p₂ hp₂ x) t)

theorem continuous_orbitSupSeminorm {S : SaksSpace 𝕜 X} {υ : TopologicalSpace X}
    [IsTopologicalAddGroup (WithLinTop υ)]
    (U : BiContinuousSemigroup S) (hU : U.IsContraction)
    (hU_equi : IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap (U t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap)))
    {p : Seminorm 𝕜 X} (hp_cont : @Continuous X ℝ υ _ p) (hp_norm : ∀ x : X, p x ≤ ‖x‖) :
    @Continuous X ℝ υ _ (orbitSupSeminorm U hU p hp_norm) := by
  obtain ⟨r, hr_cont, hr_bd⟩ := (isEquicontinuousFamily_iff _ _).mp hU_equi
    (p.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) hp_cont
  let q : Seminorm 𝕜 (WithLinTop υ) :=
    (orbitSupSeminorm U hU p hp_norm).comp (toWithLinTop 𝕜 υ).symm.toLinearMap
  have hle : q ≤ r := fun y ↦ by
    change orbitSupSeminorm U hU p hp_norm ((toWithLinTop 𝕜 υ).symm y) ≤ r y
    rw [orbitSupSeminorm_apply]
    exact ciSup_le fun t ↦ hr_bd t y
  change Continuous q
  exact Seminorm.continuous_of_le hr_cont hle

/-- The orbit-supremum seminorm system `{orbitSupSeminorm U hU p | p ∈ Γ₀}`. -/
noncomputable def orbitSupSeminormSystem {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) {Γ₀ : Set (Seminorm 𝕜 X)} (hp : ∀ p ∈ Γ₀, ∀ x : X, p x ≤ ‖x‖) :
    Set (Seminorm 𝕜 X) :=
  {q : Seminorm 𝕜 X | ∃ (p : Seminorm 𝕜 X) (hp₀ : p ∈ Γ₀), q = orbitSupSeminorm U hU p (hp p hp₀)}

theorem orbitSupSeminormSystem_def {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) {Γ₀ : Set (Seminorm 𝕜 X)} (hp : ∀ p ∈ Γ₀, ∀ x : X, p x ≤ ‖x‖) :
    orbitSupSeminormSystem U hU hp =
      {q : Seminorm 𝕜 X | ∃ (p : Seminorm 𝕜 X) (hp₀ : p ∈ Γ₀),
        q = orbitSupSeminorm U hU p (hp p hp₀)} := by
  rfl

@[simp]
theorem mem_orbitSupSeminormSystem_iff {S : SaksSpace 𝕜 X} (U : BiContinuousSemigroup S)
    (hU : U.IsContraction) {Γ₀ : Set (Seminorm 𝕜 X)} (hp : ∀ p ∈ Γ₀, ∀ x : X, p x ≤ ‖x‖)
    {q : Seminorm 𝕜 X} :
    q ∈ orbitSupSeminormSystem U hU hp ↔
      ∃ (p : Seminorm 𝕜 X) (hp₀ : p ∈ Γ₀), q = orbitSupSeminorm U hU p (hp p hp₀) := by
  rfl

/-- **Sharp repair of Remark 3.22** (explicit orbit-supremum construction): if `Γ₀` is a norming
directed system generating `υ`, and `U = T.rescale ω` is BOTH a contraction and `υ`-equicontinuous,
then `Γ_υ := orbitSupSeminormSystem (T.rescale ω) hcontr ...` is a norming directed system
generating `υ` such that `q (T.rescale ω t x) ≤ q x` for all `t ≥ 0`, `q ∈ Γ_υ`, and `x ∈ X`. -/
theorem isNormingSeminormSystem_orbitSupSeminormSystem (S : SaksSpace 𝕜 X)
    {υ : TopologicalSpace X} {Γ₀ : Set (Seminorm 𝕜 X)} (hΓ₀ : IsNormingSeminormSystem 𝕜 υ Γ₀)
    (T : BiContinuousSemigroup S) (ω : ℝ)
    (hcontr : (T.rescale ω).IsContraction)
    (hequi : IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap ((T.rescale ω) t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap))) :
    let Γ_υ := orbitSupSeminormSystem (T.rescale ω) hcontr (fun _ hp ↦ hΓ₀.le_norm_of_mem hp)
    IsNormingSeminormSystem 𝕜 υ Γ_υ ∧
      ∀ (t : ℝ≥0), ∀ q ∈ Γ_υ, ∀ x : X, q (T.rescale ω t x) ≤ q x := by
  let hp_norm : ∀ p ∈ Γ₀, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ₀.le_norm_of_mem hp
  let Γ_υ := orbitSupSeminormSystem (T.rescale ω) hcontr hp_norm
  have _ : IsTopologicalAddGroup (WithLinTop υ) := hΓ₀.isHausdorffLCS.toIsTopologicalAddGroup
  have hΓ_ne : Γ_υ.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hΓ₀.isSeminormSystem.nonempty
    exact ⟨orbitSupSeminorm (T.rescale ω) hcontr p₀ (hp_norm p₀ hp₀), p₀, hp₀, rfl⟩
  have hΓ_dir : DirectedOn (· ≤ ·) Γ_υ := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    obtain ⟨p₃, hp₃, hp₁₃, hp₂₃⟩ := hΓ₀.isSeminormSystem.directedOn p₁ hp₁ p₂ hp₂
    refine ⟨orbitSupSeminorm (T.rescale ω) hcontr p₃ (hp_norm p₃ hp₃), ⟨p₃, hp₃, rfl⟩,
      orbitSupSeminorm_mono _ _ _ _ hp₁₃, orbitSupSeminorm_mono _ _ _ _ hp₂₃⟩
  have hΓ_ws : WithSeminorms (fun q : Γ_υ ↦ q.1.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) := by
    refine hΓ₀.isSeminormSystem.withSeminorms.congr ?_ ?_
    · refine Seminorm.IsBounded.of_real fun q ↦ ?_
      rcases q.2 with ⟨p, hp, hq⟩
      have hq_cont : @Continuous X ℝ υ _ q.1 := by
        rw [hq]
        exact continuous_orbitSupSeminorm (T.rescale ω) hcontr hequi
          (hΓ₀.isSeminormSystem.continuous_of_mem hp) (hp_norm p hp)
      obtain ⟨s, C, _, hCq⟩ :=
        Seminorm.bound_of_continuous hΓ₀.isSeminormSystem.withSeminorms _ hq_cont
      exact ⟨s, C, hCq⟩
    · refine Seminorm.IsBounded.of_real fun p ↦ ?_
      let q : Γ_υ := ⟨orbitSupSeminorm (T.rescale ω) hcontr p.1 (hp_norm p.1 p.2), p.1, p.2, rfl⟩
      refine ⟨{q}, 1, fun y ↦ ?_⟩
      simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
        one_mul, LinearMap.id_apply]
      exact le_orbitSupSeminorm (T.rescale ω) hcontr p.1 (hp_norm p.1 p.2) _
  have hle_norm : ∀ q ∈ Γ_υ, ∀ x : X, q x ≤ ‖x‖ := by
    rintro _ ⟨p, hp, rfl⟩ x
    exact orbitSupSeminorm_le_norm (T.rescale ω) hcontr p (hp_norm p hp) x
  have hnorm_sup : ∀ x : X, sSup ((fun q : Seminorm 𝕜 X ↦ q x) '' Γ_υ) = ‖x‖ := fun x ↦ by
    refine le_antisymm
      (csSup_le (hΓ_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hle_norm q hq x)) ?_
    rw [← (isNormingSeminormSystem_iff.mp hΓ₀).2.2 x]
    refine csSup_le (hΓ₀.isSeminormSystem.nonempty.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (le_orbitSupSeminorm (T.rescale ω) hcontr p (hp_norm p hp) x).trans
      (le_csSup ⟨‖x‖, by rintro _ ⟨q, hq, rfl⟩; exact hle_norm q hq x⟩
        ⟨orbitSupSeminorm (T.rescale ω) hcontr p (hp_norm p hp), ⟨p, hp, rfl⟩, rfl⟩)
  refine ⟨isNormingSeminormSystem_iff.mpr ⟨isSeminormSystem_iff.mpr ⟨hΓ_ne, hΓ_dir, hΓ_ws⟩,
    hle_norm, hnorm_sup⟩, ?_⟩
  rintro t _ ⟨p, hp, rfl⟩ x
  exact orbitSupSeminorm_map_le (T.rescale ω) hcontr p (hp_norm p hp) t x

/-- Existential form of the sharp repair of Remark 3.22. -/
theorem exists_normingSeminormSystem_contractive_of_rescale (S : SaksSpace 𝕜 X)
    {υ : TopologicalSpace X} (hex : ∃ Γ₀ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 υ Γ₀)
    (T : BiContinuousSemigroup S) (ω : ℝ)
    (hcontr : (T.rescale ω).IsContraction)
    (hequi : IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap ((T.rescale ω) t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap))) :
    ∃ Γ_υ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 υ Γ_υ ∧
      ∀ (t : ℝ≥0), ∀ q ∈ Γ_υ, ∀ x : X, q (T.rescale ω t x) ≤ q x := by
  obtain ⟨Γ₀, hΓ₀⟩ := hex
  exact ⟨_, isNormingSeminormSystem_orbitSupSeminormSystem S hΓ₀ T ω hcontr hequi⟩

/-- **Sharp repair corollary (`M = 1`, `ω ≥ 0`)**: if `‖T t‖ ≤ e^{ω t}` with `0 ≤ ω` and `T` is
`υ`-equicontinuous for a topology `υ` admitting a norming seminorm system, then `T.rescale ω` is
automatically both a contraction and `υ`-equicontinuous, so a norming directed system `Γ_υ`
generating `υ` and contracted by `T.rescale ω` exists. -/
theorem exists_normingSeminormSystem_contractive_of_exp_one_nonneg (S : SaksSpace 𝕜 X)
    {υ : TopologicalSpace X} (hex : ∃ Γ₀ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 υ Γ₀)
    (T : BiContinuousSemigroup S) {ω : ℝ} (hω : 0 ≤ ω)
    (h_exp : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    (hT_equi : IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap (T t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap))) :
    (T.rescale ω).IsContraction ∧
      IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
        (toWithLinTop 𝕜 υ).toLinearMap.comp
          ((normCLMToLinearMap ((T.rescale ω) t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap)) ∧
      ∃ Γ_υ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 υ Γ_υ ∧
        ∀ (t : ℝ≥0), ∀ q ∈ Γ_υ, ∀ x : X, q (T.rescale ω t x) ≤ q x := by
  have hcontr : (T.rescale ω).IsContraction := by
    rw [BiContinuousSemigroup.isContraction_iff]
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [BiContinuousSemigroup.rescale_apply, norm_smul, norm_algebraMap',
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    calc Real.exp (-ω * (t : ℝ)) * ‖T t x‖
        ≤ Real.exp (-ω * (t : ℝ)) * (‖T t‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((T t).le_opNorm x) (Real.exp_pos _).le
      _ ≤ Real.exp (-ω * (t : ℝ)) * (Real.exp (ω * (t : ℝ)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h_exp t) (norm_nonneg x)) (Real.exp_pos _).le
      _ = (Real.exp (-ω * (t : ℝ)) * Real.exp (ω * (t : ℝ))) * ‖x‖ := (mul_assoc _ _ _).symm
      _ = Real.exp (-ω * (t : ℝ) + ω * (t : ℝ)) * ‖x‖ := by rw [← Real.exp_add]
      _ = ‖x‖ := by simp
  have hequi : IsEquicontinuousFamily (E := WithLinTop υ) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap ((T.rescale ω) t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap)) := by
    rw [isEquicontinuousFamily_iff] at hT_equi ⊢
    intro q hq
    obtain ⟨p, hp, hbd⟩ := hT_equi q hq
    refine ⟨p, hp, fun t y ↦ ?_⟩
    have hexp_le : Real.exp (-ω * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) t.2)
    have hsm : ((toWithLinTop 𝕜 υ).toLinearMap.comp
        ((normCLMToLinearMap ((T.rescale ω) t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap)) y =
        algebraMap ℝ 𝕜 (Real.exp (-ω * (t : ℝ))) •
          ((toWithLinTop 𝕜 υ).toLinearMap.comp
            ((normCLMToLinearMap (T t)).comp (toWithLinTop 𝕜 υ).symm.toLinearMap)) y := by
      change toWithLinTop 𝕜 υ (T.rescale ω t ((toWithLinTop 𝕜 υ).symm y)) = _
      rw [BiContinuousSemigroup.rescale_apply, map_smul]
      rfl
    rw [hsm, map_smul_eq_mul, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-ω * (t : ℝ)) * q _ ≤ 1 * p y :=
          mul_le_mul hexp_le (hbd t y) (apply_nonneg q _) zero_le_one
      _ = p y := one_mul _
  exact ⟨hcontr, hequi, exists_normingSeminormSystem_contractive_of_rescale S hex T ω hcontr hequi⟩

/-- Specialization of the `M = 1, ω ≥ 0` sharp repair to `υ = S.coarseTopology` (`τ`). -/
theorem exists_normingSeminormSystem_contractive_coarse_of_exp_one_nonneg (S : SaksSpace 𝕜 X)
    (T : BiContinuousSemigroup S) {ω : ℝ} (hω : 0 ≤ ω)
    (h_exp : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    (hT_equi : IsEquicontinuousFamily (E := S.Coarse) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 S.coarseTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap))) :
    ∃ Γ_τ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.coarseTopology Γ_τ ∧
      ∀ (t : ℝ≥0), ∀ q ∈ Γ_τ, ∀ x : X, q (T.rescale ω t x) ≤ q x :=
  (exists_normingSeminormSystem_contractive_of_exp_one_nonneg S
    (exists_normingSeminormSystem_coarse_submixed_mixed S).1 T hω h_exp hT_equi).2.2

/-- Specialization of the `M = 1, ω ≥ 0` sharp repair to `υ = S.submixedTopology` (`γ_s`). -/
theorem exists_normingSeminormSystem_contractive_submixed_of_exp_one_nonneg (S : SaksSpace 𝕜 X)
    (T : BiContinuousSemigroup S) {ω : ℝ} (hω : 0 ≤ ω)
    (h_exp : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    (hT_equi : IsEquicontinuousFamily (E := S.Submixed) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 S.submixedTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.submixedTopology).symm.toLinearMap))) :
    ∃ Γ_s : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.submixedTopology Γ_s ∧
      ∀ (t : ℝ≥0), ∀ q ∈ Γ_s, ∀ x : X, q (T.rescale ω t x) ≤ q x :=
  (exists_normingSeminormSystem_contractive_of_exp_one_nonneg S
    (exists_normingSeminormSystem_coarse_submixed_mixed S).2.1 T hω h_exp hT_equi).2.2

/-- Specialization of the `M = 1, ω ≥ 0` sharp repair to `υ = S.mixedTopology` (`γ`). -/
theorem exists_normingSeminormSystem_contractive_mixed_of_exp_one_nonneg (S : SaksSpace 𝕜 X)
    (T : BiContinuousSemigroup S) {ω : ℝ} (hω : 0 ≤ ω)
    (h_exp : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    (hT_equi : IsEquicontinuousFamily (E := S.Mixed) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap))) :
    ∃ Γ_γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 S.mixedTopology Γ_γ ∧
      ∀ (t : ℝ≥0), ∀ q ∈ Γ_γ, ∀ x : X, q (T.rescale ω t x) ≤ q x :=
  (exists_normingSeminormSystem_contractive_of_exp_one_nonneg S
    (exists_normingSeminormSystem_coarse_submixed_mixed S).2.2 T hω h_exp hT_equi).2.2

end Remark322SharpRepair

/-! ### 5. `γ`-Equicontinuity vs Dissipativity & Rescaling (Proposition 3.23, Remark 3.25) -/

section MixedEquicontinuityAndRescaling

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma exists_seminormDissipative_conj_iff_mixed (S : SaksSpace 𝕜 X)
    (A : X →ₗ.[𝕜] X) :
    (∃ Γ' : Set (Seminorm 𝕜 S.Mixed),
        IsSeminormSystem 𝕜 inferInstance Γ' ∧
          (PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) A).IsSeminormDissipative
            Γ') ↔
      ∃ Γ : Set (Seminorm 𝕜 X),
        IsSeminormSystem 𝕜 S.mixedTopology Γ ∧ A.IsSeminormDissipative Γ := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  have _ : IsTopologicalAddGroup S.Mixed := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
  constructor
  · rintro ⟨Γ', hΓ', hA'⟩
    let Γ : Set (Seminorm 𝕜 X) := (fun q : Seminorm 𝕜 S.Mixed ↦ q.comp e.toLinearMap) '' Γ'
    have hΓ_ne : Γ.Nonempty := hΓ'.nonempty.image _
    have hΓ_dir : DirectedOn (· ≤ ·) Γ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      obtain ⟨q₃, hq₃, h₁₃, h₂₃⟩ := hΓ'.directedOn q₁ hq₁ q₂ hq₂
      exact ⟨q₃.comp e.toLinearMap, ⟨q₃, hq₃, rfl⟩,
        fun x ↦ h₁₃ (e x), fun x ↦ h₂₃ (e x)⟩
    have hws_id : WithSeminorms (fun q : Γ' ↦ q.1) := by
      have h1 := LinearMap.withSeminorms_induced hΓ'.withSeminorms
        (toWithLinTop 𝕜 (inferInstance : TopologicalSpace S.Mixed)).toLinearMap
      convert h1 using 1
      · funext q; ext y; rfl
      · exact induced_id.symm
    have hΓ_ws : WithSeminorms (fun p : Γ ↦ p.1.comp e.symm.toLinearMap) := by
      refine hws_id.congr ?_ ?_
      · refine Seminorm.IsBounded.of_real fun p ↦ ?_
        rcases p.2 with ⟨q, hq, hp⟩
        refine ⟨{⟨q, hq⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
          one_mul, LinearMap.id_apply]
        rw [← hp]
        simp [e]
      · refine Seminorm.IsBounded.of_real fun q ↦ ?_
        refine ⟨{⟨q.1.comp e.toLinearMap, ⟨q.1, q.2, rfl⟩⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
          one_mul, LinearMap.id_apply]
        simp [e]
    have hA_diss : A.IsSeminormDissipative Γ := by
      rw [LinearPMap.isSeminormDissipative_iff]
      rintro lam hlam x _ ⟨q, hq, rfl⟩
      have hx' : e (x : X) ∈ (PaperLib.LinearPMap.conj e A).domain :=
        PaperLib.LinearPMap.mem_conj_domain.mpr (by simp [e])
      have h_ineq := (LinearPMap.isSeminormDissipative_iff _ _).mp hA' hlam ⟨e (x : X), hx'⟩ q hq
      have h_eq : PaperLib.LinearPMap.conj e A ⟨e (x : X), hx'⟩ = e (A x) := by
        simp [PaperLib.LinearPMap.conj_apply]
      change lam * q (e (x : X)) ≤ q (e (algebraMap ℝ 𝕜 lam • (x : X) - A x))
      rw [map_sub, map_smul, ← h_eq]
      exact h_ineq
    exact ⟨Γ, isSeminormSystem_iff.mpr ⟨hΓ_ne, hΓ_dir, hΓ_ws⟩, hA_diss⟩
  · rintro ⟨Γ, hΓ, hA⟩
    let Γ' : Set (Seminorm 𝕜 S.Mixed) := (fun p : Seminorm 𝕜 X ↦ p.comp e.symm.toLinearMap) '' Γ
    have hΓ'_ne : Γ'.Nonempty := hΓ.nonempty.image _
    have hΓ'_dir : DirectedOn (· ≤ ·) Γ' := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
      obtain ⟨p₃, hp₃, h₁₃, h₂₃⟩ := hΓ.directedOn p₁ hp₁ p₂ hp₂
      exact ⟨p₃.comp e.symm.toLinearMap, ⟨p₃, hp₃, rfl⟩,
        fun y ↦ h₁₃ (e.symm y), fun y ↦ h₂₃ (e.symm y)⟩
    have hws_mixed : WithSeminorms (fun p : Γ ↦
        (p.1.comp e.symm.toLinearMap).comp
          (toWithLinTop 𝕜 (inferInstance : TopologicalSpace S.Mixed)).symm.toLinearMap) := by
      have h1 := LinearMap.withSeminorms_induced hΓ.withSeminorms
        (toWithLinTop 𝕜 (inferInstance : TopologicalSpace S.Mixed)).symm.toLinearMap
      exact WithSeminorms.mk (induced_id.symm.trans (h1.topology_eq_withSeminorms (topology := _)))
    have hΓ'_ws : WithSeminorms (fun q : Γ' ↦
        q.1.comp (toWithLinTop 𝕜 (inferInstance : TopologicalSpace S.Mixed)).symm.toLinearMap) := by
      refine hws_mixed.congr ?_ ?_
      · refine Seminorm.IsBounded.of_real fun q ↦ ?_
        rcases q.2 with ⟨p, hp, hq⟩
        refine ⟨{⟨p, hp⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
          one_mul, LinearMap.id_apply]
        rw [← hq]
        rfl
      · refine Seminorm.IsBounded.of_real fun p ↦ ?_
        refine ⟨{⟨p.1.comp e.symm.toLinearMap, ⟨p.1, p.2, rfl⟩⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
          one_mul, LinearMap.id_apply]
        exact le_rfl
    have hA'_diss : (PaperLib.LinearPMap.conj e A).IsSeminormDissipative Γ' := by
      rw [LinearPMap.isSeminormDissipative_iff]
      rintro lam hlam y _ ⟨p, hp, rfl⟩
      have hy_dom : e.symm (y : S.Mixed) ∈ A.domain :=
        PaperLib.LinearPMap.mem_conj_domain.mp y.2
      have h_ineq := (LinearPMap.isSeminormDissipative_iff _ _).mp hA hlam
        ⟨e.symm (y : S.Mixed), hy_dom⟩ p hp
      change lam * p (e.symm (y : S.Mixed)) ≤
        p (e.symm (algebraMap ℝ 𝕜 lam • (y : S.Mixed) - PaperLib.LinearPMap.conj e A y))
      rw [map_sub, map_smul, PaperLib.LinearPMap.conj_apply]
      exact h_ineq
    exact ⟨Γ', isSeminormSystem_iff.mpr ⟨hΓ'_ne, hΓ'_dir, hΓ'_ws⟩, hA'_diss⟩

/-- **Proposition 3.23** (`prop:mixed_equi_diss`, `lumer_phillips-rev01.tex:1035–1048`):
on a complete, C-sequential Saks space `(X, ‖·‖, τ)`, a `τ`-bi-continuous semigroup `T` is
`γ`-equicontinuous if and only if its generator `T.generator` is `Γ`-dissipative for some
directed system of continuous seminorms `Γ` generating the mixed topology `γ`. -/
theorem mixed_equicontinuous_iff_exists_seminormDissipative (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [IsCSequential S.Mixed]
    (T : BiContinuousSemigroup S) :
    IsEquicontinuousFamily (E := S.Mixed) ℝ≥0
        (fun t ↦ (T.toLCSemigroupMixed t).toLinearMap) ↔
      ∃ Γ : Set (Seminorm 𝕜 X),
        IsSeminormSystem 𝕜 S.mixedTopology Γ ∧ T.generator.IsSeminormDissipative Γ := by
  have hqe : T.toLCSemigroupMixed.IsQuasiEquicontinuous :=
    T.isQuasiEquicontinuous_toLCSemigroupMixed
  have hgen : PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) T.generator =
      T.toLCSemigroupMixed.lcGenerator :=
    T.generator_conj_eq_lcGenerator_toLCSemigroupMixed
  rw [isEquicontinuous_iff_exists_seminormDissipative hqe, ← hgen]
  exact exists_seminormDissipative_conj_iff_mixed S T.generator

/-- **Remark 3.25** (`rem:bi_dissip_not_reasonable`, `lumer_phillips-rev01.tex:1074–1079`):
for every `τ`-bi-continuous semigroup `T` on a complete, C-sequential Saks space `(X, ‖·‖, τ)`,
there exists `α : ℝ` such that the rescaled semigroup `T.rescale α` is `γ`-equicontinuous and
its generator `(T.rescale α).generator` is `Γ_γ`-dissipative for some directed system of
continuous seminorms `Γ_γ` generating `γ`. -/
theorem exists_rescale_mixed_equicontinuous_and_seminormDissipative (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [IsCSequential S.Mixed]
    (T : BiContinuousSemigroup S) :
    ∃ α : ℝ,
      IsEquicontinuousFamily (E := S.Mixed) ℝ≥0
        (fun t ↦ ((T.rescale α).toLCSemigroupMixed t).toLinearMap) ∧
      ∃ Γ : Set (Seminorm 𝕜 X),
        IsSeminormSystem 𝕜 S.mixedTopology Γ ∧
        (T.rescale α).generator.IsSeminormDissipative Γ := by
  obtain ⟨α, hα⟩ := (LCSemigroup.isQuasiEquicontinuous_iff _).mp
    T.isQuasiEquicontinuous_toLCSemigroupMixed
  have hequi : IsEquicontinuousFamily (E := S.Mixed) ℝ≥0
      (fun t ↦ ((T.rescale α).toLCSemigroupMixed t).toLinearMap) := by
    have hfun : (fun t : ℝ≥0 ↦ ((T.rescale α).toLCSemigroupMixed t).toLinearMap) =
        fun t : ℝ≥0 ↦ Real.exp (-α * (t : ℝ)) • (T.toLCSemigroupMixed t).toLinearMap := by
      ext t y
      simp only [ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
        BiContinuousSemigroup.toLCSemigroupMixed_apply]
      rw [BiContinuousSemigroup.rescale_apply, map_smul, algebraMap_smul]
    rwa [hfun]
  exact ⟨α, hequi, (mixed_equicontinuous_iff_exists_seminormDissipative S (T.rescale α)).mp hequi⟩

end MixedEquicontinuityAndRescaling

end Papers.arxiv_2206_00887
