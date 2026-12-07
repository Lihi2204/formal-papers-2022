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
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import PaperLib.Analysis.LocallyConvex.SaksCompleteness
public import PaperLib.Analysis.Semigroups.LocallyConvexDissipative
public import PaperLib.Analysis.Semigroups.BiContinuous
public import PaperLib.Analysis.Semigroups.BiContinuousGeneration
public import PaperLib.Analysis.Semigroups.SemigroupYosida
public import PaperLib.Analysis.Semigroups.SemigroupLumerPhillips
public import PaperLib.Analysis.Semigroups.BiContinuousYosida

import Mathlib.Analysis.Real.Cardinality

/-!
# Section 3: Lumer--Phillips Theorems for Bi-Continuous Semigroups

This module formalizes the core Section 3 (`sect:lumer_phillips`) theorems of Karsten Kruse and
Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous semigroups*
(`arXiv:2206.00887v2`, `lumer_phillips-rev01.tex`, lines 409–913),
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2206.00887v2`)

* Items 3.1–3.2 (`rem:mixed_closed_densely_defined`): `mixed_closed_densely_defined`
* Item 3.5 (`rem:norming_diss_Banach_diss`): `normDissipative_of_norming_seminormDissipative`
* Item 3.6 (`rem:bi_dissip_submixed`): `IsBiDissipative`, `isBiDissipative_def`,
  `isBiDissipative_iff`, `isSeminormDissipative_submixed_of_coarse`,
  `IsBiDissipative.exists_submixed_dissipative`
* Proposition 3.7 (`prop:lambda_A`, `eq:res_cont`):
  `prop3_7_injective_and_resolvent_bound`, `prop3_7_closed_of_closed_range`,
  `prop3_7_seqClosed_range_of_seqClosed`, `prop3_7_seqClosed_range_of_biClosed`,
  `prop3_7_closed_range_of_mixedClosed`, `prop3_7_norming_surjective_iff_and_resolventSet`,
  `prop3_7_mixed_surjective_iff_and_resolventSet`, and `erratum1_prop3_7_b_counterexample`
* Theorem 3.9 (`thm:gen_bi_cont_contraction`): `gen_bi_cont_contraction`,
  `gen_bi_cont_contraction_coarse`, `gen_bi_cont_contraction_submixed`,
  `gen_bi_cont_contraction_mixed`
* Theorem 3.10 (`thm:lumer_phillips_mixed_type`): `lumer_phillips_mixed_type`,
  `lumer_phillips_mixed_type_norming`
* Theorem 3.11 (`thm:lumer_phillips_budde_wegner`) & Remark 3.12 (`rem:gap_budde_wegner`):
  `lumer_phillips_budde_wegner`, `completeSpace_mixed_iff_isComplete_closedBall_coarse`,
  `budde_wegner_hypotheses_of_submixed_eq_mixed`
* Mazur space & `X°` (`lumer_phillips-rev01.tex:815–828`) & Corollary 3.15
  (`cor:lumer_phillips_dual`): `saksSeqDual`, `saksSeqDual_def`, `mem_saksSeqDual_iff`,
  `isMazurSpace_mixed_iff_eq_saksSeqDual`,
  `strongDual_mixed_complete_and_topology_eq_norm`, `lumer_phillips_dual`
* Remark 3.17 (`rem:semireflexive`) & Theorem 3.18 (`thm:lumer_phillips_semi_reflexive`):
  `semiReflexive_automatic_dense_and_closed`, `lumer_phillips_semi_reflexive`

## Formalization Notes

* **Erratum 1 (Proposition 3.7(b) converse under sequential completeness)**:
  `prop:lambda_A` (b) asserts that for a sequentially complete Saks space `(X, ‖·‖, τ)` and a
  `Γ_γ`-dissipative operator `A`, if `A` is `γ`-closed then `Ran(λ - A)` is `γ`-closed for all
  `λ > 0` (relying on Albanese--Jornet--Ricker Prop. 3.11, which requires completeness of
  `(X, γ)`).
  We construct a concrete sequentially complete Saks space `X = W × ℓ^∞(ℝ)` (where `W ⊆ ℓ^∞(ℝ)` is
  the closed subspace of countable-support bounded functions) with product pointwise topology `τ`
  and operator `A(w, v) = (v - w, -v)` on `D(A) = W × W` that is `Γ_γ`-dissipative for a norming
  system `Γ_γ` generating `γ` and `γ`-closed, yet `Ran(1 - A) = W × W` is not `γ`-closed in `X`
  (`erratum1_prop3_7_b_counterexample`). The sharp repairs hold under sequential completeness
  (yielding sequential `γ`-closedness of `Ran(λ - A)`, `prop3_7_seqClosed_range_of_seqClosed`) and
  under completeness of `(X, γ)` (yielding `γ`-closedness of `Ran(λ - A)`,
  `prop3_7_closed_range_of_mixedClosed`).
-/

public section

noncomputable section

open Filter Set Topology LocallyConvex
open scoped NNReal ENNReal

namespace LinearPMap
export PaperLib.LinearPMap (conj mem_conj_domain conj_apply conj_apply_map conj_symm_conj)
end LinearPMap

namespace Papers.arxiv_2206_00887

universe u v

/-! ### 0. Conjugation Helpers for Locally Convex Topologies -/

section ConjHelpers

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]

private lemma withSeminorms_image_comp_symm {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsSeminormSystem 𝕜 υ Γ) :
    WithSeminorms (fun p : (fun q : Seminorm 𝕜 X ↦
        q.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) '' Γ ↦ p.1) := by
  refine hΓ.withSeminorms.congr ?_ ?_
  · rintro ⟨_, p, hp, rfl⟩
    exact ⟨{⟨p, hp⟩}, 1, fun x ↦ by simp⟩
  · intro p
    refine ⟨{⟨p.1.comp (toWithLinTop 𝕜 υ).symm.toLinearMap, mem_image_of_mem _ p.2⟩}, 1,
      fun x ↦ by simp⟩

private lemma isSeminormDissipative_conj_image {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) :
    (A.conj (toWithLinTop 𝕜 υ)).IsSeminormDissipative
      ((fun q : Seminorm 𝕜 X ↦ q.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) '' Γ) := by
  let e := toWithLinTop 𝕜 υ
  rw [LinearPMap.isSeminormDissipative_iff]
  rintro lam hlam x _ ⟨p, hp, rfl⟩
  let x₀ : A.domain := ⟨e.symm (x : WithLinTop υ), (LinearPMap.mem_conj_domain).mp x.2⟩
  have hstep := (LinearPMap.isSeminormDissipative_iff _ _).mp hA hlam x₀ p hp
  have heq1 : (p.comp e.symm.toLinearMap) (x : WithLinTop υ) = p (x₀ : X) := by simp [x₀]
  have heq2 : (p.comp e.symm.toLinearMap)
      (algebraMap ℝ 𝕜 lam • (x : WithLinTop υ) - (A.conj e) x) =
      p (algebraMap ℝ 𝕜 lam • (x₀ : X) - A x₀) := by
    rw [Seminorm.comp_apply, LinearEquiv.coe_coe, map_sub, map_smul, LinearPMap.conj_apply]
    rfl
  rwa [heq1, heq2]

private lemma range_conj_smul_sub_eq {υ : TopologicalSpace X} (A : X →ₗ.[𝕜] X) (lam : ℝ) :
    (Set.range fun x : (A.conj (toWithLinTop 𝕜 υ)).domain ↦
        algebraMap ℝ 𝕜 lam • (x : WithLinTop υ) - (A.conj (toWithLinTop 𝕜 υ)) x) =
      Set.range fun x : A.domain ↦ toWithLinTop 𝕜 υ (algebraMap ℝ 𝕜 lam • (x : X) - A x) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨(toWithLinTop 𝕜 υ).symm (x : WithLinTop υ), LinearPMap.mem_conj_domain.mp x.2⟩, ?_⟩
    simp only [LinearPMap.conj_apply, map_sub, map_smul, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨⟨toWithLinTop 𝕜 υ (x : X), LinearPMap.mem_conj_domain.mpr (by simp)⟩, ?_⟩
    simp only [LinearPMap.conj_apply_map, ← map_smul, ← map_sub]

private lemma conj_smul_sub_surjective_iff {υ : TopologicalSpace X} {A : X →ₗ.[𝕜] X}
    (lam : ℝ) :
    Function.Surjective (fun x : (A.conj (toWithLinTop 𝕜 υ)).domain ↦
        algebraMap ℝ 𝕜 lam • (x : WithLinTop υ) - (A.conj (toWithLinTop 𝕜 υ)) x) ↔
      Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) := by
  let e := toWithLinTop 𝕜 υ
  have h := range_conj_smul_sub_eq (υ := υ) A lam
  simp only [← Set.range_eq_univ, h]
  constructor
  · intro hsurj
    ext y
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hy : e y ∈ Set.range fun x : A.domain ↦ e (algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
      hsurj.symm ▸ Set.mem_univ _
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, e.injective hx⟩
  · intro hsurj
    ext z
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hz : e.symm z ∈ Set.range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x :=
      hsurj.symm ▸ Set.mem_univ _
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, ?_⟩
    have hzx := congrArg e hx
    rwa [LinearEquiv.apply_symm_apply] at hzx

end ConjHelpers

private lemma isLocallyEquicontinuous_of_global {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {U : LCSemigroup 𝕜 E}
    (hU : IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap)) :
    U.IsLocallyEquicontinuous := by
  rw [LCSemigroup.isLocallyEquicontinuous_iff]
  intro T₀
  rw [isEquicontinuousFamily_iff] at hU ⊢
  intro q hq
  obtain ⟨p, hp, hbd⟩ := hU q hq
  exact ⟨p, hp, fun t x ↦ hbd t.1 x⟩

private lemma norm_le_one_of_contractive_norming {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (L : X →L[𝕜] X) {υ : TopologicalSpace X}
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    (hL : ∀ p ∈ Γ, ∀ x : X, p (L x) ≤ p x) : ‖L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← (isNormingSeminormSystem_iff.mp hΓ).2.2 (L x)]
  refine csSup_le (hΓ.isSeminormSystem.nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (hL p hp x).trans (hΓ.le_norm_of_mem hp x)

private lemma isContraction_of_lcSemigroup_contractive {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {S : SaksSpace 𝕜 X}
    {Γ : Set (Seminorm 𝕜 X)} (hnorm : IsNormingSeminormSystem 𝕜 S.mixedTopology Γ)
    {U : LCSemigroup 𝕜 S.Mixed} {T : BiContinuousSemigroup S}
    (hT_eq : ∀ (t : ℝ≥0) (x : X),
      T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x)))
    (hU_contr : ∀ (t : ℝ≥0),
      ∀ p ∈ (fun q : Seminorm 𝕜 X ↦
        q.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap) '' Γ,
      ∀ x : S.Mixed, p (U t x) ≤ p x) :
    T.IsContraction := by
  rw [BiContinuousSemigroup.isContraction_iff]
  intro t
  refine norm_le_one_of_contractive_norming (T t) hnorm fun p hp x ↦ ?_
  have hU_p := hU_contr t (p.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)
    (mem_image_of_mem _ hp) (toWithLinTop 𝕜 S.mixedTopology x)
  simpa [hT_eq] using hU_p

/-! ### 1. Closedness, Dense Domain, and Dissipativity (Items 3.1–3.6) -/

section Items3_1To3_6

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 3.2** (`rem:mixed_closed_densely_defined`): on a Saks space `(X, ‖·‖, τ)`, an
operator `A` is bi-closed iff it is sequentially `γ`-closed, and bi-densely defined iff it is
sequentially `γ`-densely defined (which implies `γ`-densely defined). -/
theorem mixed_closed_densely_defined (S : SaksSpace 𝕜 X) (A : X →ₗ.[𝕜] X) :
    (S.IsBiClosed A ↔ (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsSeqClosedGraph) ∧
      (S.IsBiDenseDomain A ↔ (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsSeqDenseDomain) ∧
      ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsSeqDenseDomain →
        Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed)) :=
  ⟨S.isBiClosed_iff_isSeqClosedGraph_mixed A,
    S.isBiDenseDomain_iff_isSeqDenseDomain_mixed A,
    LinearPMap.IsSeqDenseDomain.dense_domain⟩

omit [CompleteSpace X] in
/-- **Remark 3.5** (`rem:norming_diss_Banach_diss`): if `Γ_υ` is norming and `A` is
`Γ_υ`-dissipative, then `A` is `‖·‖`-dissipative on `(X, ‖·‖)`. -/
theorem normDissipative_of_norming_seminormDissipative {υ : TopologicalSpace X}
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) : A.IsNormDissipative :=
  hA.isNormDissipative_of_isNormingSeminormSystem hΓ

/-- **Remark 3.6** (`rem:bi_dissip_submixed`, Budde--Wegner Definition 3.2): a linear operator
`A` on a Saks space `S` is *bi-dissipative* if there exists a norming directed system `Γ_τ`
generating `S.coarseTopology` such that `A` is `Γ_τ`-dissipative. -/
def IsBiDissipative (S : SaksSpace 𝕜 X) (A : X →ₗ.[𝕜] X) : Prop :=
  ∃ Γ : Set (Seminorm 𝕜 X),
    IsNormingSeminormSystem 𝕜 S.coarseTopology Γ ∧ A.IsSeminormDissipative Γ

theorem isBiDissipative_def (S : SaksSpace 𝕜 X) (A : X →ₗ.[𝕜] X) :
    IsBiDissipative S A =
      (∃ Γ : Set (Seminorm 𝕜 X),
        IsNormingSeminormSystem 𝕜 S.coarseTopology Γ ∧ A.IsSeminormDissipative Γ) := by rfl

@[simp]
theorem isBiDissipative_iff (S : SaksSpace 𝕜 X) (A : X →ₗ.[𝕜] X) :
    IsBiDissipative S A ↔
      ∃ Γ : Set (Seminorm 𝕜 X),
        IsNormingSeminormSystem 𝕜 S.coarseTopology Γ ∧ A.IsSeminormDissipative Γ := by rfl

/-- **Remark 3.6** (`rem:bi_dissip_submixed`): if `A` is `Γ`-dissipative for a norming directed
system `Γ` generating `S.coarseTopology`, then `A` is dissipative with respect to both
`submixedSeminorms` and the norming system `submixedUnitSeminorms` generating
`S.submixedTopologyOf hΓ`. -/
theorem isSeminormDissipative_submixed_of_coarse (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) {A : X →ₗ.[𝕜] X}
    (hA : A.IsSeminormDissipative Γ) :
    let hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
    A.IsSeminormDissipative (submixedSeminorms 𝕜 hΓ_le) ∧
      IsNormingSeminormSystem 𝕜 (S.submixedTopologyOf hΓ) (submixedUnitSeminorms 𝕜 hΓ_le) ∧
      A.IsSeminormDissipative (submixedUnitSeminorms 𝕜 hΓ_le) := by
  let hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hdiss_full : A.IsSeminormDissipative (submixedSeminorms 𝕜 hΓ_le) := by
    rw [LinearPMap.isSeminormDissipative_iff]
    intro lam hlam x q hq
    rw [mem_submixedSeminorms_iff] at hq
    obtain ⟨idx, rfl⟩ := hq
    rw [submixedSeminorm_apply]
    have hci : submixedSeminorm hΓ_le idx (x : X) ≤
        lam⁻¹ * submixedSeminorm hΓ_le idx (algebraMap ℝ 𝕜 lam • (x : X) - A x) := by
      rw [submixedSeminorm_apply]
      refine ciSup_le fun n ↦ ?_
      have hterm := hA.seminorm_le_inv_mul hlam x (idx.seminormSeq n).2
      have hw : idx.weight n * (idx.seminormSeq n).1 (x : X) ≤
          lam⁻¹ * (idx.weight n *
            (idx.seminormSeq n).1 (algebraMap ℝ 𝕜 lam • (x : X) - A x)) := by
        calc idx.weight n * (idx.seminormSeq n).1 (x : X)
            ≤ idx.weight n * (lam⁻¹ *
                (idx.seminormSeq n).1 (algebraMap ℝ 𝕜 lam • (x : X) - A x)) :=
              mul_le_mul_of_nonneg_left hterm (idx.weight_nonneg n)
          _ = lam⁻¹ * (idx.weight n *
                (idx.seminormSeq n).1 (algebraMap ℝ 𝕜 lam • (x : X) - A x)) := by ring
      exact hw.trans (mul_le_mul_of_nonneg_left
        (le_submixedSeminorm hΓ_le idx n _) (inv_nonneg.mpr hlam.le))
    have hmul := mul_le_mul_of_nonneg_left hci hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, submixedSeminorm_apply] at hmul
  have hnorm_unit : IsNormingSeminormSystem 𝕜 (S.submixedTopologyOf hΓ)
      (submixedUnitSeminorms 𝕜 hΓ_le) := by
    rw [S.submixedTopologyOf_def]
    exact isNormingSeminormSystem_submixedUnitSeminorms hΓ
  have hdiss_unit : A.IsSeminormDissipative (submixedUnitSeminorms 𝕜 hΓ_le) := by
    rw [LinearPMap.isSeminormDissipative_iff]
    intro lam hlam x q hq
    exact (LinearPMap.isSeminormDissipative_iff _ _).mp hdiss_full hlam x q
      (submixedUnitSeminorms_subset_submixedSeminorms hΓ_le hq)
  exact ⟨hdiss_full, hnorm_unit, hdiss_unit⟩

/-- **Remark 3.6** (`rem:bi_dissip_submixed`, existential form): a bi-dissipative operator is
dissipative for both `submixedSeminorms` and the norming `submixedUnitSeminorms` of the
associated submixed topology `γ_s`. -/
theorem IsBiDissipative.exists_submixed_dissipative {S : SaksSpace 𝕜 X} {A : X →ₗ.[𝕜] X}
    (hbi : IsBiDissipative S A) :
    ∃ (Γ : Set (Seminorm 𝕜 X)) (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ),
      let hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
      A.IsSeminormDissipative (submixedSeminorms 𝕜 hΓ_le) ∧
        IsNormingSeminormSystem 𝕜 (S.submixedTopologyOf hΓ) (submixedUnitSeminorms 𝕜 hΓ_le) ∧
        A.IsSeminormDissipative (submixedUnitSeminorms 𝕜 hΓ_le) := by
  obtain ⟨Γ, hΓ, hA⟩ := (isBiDissipative_iff S A).mp hbi
  exact ⟨Γ, hΓ, isSeminormDissipative_submixed_of_coarse S hΓ hA⟩

end Items3_1To3_6

/-! ### 2. Resolvent, Range, Closedness, and Erratum 1 (Proposition 3.7) -/

section Proposition3_7

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Proposition 3.7 (a)** (`prop:lambda_A`, `eq:res_cont`): if `A` is `Γ`-dissipative for a
generating seminorm system `Γ` of a Hausdorff locally convex topology `υ`, then `λ - A` is
injective for all `λ > 0` and `(λ - A)⁻¹` satisfies `p ((λ - A)⁻¹ y) ≤ λ⁻¹ * p y` on
`Ran(λ - A)`. -/
theorem prop3_7_injective_and_resolvent_bound {υ : TopologicalSpace X}
    [hυ : IsHausdorffLCS 𝕜 υ] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) :
    (∀ ⦃lam : ℝ⦄, 0 < lam →
        Function.Injective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ∧
      (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ (y : X) (x : A.domain),
        algebraMap ℝ 𝕜 lam • (x : X) - A x = y → ∀ p ∈ Γ, p (x : X) ≤ lam⁻¹ * p y) := by
  have _ : T2Space (WithLinTop υ) := hυ.toT2Space
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := υ) hA
  refine ⟨fun lam hlam x₁ x₂ hx ↦ ?_, fun lam hlam y x hxy p hp ↦ ?_⟩
  · have hinj := hA'.smul_sub_injective hws hlam
    let e := toWithLinTop 𝕜 υ
    let y₁ : (A.conj e).domain :=
      ⟨e (x₁ : X), LinearPMap.mem_conj_domain.mpr (by simp [e])⟩
    let y₂ : (A.conj e).domain :=
      ⟨e (x₂ : X), LinearPMap.mem_conj_domain.mpr (by simp [e])⟩
    have hy : algebraMap ℝ 𝕜 lam • (y₁ : WithLinTop υ) - (A.conj e) y₁ =
        algebraMap ℝ 𝕜 lam • (y₂ : WithLinTop υ) - (A.conj e) y₂ := by
      simp only [y₁, y₂, LinearPMap.conj_apply_map, ← map_smul, ← map_sub]
      exact congrArg e hx
    exact Subtype.ext (congrArg (fun z : (A.conj e).domain ↦ e.symm (z : WithLinTop υ))
      (hinj hy))
  · subst hxy
    exact hA.seminorm_le_inv_mul hlam x hp

/-- **Proposition 3.7 (b), forward direction**: if `Ran(λ - A)` is (sequentially) `υ`-closed
for some `λ > 0`, then `A` is (sequentially) `υ`-closed. -/
theorem prop3_7_closed_of_closed_range {υ : TopologicalSpace X} [hυ : IsHausdorffLCS 𝕜 υ]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) :
    ((∃ lam : ℝ, 0 < lam ∧
        @IsClosed X υ (Set.range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) →
      (A.conj (toWithLinTop 𝕜 υ)).IsClosed) ∧
    ((∃ lam : ℝ, 0 < lam ∧
        IsSeqClosed (X := WithLinTop υ)
          (Set.range fun x : A.domain ↦
            toWithLinTop 𝕜 υ (algebraMap ℝ 𝕜 lam • (x : X) - A x))) →
      (A.conj (toWithLinTop 𝕜 υ)).IsSeqClosedGraph) := by
  have _ : T2Space (WithLinTop υ) := hυ.toT2Space
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := υ) hA
  constructor
  · rintro ⟨lam, hlam, hr⟩
    refine hA'.isClosed_of_isClosed_range hws hlam ?_
    rwa [range_conj_smul_sub_eq A lam]
  · rintro ⟨lam, hlam, hr⟩
    refine hA'.isSeqClosedGraph_of_isSeqClosed_range hws hlam ?_
    rwa [range_conj_smul_sub_eq A lam]

/-- **Proposition 3.7 (b), sharp sequential converse for `υ = γ`**: on a sequentially complete
Saks space, if `A` is `Γ_γ`-dissipative and sequentially `γ`-closed, then `Ran(λ - A)` is
sequentially `γ`-closed for all `λ > 0`. -/
theorem prop3_7_seqClosed_range_of_seqClosed [CompleteSpace X] (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ)
    (hclosed : (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsSeqClosedGraph) :
    ∀ lam : ℝ, 0 < lam →
      IsSeqClosed (X := S.Mixed) (Set.range fun x : A.domain ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (x : X) - A x)) := by
  intro lam hlam
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  have hr := hA'.isSeqClosed_range_of_isSeqClosedGraph
    (IsSeqComplete.cauchySeq_tendsto (E := S.Mixed)) hws hclosed hlam
  rwa [← range_conj_smul_sub_eq A lam]

/-- **Proposition 3.7 (b), sharp sequential converse for `υ = γ` (bi-closed form)**: on a
sequentially complete Saks space, if `A` is `Γ_γ`-dissipative and bi-closed, then `Ran(λ - A)` is
sequentially `γ`-closed for all `λ > 0`. -/
theorem prop3_7_seqClosed_range_of_biClosed [CompleteSpace X] (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) (hclosed : S.IsBiClosed A) :
    ∀ lam : ℝ, 0 < lam →
      IsSeqClosed (X := S.Mixed) (Set.range fun x : A.domain ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (x : X) - A x)) :=
  prop3_7_seqClosed_range_of_seqClosed S hΓ hA
    ((S.isBiClosed_iff_isSeqClosedGraph_mixed A).mp hclosed)

/-- **Proposition 3.7 (b), sharp topological converse for `υ = γ`**: on a complete Saks space,
if `A` is `Γ_γ`-dissipative and `γ`-closed, then `Ran(λ - A)` is `γ`-closed for all `λ > 0`. -/
theorem prop3_7_closed_range_of_mixedClosed [CompleteSpace X] (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ)
    (hclosed : (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsClosed) :
    ∀ lam : ℝ, 0 < lam →
      @IsClosed X S.mixedTopology
        (Set.range fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) := by
  intro lam hlam
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  have hr := hA'.isClosed_range_of_isClosed hws hclosed hlam
  rwa [range_conj_smul_sub_eq A lam] at hr

/-- **Proposition 3.7 (c)** (`prop:lambda_A`): if `Γ_υ` is norming and `A` is `Γ_υ`-dissipative,
then `λ - A` is surjective for some `λ > 0` iff for all `λ > 0`, and in that case
`(0, ∞) ⊆ ρ(A)`. -/
theorem prop3_7_norming_surjective_iff_and_resolventSet [CompleteSpace X]
    {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) :
    ((∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ↔
      (∀ lam : ℝ, 0 < lam →
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x))) ∧
    ((∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) →
      ∀ lam : ℝ, 0 < lam →
        algebraMap ℝ 𝕜 lam ∈
          @LinearPMap.resolventSet 𝕜 X _ _ UniformSpace.toTopologicalSpace _ A) := by
  let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
  have hAnorm := hA.isNormDissipative_of_isNormingSeminormSystem hΓ
  have hres : (∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) →
      ∀ lam : ℝ, 0 < lam → algebraMap ℝ 𝕜 lam ∈ A.resolventSet := by
    rintro ⟨lam₀, hlam₀, hsurj₀⟩ lam hlam
    exact hAnorm.mem_resolventSet_of_exists_surjective hlam₀ hsurj₀ hlam
  refine ⟨⟨fun h lam hlam ↦ (LinearPMap.smul_sub_bijective (hres h lam hlam)).2,
    fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩⟩, hres⟩

/-- **Proposition 3.7 (d)** (`prop:lambda_A`): on a sequentially complete Saks space, if `A` is
`Γ_γ`-dissipative, then `λ - A` is surjective for some `λ > 0` iff for all `λ > 0`, and in that
case `(0, ∞) ⊆ ρ_γ(A)`. -/
theorem prop3_7_mixed_surjective_iff_and_resolventSet [CompleteSpace X] (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ) :
    ((∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) ↔
      (∀ lam : ℝ, 0 < lam →
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x))) ∧
    ((∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) →
      ∀ lam : ℝ, 0 < lam →
        algebraMap ℝ 𝕜 lam ∈ (A.conj (toWithLinTop 𝕜 S.mixedTopology)).resolventSet) := by
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  have hseq := IsSeqComplete.cauchySeq_tendsto (E := S.Mixed)
  have hiff := hA'.surjective_iff_forall_surjective hseq hws
  simp_rw [conj_smul_sub_surjective_iff] at hiff
  refine ⟨hiff, fun ⟨lam₀, hlam₀, hsurj₀⟩ lam hlam ↦ ?_⟩
  exact hA'.mem_resolventSet_of_exists_surjective hseq hws hlam₀
    ((conj_smul_sub_surjective_iff lam₀).mpr hsurj₀) hlam

end Proposition3_7

/-! ### 2a. Erratum 1 Counterexample (`W × ℓ^∞(ℝ)`) -/

section Erratum1

/-- The closed subspace `W ⊆ ℓ^∞(ℝ)` of bounded functions with countable support. -/
def countableSupportSubmodule : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) ∞) where
  carrier := {f : lp (fun _ : ℝ ↦ ℝ) ∞ | (Function.support fun r : ℝ ↦ (f : ℝ → ℝ) r).Countable}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine (hf.union hg).mono fun r hr ↦ ?_
    simp only [Function.mem_support, lp.coeFn_add, Pi.add_apply, mem_union] at hr ⊢
    by_contra h
    push Not at h
    exact hr (by simp [h.1, h.2])
  smul_mem' c {f} hf := hf.mono fun r hr ↦ by
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hr ⊢
    exact right_ne_zero_of_mul hr

theorem countableSupportSubmodule_def :
    (countableSupportSubmodule : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) =
      {f : lp (fun _ : ℝ ↦ ℝ) ∞ |
        (Function.support fun r : ℝ ↦ (f : ℝ → ℝ) r).Countable} := by rfl

@[simp]
theorem mem_countableSupportSubmodule_iff {f : lp (fun _ : ℝ ↦ ℝ) ∞} :
    f ∈ countableSupportSubmodule ↔
      (Function.support fun r : ℝ ↦ (f : ℝ → ℝ) r).Countable := by rfl

theorem isClosed_countableSupportSubmodule :
    IsClosed (countableSupportSubmodule : Set (lp (fun _ : ℝ ↦ ℝ) ∞)) := by
  refine IsSeqClosed.isClosed fun u f hu huf ↦ ?_
  rw [Metric.tendsto_atTop] at huf
  have hsub : (Function.support fun r : ℝ ↦ (f : ℝ → ℝ) r) ⊆
      ⋃ n : ℕ, Function.support fun r : ℝ ↦ (u n : ℝ → ℝ) r := by
    intro r hr
    rw [Function.mem_support] at hr
    obtain ⟨N, hN⟩ := huf |(f : ℝ → ℝ) r| (abs_pos.mpr hr)
    have hlt := (lp.norm_apply_le_norm ENNReal.top_ne_zero (u N - f) r).trans_lt
      ((dist_eq_norm (u N) f).symm.trans_lt (hN N le_rfl))
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hlt
    refine mem_iUnion.mpr ⟨N, fun h0 ↦ lt_irrefl |(f : ℝ → ℝ) r| ?_⟩
    have h0' : (u N : ℝ → ℝ) r = 0 := h0
    rwa [h0', zero_sub, abs_neg] at hlt
  exact (Set.countable_iUnion fun n ↦ hu n).mono hsub

instance instCompleteSpaceCountableSupportSubmodule : CompleteSpace countableSupportSubmodule :=
  isClosed_countableSupportSubmodule.completeSpace_coe

private abbrev Erratum1Space := countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞

private def erratum1EvalFst (r : ℝ) : Erratum1Space →ₗ[ℝ] ℝ where
  toFun x := (x.1.1 : ℝ → ℝ) r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def erratum1EvalSnd (r : ℝ) : Erratum1Space →ₗ[ℝ] ℝ where
  toFun x := (x.2 : ℝ → ℝ) r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def erratum1Seminorm (s : Finset ℝ) : Seminorm ℝ Erratum1Space :=
  (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) ⊔
    (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r))

private lemma erratum1Seminorm_apply (s : Finset ℝ) (x : Erratum1Space) :
    erratum1Seminorm s x =
      max ((s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) x)
        ((s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r)) x) := rfl

private lemma erratum1Seminorm_le_norm (s : Finset ℝ) (x : Erratum1Space) :
    erratum1Seminorm s x ≤ ‖x‖ := by
  rw [erratum1Seminorm_apply, Prod.norm_def]
  exact max_le
    ((Seminorm.finset_sup_apply_le (norm_nonneg x.1) fun r _ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero x.1.1 r).trans (le_max_left _ _))
    ((Seminorm.finset_sup_apply_le (norm_nonneg x.2) fun r _ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero x.2 r).trans (le_max_right _ _))

private def erratum1CoarseSeminorms : Set (Seminorm ℝ Erratum1Space) :=
  Set.range erratum1Seminorm

@[instance_reducible]
private def erratum1CoarseTop : TopologicalSpace Erratum1Space :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℝ)
    (Subtype.val : erratum1CoarseSeminorms → Seminorm ℝ Erratum1Space)).topology

private lemma isNormingSeminormSystem_erratum1Coarse :
    IsNormingSeminormSystem ℝ erratum1CoarseTop erratum1CoarseSeminorms := by
  have hws : WithSeminorms (fun p : erratum1CoarseSeminorms ↦
      p.1.comp (toWithLinTop ℝ erratum1CoarseTop).symm.toLinearMap) := WithSeminorms.mk rfl
  have hdir : DirectedOn (· ≤ ·) erratum1CoarseSeminorms := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    exact ⟨erratum1Seminorm (s₁ ∪ s₂), ⟨s₁ ∪ s₂, rfl⟩,
      sup_le_sup (Finset.sup_mono Finset.subset_union_left)
        (Finset.sup_mono Finset.subset_union_left),
      sup_le_sup (Finset.sup_mono Finset.subset_union_right)
        (Finset.sup_mono Finset.subset_union_right)⟩
  have hsys : IsSeminormSystem ℝ erratum1CoarseTop erratum1CoarseSeminorms :=
    isSeminormSystem_iff.mpr ⟨⟨erratum1Seminorm ∅, ∅, rfl⟩, hdir, hws⟩
  have hle : ∀ p ∈ erratum1CoarseSeminorms, ∀ x : Erratum1Space, p x ≤ ‖x‖ := by
    rintro _ ⟨s, rfl⟩ x; exact erratum1Seminorm_le_norm s x
  refine isNormingSeminormSystem_iff.mpr ⟨hsys, hle, fun x ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hle p hp x) ?_⟩
  rw [Prod.norm_def]
  have hbd : BddAbove ((fun p : Seminorm ℝ Erratum1Space ↦ p x) '' erratum1CoarseSeminorms) :=
    ⟨‖x‖, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp x⟩
  refine max_le ?_ ?_
  · change ‖x.1.1‖ ≤ _; rw [lp.norm_eq_ciSup]
    refine ciSup_le fun r ↦ le_trans ?_ (le_csSup hbd ⟨erratum1Seminorm {r}, ⟨{r}, rfl⟩, rfl⟩)
    exact (Seminorm.le_finset_sup_apply
      (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r))
      (Finset.mem_singleton_self r)).trans (le_max_left _ _)
  · rw [lp.norm_eq_ciSup]
    refine ciSup_le fun r ↦ le_trans ?_ (le_csSup hbd ⟨erratum1Seminorm {r}, ⟨{r}, rfl⟩, rfl⟩)
    exact (Seminorm.le_finset_sup_apply
      (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r))
      (Finset.mem_singleton_self r)).trans (le_max_right _ _)

/-- The concrete sequentially complete Saks space `W × ℓ^∞(ℝ)` with product pointwise topology
used for Erratum 1. -/
def erratum1Saks : SaksSpace ℝ (countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞) :=
  ⟨erratum1CoarseTop, isNormingSeminormSystem_erratum1Coarse.isHausdorffLCS,
    isNormingSeminormSystem_erratum1Coarse.norm_le,
    ⟨erratum1CoarseSeminorms, isNormingSeminormSystem_erratum1Coarse⟩⟩

private lemma continuous_erratum1EvalFst (r : ℝ) :
    Continuous (fun z : erratum1Saks.Coarse ↦
      (erratum1EvalFst r) ((toWithLinTop ℝ erratum1Saks.coarseTopology).symm z)) :=
  isNormingSeminormSystem_erratum1Coarse.isSeminormSystem.withSeminorms.continuous_normedSpace_rng
    ℝ ((erratum1EvalFst r).comp (toWithLinTop ℝ erratum1Saks.coarseTopology).symm.toLinearMap)
    ⟨{⟨erratum1Seminorm {r}, ⟨{r}, rfl⟩⟩}, 1, fun z ↦ by
      simp only [Finset.sup_singleton, one_smul]
      exact (Seminorm.le_finset_sup_apply
        (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r))
        (Finset.mem_singleton_self r)).trans (le_max_left _ _)⟩

private lemma continuous_erratum1EvalSnd (r : ℝ) :
    Continuous (fun z : erratum1Saks.Coarse ↦
      (erratum1EvalSnd r) ((toWithLinTop ℝ erratum1Saks.coarseTopology).symm z)) :=
  isNormingSeminormSystem_erratum1Coarse.isSeminormSystem.withSeminorms.continuous_normedSpace_rng
    ℝ ((erratum1EvalSnd r).comp (toWithLinTop ℝ erratum1Saks.coarseTopology).symm.toLinearMap)
    ⟨{⟨erratum1Seminorm {r}, ⟨{r}, rfl⟩⟩}, 1, fun z ↦ by
      simp only [Finset.sup_singleton, one_smul]
      exact (Seminorm.le_finset_sup_apply
        (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r))
        (Finset.mem_singleton_self r)).trans (le_max_right _ _)⟩

theorem erratum1Saks_isSeqComplete : IsSeqComplete erratum1Saks.Mixed := by
  rw [erratum1Saks.isSeqComplete_mixed_iff_isSeqCompleteSet_closedBall, isSeqCompleteSet_iff]
  intro u hu huc
  let ec := toWithLinTop ℝ erratum1Saks.coarseTopology
  let x : ℕ → Erratum1Space := fun n ↦ ec.symm (u n)
  have hx_norm (n : ℕ) : ‖x n‖ ≤ 1 := by
    obtain ⟨y, hy, hyu⟩ := hu n
    have hx_eq : x n = y := by simp [x, ← hyu, ec]
    rw [hx_eq]
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hcoord1 (r : ℝ) : CauchySeq (fun n ↦ (x n).1.1 r) :=
    (AddMonoidHom.uniformContinuous_of_continuousAt_zero
      ((erratum1EvalFst r).comp ec.symm.toLinearMap).toAddMonoidHom
      (continuous_erratum1EvalFst r).continuousAt).comp_cauchySeq huc
  have hcoord2 (r : ℝ) : CauchySeq (fun n ↦ (x n).2 r) :=
    (AddMonoidHom.uniformContinuous_of_continuousAt_zero
      ((erratum1EvalSnd r).comp ec.symm.toLinearMap).toAddMonoidHom
      (continuous_erratum1EvalSnd r).continuousAt).comp_cauchySeq huc
  choose w0 hw0 using fun r : ℝ ↦ cauchySeq_tendsto_of_complete (hcoord1 r)
  choose v0 hv0 using fun r : ℝ ↦ cauchySeq_tendsto_of_complete (hcoord2 r)
  have hw0_le (r : ℝ) : |w0 r| ≤ 1 := le_of_tendsto (hw0 r).abs
    (Eventually.of_forall fun n ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (x n).1.1 r).trans
      ((le_max_left ‖(x n).1‖ ‖(x n).2‖).trans ((Prod.norm_def (x n)) ▸ hx_norm n)))
  have hv0_le (r : ℝ) : |v0 r| ≤ 1 := le_of_tendsto (hv0 r).abs
    (Eventually.of_forall fun n ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (x n).2 r).trans
      ((le_max_right ‖(x n).1‖ ‖(x n).2‖).trans ((Prod.norm_def (x n)) ▸ hx_norm n)))
  let w_lp : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨w0, memℓp_infty ⟨1, by rintro _ ⟨r, rfl⟩; exact hw0_le r⟩⟩
  let v_lp : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨v0, memℓp_infty ⟨1, by rintro _ ⟨r, rfl⟩; exact hv0_le r⟩⟩
  have hw_mem : w_lp ∈ countableSupportSubmodule := by
    have hsub : (Function.support fun r : ℝ ↦ (w_lp : ℝ → ℝ) r) ⊆
        ⋃ n : ℕ, Function.support fun r : ℝ ↦ ((x n).1.1 : ℝ → ℝ) r := by
      intro r hr
      rw [Function.mem_support] at hr
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hw0 r) |w0 r| (abs_pos.mpr hr)
      exact mem_iUnion.mpr ⟨N, fun h0 ↦ lt_irrefl |w0 r| <| by
        simpa [h0, Real.dist_eq] using hN N le_rfl⟩
    exact (Set.countable_iUnion fun n ↦ (x n).1.2).mono hsub
  let x0 : Erratum1Space := (⟨w_lp, hw_mem⟩, v_lp)
  have hx0_ball : x0 ∈ Metric.closedBall (0 : Erratum1Space) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (lp.norm_le_of_forall_le zero_le_one hw0_le)
      (lp.norm_le_of_forall_le zero_le_one hv0_le)
  refine ⟨ec x0, ⟨x0, hx0_ball, rfl⟩, ?_⟩
  have hu_eq : u = fun n ↦ ec (x n) := funext fun n ↦ by simp [x, ec]
  rw [hu_eq]
  have hws := isNormingSeminormSystem_erratum1Coarse.isSeminormSystem.withSeminorms
  change Tendsto (fun n ↦ (toWithLinTop ℝ erratum1CoarseTop (x n) : WithLinTop erratum1CoarseTop))
    atTop (𝓝 (toWithLinTop ℝ erratum1CoarseTop x0 : WithLinTop erratum1CoarseTop))
  rw [hws.tendsto_nhds]
  rintro ⟨_, ⟨s, rfl⟩⟩ ε hε
  have h1 := (eventually_all_finset s).mpr fun r _ ↦ Metric.tendsto_nhds.mp (hw0 r) ε hε
  have h2 := (eventually_all_finset s).mpr fun r _ ↦ Metric.tendsto_nhds.mp (hv0 r) ε hε
  filter_upwards [h1, h2] with n hn1 hn2
  change erratum1Seminorm s (x n - x0) < ε
  rw [erratum1Seminorm_apply]
  exact max_lt
    ((Seminorm.finset_sup_apply_lt hε) fun r hr ↦ by
      change |(x n).1.1 r - w0 r| < ε; simpa [Real.dist_eq] using hn1 r hr)
    ((Seminorm.finset_sup_apply_lt hε) fun r hr ↦ by
      change |(x n).2 r - v0 r| < ε; simpa [Real.dist_eq] using hn2 r hr)

private lemma isNormingSeminormSystem_erratum1Saks :
    IsNormingSeminormSystem ℝ erratum1Saks.coarseTopology erratum1CoarseSeminorms :=
  isNormingSeminormSystem_erratum1Coarse

private lemma erratum1Saks_submixed_eq_mixed :
    erratum1Saks.submixedTopologyOf isNormingSeminormSystem_erratum1Saks =
      erratum1Saks.mixedTopology := by
  refine erratum1Saks.submixedTopologyOf_eq_mixedTopology_of_decompose
    (Γ := erratum1CoarseSeminorms) isNormingSeminormSystem_erratum1Saks
    fun x ε hε p (hp : p ∈ erratum1CoarseSeminorms) ↦ ?_
  rcases hp with ⟨s, rfl⟩
  let w_fun : ℝ → ℝ := fun r ↦ if r ∈ s then (x.1.1 : ℝ → ℝ) r else 0
  let v_fun : ℝ → ℝ := fun r ↦ if r ∈ s then (x.2 : ℝ → ℝ) r else 0
  have hw_le (r : ℝ) : |w_fun r| ≤ ‖x.1‖ := by
    dsimp only [w_fun]; split_ifs
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.1.1 r
    · simp
  have hv_le (r : ℝ) : |v_fun r| ≤ ‖x.2‖ := by
    dsimp only [v_fun]; split_ifs
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.2 r
    · simp
  let w_lp : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨w_fun, memℓp_infty ⟨‖x.1‖, by rintro _ ⟨r, rfl⟩; exact hw_le r⟩⟩
  let v_lp : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨v_fun, memℓp_infty ⟨‖x.2‖, by rintro _ ⟨r, rfl⟩; exact hv_le r⟩⟩
  have hw_mem : w_lp ∈ countableSupportSubmodule := s.finite_toSet.countable.mono fun r hr ↦ by
    by_contra hns; have hns' : r ∉ s := hns; exact hr (by simp [w_lp, w_fun, hns'])
  let y : Erratum1Space := (⟨w_lp, hw_mem⟩, v_lp)
  refine ⟨y, x - y, (add_sub_cancel y x).symm, ?_, ?_⟩
  · rw [erratum1Seminorm_apply]
    have h1 : (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) (x - y) = 0 :=
      le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun r hr ↦ by
        change |(x.1.1 : ℝ → ℝ) r - w_fun r| ≤ 0; simp [w_fun, hr]) (apply_nonneg _ _)
    have h2 : (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r)) (x - y) = 0 :=
      le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun r hr ↦ by
        change |(x.2 : ℝ → ℝ) r - v_fun r| ≤ 0; simp [v_fun, hr]) (apply_nonneg _ _)
    simp [h1, h2]
  · rw [Prod.norm_def]
    have hy1 : ‖y.1‖ ≤ erratum1Seminorm s x := lp.norm_le_of_forall_le (apply_nonneg _ _) fun r ↦ by
      change |w_fun r| ≤ erratum1Seminorm s x; dsimp only [w_fun]; split_ifs with hr
      · exact (Seminorm.le_finset_sup_apply
          (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) hr).trans (le_max_left _ _)
      · exact (abs_zero (α := ℝ)).symm ▸ apply_nonneg _ _
    have hy2 : ‖y.2‖ ≤ erratum1Seminorm s x := lp.norm_le_of_forall_le (apply_nonneg _ _) fun r ↦ by
      change |v_fun r| ≤ erratum1Seminorm s x; dsimp only [v_fun]; split_ifs with hr
      · exact (Seminorm.le_finset_sup_apply
          (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r)) hr).trans (le_max_right _ _)
      · exact (abs_zero (α := ℝ)).symm ▸ apply_nonneg _ _
    exact (max_le hy1 hy2).trans (le_add_of_nonneg_right hε.le)

/-- The concrete linear operator `A(w, v) = (v - w, -v)` on `D(A) = W × W ⊆ W × ℓ^∞(ℝ)`. -/
def erratum1Op :
    (countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞) →ₗ.[ℝ]
      (countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞) where
  domain := countableSupportSubmodule.comap (LinearMap.snd ℝ countableSupportSubmodule _)
  toFun :=
    { toFun := fun x ↦ (⟨x.1.2 - x.1.1.1, countableSupportSubmodule.sub_mem x.2 x.1.1.2⟩, -x.1.2)
      map_add' := fun _ _ ↦ by
        ext r
        · simp [sub_add_sub_comm]
        · simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp [smul_sub, smul_neg] }

private def lpEval (r : ℝ) : lp (fun _ : ℝ ↦ ℝ) ∞ →ₗ[ℝ] ℝ where
  toFun f := (f : ℝ → ℝ) r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lpFinsetSeminorm (s : Finset ℝ) : Seminorm ℝ (lp (fun _ : ℝ ↦ ℝ) ∞) :=
  s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (lpEval r)

private lemma erratum1Seminorm_eq_max_lpFinset (s : Finset ℝ) (x : Erratum1Space) :
    erratum1Seminorm s x = max (lpFinsetSeminorm s x.1.1) (lpFinsetSeminorm s x.2) := by
  rw [erratum1Seminorm_apply]
  congr 1
  · refine le_antisymm
      (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun r hr ↦
        Seminorm.le_finset_sup_apply (p := fun r ↦ (normSeminorm ℝ ℝ).comp (lpEval r)) hr)
      (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun r hr ↦
        Seminorm.le_finset_sup_apply
          (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) hr)
  · refine le_antisymm
      (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun r hr ↦
        Seminorm.le_finset_sup_apply (p := fun r ↦ (normSeminorm ℝ ℝ).comp (lpEval r)) hr)
      (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun r hr ↦
        Seminorm.le_finset_sup_apply
          (p := fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r)) hr)

private lemma erratum1Op_isNorming_and_dissipative :
    ∃ Γ_γ : Set (Seminorm ℝ Erratum1Space),
      IsNormingSeminormSystem ℝ erratum1Saks.mixedTopology Γ_γ ∧
      erratum1Op.IsSeminormDissipative Γ_γ := by
  let hΓ_le : ∀ p ∈ erratum1CoarseSeminorms, ∀ x : Erratum1Space, p x ≤ ‖x‖ :=
    fun _ hp ↦ isNormingSeminormSystem_erratum1Saks.le_norm_of_mem hp
  have hnorm : IsNormingSeminormSystem ℝ erratum1Saks.mixedTopology
      (submixedUnitSeminorms ℝ hΓ_le) := by
    rw [← erratum1Saks_submixed_eq_mixed, SaksSpace.submixedTopologyOf_def]
    exact isNormingSeminormSystem_submixedUnitSeminorms isNormingSeminormSystem_erratum1Saks
  refine ⟨submixedUnitSeminorms ℝ hΓ_le, hnorm, ?_⟩
  rw [LinearPMap.isSeminormDissipative_iff]
  intro lam hlam x q hq
  rw [mem_submixedUnitSeminorms_iff] at hq
  obtain ⟨idx, rfl⟩ := hq
  choose s hs using fun n : ℕ ↦ (idx.seminormSeq n).2
  let idx_lp : SubmixedSeqIndex ℝ (lp (fun _ : ℝ ↦ ℝ) ∞) (Set.range lpFinsetSeminorm) :=
    { seminormSeq := fun n ↦ ⟨lpFinsetSeminorm (s n), mem_range_self (s n)⟩
      weight := idx.weight
      weight_nonneg := idx.weight_nonneg
      tendsto_weight := idx.tendsto_weight }
  have hle_lp : ∀ p ∈ Set.range lpFinsetSeminorm, ∀ f : lp (fun _ : ℝ ↦ ℝ) ∞, p f ≤ ‖f‖ := by
    rintro _ ⟨t, rfl⟩ f
    exact Seminorm.finset_sup_apply_le (norm_nonneg f) fun r _ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f r
  let q0 : Seminorm ℝ (lp (fun _ : ℝ ↦ ℝ) ∞) := submixedSeminorm hle_lp idx_lp
  have hq_eq (z : Erratum1Space) :
      submixedSeminorm hΓ_le idx.toSubmixedSeqIndex z = max (q0 z.1.1) (q0 z.2) := by
    rw [submixedSeminorm_apply]
    simp only [q0, submixedSeminorm_apply]
    have hterm (n : ℕ) : idx.weight n * (idx.seminormSeq n).1 z =
        max (idx.weight n * lpFinsetSeminorm (s n) z.1.1)
          (idx.weight n * lpFinsetSeminorm (s n) z.2) := by
      rw [← hs n, erratum1Seminorm_eq_max_lpFinset, mul_max_of_nonneg _ _ (idx.weight_nonneg n)]
    simp_rw [hterm]
    have hbd1 := bddAbove_submixedTerm hle_lp idx_lp z.1.1
    have hbd2 := bddAbove_submixedTerm hle_lp idx_lp z.2
    have hbdm : BddAbove (Set.range fun n ↦
        max (idx.weight n * lpFinsetSeminorm (s n) z.1.1)
          (idx.weight n * lpFinsetSeminorm (s n) z.2)) :=
      ⟨max (⨆ n, idx.weight n * lpFinsetSeminorm (s n) z.1.1)
          (⨆ n, idx.weight n * lpFinsetSeminorm (s n) z.2), by
        rintro _ ⟨n, rfl⟩; exact max_le_max (le_ciSup hbd1 n) (le_ciSup hbd2 n)⟩
    exact le_antisymm (ciSup_le fun n ↦ max_le_max (le_ciSup hbd1 n) (le_ciSup hbd2 n))
      (max_le (ciSup_le fun n ↦ (le_max_left _ _).trans (le_ciSup hbdm n))
        (ciSup_le fun n ↦ (le_max_right _ _).trans (le_ciSup hbdm n)))
  rw [hq_eq, hq_eq]
  have h1_eq : (algebraMap ℝ ℝ lam • (x : Erratum1Space) - erratum1Op x).1.1 =
      (lam + 1) • x.1.1.1 - x.1.2 := by
    refine lp.ext (funext fun r ↦ ?_)
    change lam * (x.1.1.1 : ℝ → ℝ) r - ((x.1.2 : ℝ → ℝ) r - (x.1.1.1 : ℝ → ℝ) r) =
      (lam + 1) * (x.1.1.1 : ℝ → ℝ) r - (x.1.2 : ℝ → ℝ) r
    ring
  have h2_eq : (algebraMap ℝ ℝ lam • (x : Erratum1Space) - erratum1Op x).2 =
      (lam + 1) • x.1.2 := by
    refine lp.ext (funext fun r ↦ ?_)
    change lam * (x.1.2 : ℝ → ℝ) r - -(x.1.2 : ℝ → ℝ) r = (lam + 1) * (x.1.2 : ℝ → ℝ) r
    ring
  rw [h1_eq, h2_eq]
  set M : ℝ := max (q0 ((lam + 1) • x.1.1.1 - x.1.2)) (q0 ((lam + 1) • x.1.2))
  have hsm (f : lp (fun _ : ℝ ↦ ℝ) ∞) : q0 ((lam + 1) • f) = (lam + 1) * q0 f := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hM2 : (lam + 1) * q0 x.1.2 ≤ M := hsm x.1.2 ▸ le_max_right _ _
  have hM1 : q0 ((lam + 1) • x.1.1.1 - x.1.2) ≤ M := le_max_left _ _
  have htri : (lam + 1) * q0 x.1.1.1 ≤ q0 ((lam + 1) • x.1.1.1 - x.1.2) + q0 x.1.2 :=
    calc (lam + 1) * q0 x.1.1.1 = q0 (((lam + 1) • x.1.1.1 - x.1.2) + x.1.2) := by
          rw [sub_add_cancel, hsm]
      _ ≤ q0 ((lam + 1) • x.1.1.1 - x.1.2) + q0 x.1.2 := map_add_le_add q0 _ _
  have hsq : lam * (lam + 1) ^ 2 * q0 x.1.1.1 ≤ (lam + 1) ^ 2 * M := by
    have hnnM : 0 ≤ M := (mul_nonneg (by linarith) (apply_nonneg q0 x.1.2)).trans hM2
    have h1 := mul_le_mul_of_nonneg_left htri (show 0 ≤ lam * (lam + 1) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ lam * (lam + 1) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hM2 hlam.le
    nlinarith
  have hw1 : lam * q0 x.1.1.1 ≤ M := by nlinarith [sq_pos_of_pos (by linarith : 0 < lam + 1)]
  have hw2 : lam * q0 x.1.2 ≤ M := by have hnn2 := apply_nonneg q0 x.1.2; nlinarith
  rw [mul_max_of_nonneg _ _ hlam.le]
  exact max_le hw1 hw2

private lemma erratum1Op_isClosed_mixed :
    (erratum1Op.conj (toWithLinTop ℝ erratum1Saks.mixedTopology)).IsClosed := by
  let e := toWithLinTop ℝ erratum1Saks.mixedTopology
  let ec := toWithLinTop ℝ erratum1Saks.coarseTopology
  rw [LinearPMap.isClosed_iff_forall_filter_tendsto]
  intro l _ x y hx hy
  have hx_c : Tendsto (fun v : (erratum1Op.conj e).domain ↦ ec (e.symm (v : erratum1Saks.Mixed))) l
      (𝓝 (ec (e.symm x))) := hx.mono_right (nhds_mono erratum1Saks.mixed_le_coarse)
  have hy_c : Tendsto (fun v : (erratum1Op.conj e).domain ↦ ec (e.symm ((erratum1Op.conj e) v))) l
      (𝓝 (ec (e.symm y))) := hy.mono_right (nhds_mono erratum1Saks.mixed_le_coarse)
  have heq_coords (r : ℝ) :
      ((e.symm x).2 r - (e.symm x).1.1 r = (e.symm y).1.1 r) ∧
        (-(e.symm x).2 r = (e.symm y).2 r) := by
    have h1 := ((continuous_erratum1EvalFst r).tendsto _).comp hx_c
    have h2 := ((continuous_erratum1EvalSnd r).tendsto _).comp hx_c
    have h3 := ((continuous_erratum1EvalFst r).tendsto _).comp hy_c
    have h4 := ((continuous_erratum1EvalSnd r).tendsto _).comp hy_c
    have h3' : Tendsto (fun v : (erratum1Op.conj e).domain ↦
        (e.symm (v : erratum1Saks.Mixed)).2 r - (e.symm (v : erratum1Saks.Mixed)).1.1 r) l
        (𝓝 ((e.symm y).1.1 r)) :=
      h3.congr fun v ↦ by dsimp only [Function.comp_apply]; rw [LinearPMap.conj_apply]; rfl
    have h4' : Tendsto (fun v : (erratum1Op.conj e).domain ↦
        -(e.symm (v : erratum1Saks.Mixed)).2 r) l
        (𝓝 ((e.symm y).2 r)) :=
      h4.congr fun v ↦ by dsimp only [Function.comp_apply]; rw [LinearPMap.conj_apply]; rfl
    exact ⟨tendsto_nhds_unique (h2.sub h1) h3', tendsto_nhds_unique h2.neg h4'⟩
  have hx_dom : (e.symm x).2 ∈ countableSupportSubmodule := by
    have heq_lp : (e.symm x).2 = (e.symm y).1.1 + (e.symm x).1.1 := lp.ext (funext fun r ↦ by
      rw [lp.coeFn_add, Pi.add_apply]; linarith [(heq_coords r).1])
    rw [heq_lp]
    exact countableSupportSubmodule.add_mem (e.symm y).1.2 (e.symm x).1.2
  refine ⟨LinearPMap.mem_conj_domain.mpr hx_dom, ?_⟩
  rw [LinearPMap.conj_apply]
  refine e.symm.injective (by
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext (Subtype.ext (lp.ext (funext fun r ↦ (heq_coords r).1)))
      (lp.ext (funext fun r ↦ (heq_coords r).2)))

private lemma erratum1Op_range_one_sub_not_isClosed_mixed :
    ¬ @IsClosed Erratum1Space erratum1Saks.mixedTopology
      (Set.range fun x : erratum1Op.domain ↦ (x : Erratum1Space) - erratum1Op x) := by
  intro hclosed
  have hrange : (Set.range fun x : erratum1Op.domain ↦ (x : Erratum1Space) - erratum1Op x) =
      (erratum1Op.domain : Set Erratum1Space) := by
    ext ⟨w, v⟩
    constructor
    · rintro ⟨⟨⟨w', v'⟩, hv'⟩, hEq⟩
      have h2 := congrArg Prod.snd hEq
      change v' - -v' = v at h2
      rw [sub_neg_eq_add, ← two_smul ℝ v'] at h2
      exact h2 ▸ countableSupportSubmodule.smul_mem 2 hv'
    · intro hv
      let v' : lp (fun _ : ℝ ↦ ℝ) ∞ := (2⁻¹ : ℝ) • v
      let w'_lp : lp (fun _ : ℝ ↦ ℝ) ∞ := (2⁻¹ : ℝ) • w.1 + (4⁻¹ : ℝ) • v
      have hw'_mem : w'_lp ∈ countableSupportSubmodule :=
        countableSupportSubmodule.add_mem (countableSupportSubmodule.smul_mem _ w.2)
          (countableSupportSubmodule.smul_mem _ hv)
      refine ⟨⟨(⟨w'_lp, hw'_mem⟩, v'), countableSupportSubmodule.smul_mem _ hv⟩, ?_⟩
      ext r
      · change w'_lp r - (v' r - w'_lp r) = w.1 r
        simp only [w'_lp, v', lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · change v' r - -v' r = v r
        simp only [v', lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrange] at hclosed
  let ind (F : Finset ℝ) : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨fun r ↦ if r ∈ F then 1 else 0,
      memℓp_infty ⟨1, by rintro _ ⟨r, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩
  have hind_mem (F : Finset ℝ) : ind F ∈ countableSupportSubmodule :=
    F.finite_toSet.countable.mono fun r hr ↦ by
      by_contra hnr; have hnr' : r ∉ F := hnr; exact hr (by simp [ind, hnr'])
  let net : Finset ℝ → Erratum1Space := fun F ↦ (0, ind F)
  let lim : Erratum1Space := (0, (1 : lp (fun _ : ℝ ↦ ℝ) ∞))
  have hnet_ball (F : Finset ℝ) : net F ∈ Metric.closedBall (0 : Erratum1Space) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le (by change ‖(0 : countableSupportSubmodule)‖ ≤ 1; simp)
      (lp.norm_le_of_forall_le zero_le_one fun r ↦ ?_)
    change |if r ∈ F then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num
  have hlim_ball : lim ∈ Metric.closedBall (0 : Erratum1Space) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by change ‖(0 : countableSupportSubmodule)‖ ≤ 1; simp)
      (lp.norm_le_of_forall_le zero_le_one fun _ ↦ by
        change |(1 : lp (fun _ : ℝ ↦ ℝ) ∞) _| ≤ 1; simp)
  have hnet_coarse : Tendsto net atTop (@nhds Erratum1Space erratum1Saks.coarseTopology lim) := by
    have hws := isNormingSeminormSystem_erratum1Coarse.isSeminormSystem.withSeminorms
    change Tendsto (fun F ↦ (toWithLinTop ℝ erratum1CoarseTop (net F) :
      WithLinTop erratum1CoarseTop)) atTop
      (𝓝 (toWithLinTop ℝ erratum1CoarseTop lim : WithLinTop erratum1CoarseTop))
    rw [hws.tendsto_nhds]
    rintro ⟨_, ⟨s, rfl⟩⟩ ε hε
    filter_upwards [eventually_ge_atTop s] with F hFs
    change erratum1Seminorm s (net F - lim) < ε
    have hzero : erratum1Seminorm s (net F - lim) = 0 := by
      rw [erratum1Seminorm_apply]
      have h1 : (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalFst r)) (net F - lim) = 0 :=
        le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun r _ ↦ by
          change |(0 : lp (fun _ : ℝ ↦ ℝ) ∞) r - (0 : lp (fun _ : ℝ ↦ ℝ) ∞) r| ≤ 0; simp)
          (apply_nonneg _ _)
      have h2 : (s.sup fun r ↦ (normSeminorm ℝ ℝ).comp (erratum1EvalSnd r)) (net F - lim) = 0 :=
        le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun r hr ↦ by
          have hrF : r ∈ F := hFs hr
          change |(ind F : ℝ → ℝ) r - (1 : lp (fun _ : ℝ ↦ ℝ) ∞) r| ≤ 0; simp [ind, hrF])
          (apply_nonneg _ _)
      simp [h1, h2]
    rwa [hzero]
  have hnet_mixed : Tendsto net atTop (@nhds Erratum1Space erratum1Saks.mixedTopology lim) := by
    let B := Metric.closedBall (0 : Erratum1Space) 1
    have hB_c : Tendsto (fun F ↦ (⟨net F, hnet_ball F⟩ : B)) atTop
        (@nhds B (TopologicalSpace.induced Subtype.val erratum1Saks.coarseTopology)
          ⟨lim, hlim_ball⟩) := by
      rw [@nhds_induced Erratum1Space B erratum1Saks.coarseTopology Subtype.val ⟨lim, hlim_ball⟩,
        tendsto_comap_iff]
      exact hnet_coarse
    rw [← erratum1Saks.induced_mixedTopology_eq_coarse_of_isBounded Metric.isBounded_closedBall,
      @nhds_induced Erratum1Space B erratum1Saks.mixedTopology Subtype.val ⟨lim, hlim_ball⟩,
      tendsto_comap_iff] at hB_c
    exact hB_c
  have hlim_mem : lim ∈ (erratum1Op.domain : Set Erratum1Space) := by
    let _ : TopologicalSpace Erratum1Space := erratum1Saks.mixedTopology
    exact hclosed.mem_of_tendsto hnet_mixed (Eventually.of_forall fun F ↦ hind_mem F)
  have h_univ : (Set.univ : Set ℝ).Countable := by
    have hsup : (Function.support fun r : ℝ ↦ ((1 : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) r) =
        Set.univ := by ext r; simp
    change (Function.support fun r : ℝ ↦ ((1 : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) r).Countable
      at hlim_mem
    rwa [hsup] at hlim_mem
  exact (Set.countable_univ_iff.not.mpr not_countable) h_univ

/-- **Erratum 1 counterexample** (refuting the literal net-closed converse of Proposition 3.7(b)
under only sequential completeness of `(X, γ)`): `erratum1Saks` on `W × ℓ^∞(ℝ)` is a sequentially
complete Saks space, `erratum1Op` is `Γ_γ`-dissipative for a norming directed system `Γ_γ`
generating `γ`, `erratum1Op` is `γ`-closed, yet `Ran(1 - erratum1Op)` is not `γ`-closed in
`(X, γ)`. -/
theorem erratum1_prop3_7_b_counterexample :
    IsSeqComplete erratum1Saks.Mixed ∧
      (∃ Γ_γ : Set (Seminorm ℝ (countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞)),
        IsNormingSeminormSystem ℝ erratum1Saks.mixedTopology Γ_γ ∧
        erratum1Op.IsSeminormDissipative Γ_γ) ∧
      (erratum1Op.conj (toWithLinTop ℝ erratum1Saks.mixedTopology)).IsClosed ∧
      ¬ @IsClosed (countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞) erratum1Saks.mixedTopology
        (Set.range fun x : erratum1Op.domain ↦
          algebraMap ℝ ℝ 1 • (x : countableSupportSubmodule × lp (fun _ : ℝ ↦ ℝ) ∞) -
            erratum1Op x) := by
  refine ⟨erratum1Saks_isSeqComplete, erratum1Op_isNorming_and_dissipative,
    erratum1Op_isClosed_mixed, ?_⟩
  convert erratum1Op_range_one_sub_not_isClosed_mixed using 2
  ext z
  simp [one_smul]

end Erratum1

/-! ### 3. Generation of Contraction Bi-Continuous Semigroups (Theorem 3.9) -/

section Theorem3_9

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Theorem 3.9** (`thm:gen_bi_cont_contraction`): for a sequentially complete Saks space
`(X, ‖·‖, τ)`, a topology `υ` with `τ ⊆ υ ⊆ τ_{‖·‖}` receiving all `γ`-convergent sequences
(where `IsHausdorffLCS 𝕜 υ` and `τ_{‖·‖} ⊆ υ` follow from `hΓ`), and a bi-densely defined,
`Γ_υ`-dissipative operator `A` with norming `Γ_υ`, `A` generates a `τ`-bi-continuous contraction
semigroup iff `λ - A` is surjective for some `λ > 0`. -/
theorem gen_bi_cont_contraction (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {υ : TopologicalSpace X} (h_υ_coarse : υ ≤ S.coarseTopology)
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto u atTop (@nhds X υ x))
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 υ Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ) :
    (∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
  BiContinuousSemigroup.biContinuous_contraction_iff_surjective
    h_υ_coarse h_seq hΓ hD hA

/-- **Theorem 3.9, specialization `υ = τ`** (`lumer_phillips-rev01.tex:588–590`; recovers
Budde--Wegner Theorem 3.6 without requiring norm-closedness of `A`). -/
theorem gen_bi_cont_contraction_coarse (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ) :
    (∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
  gen_bi_cont_contraction S le_rfl (fun _ _ h ↦ h.mono_right (nhds_mono S.mixed_le_coarse))
    hΓ hD hA

/-- **Theorem 3.9, specialization `υ = γ_s`** (`lumer_phillips-rev01.tex:591–592`). -/
theorem gen_bi_cont_contraction_submixed (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {Γ₀ Γ : Set (Seminorm 𝕜 X)} (hΓ₀ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ₀)
    (hΓ : IsNormingSeminormSystem 𝕜 (S.submixedTopologyOf hΓ₀) Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ) :
    (∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
  gen_bi_cont_contraction S (S.submixedOf_le_coarse hΓ₀)
    (fun _ _ h ↦ h.mono_right (nhds_mono (S.mixed_le_submixedOf hΓ₀))) hΓ hD hA

/-- **Theorem 3.9, specialization `υ = γ`** (`lumer_phillips-rev01.tex:593`). -/
theorem gen_bi_cont_contraction_mixed (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ) :
    (∃ T : BiContinuousSemigroup S, T.IsContraction ∧ T.generator = A) ↔
      ∃ lam : ℝ, 0 < lam ∧
        Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x) :=
  gen_bi_cont_contraction S S.mixed_le_coarse (fun _ _ h ↦ h) hΓ hD hA

end Theorem3_9

/-! ### 4. Mixed-Type Lumer--Phillips and Budde--Wegner Comparison (Theorems 3.10–3.12) -/

section Theorems3_10To3_12

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma generator_of_toBiContinuousSemigroup_closure [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) (A : X →ₗ.[𝕜] X)
    (U : LCSemigroup 𝕜 S.Mixed) (hU : IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap))
    (hgen : U.lcGenerator = (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure) :
    ∃ T : BiContinuousSemigroup S,
      (∀ (t : ℝ≥0) (x : X),
        T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x))) ∧
      T.generator =
        (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure.conj
          (toWithLinTop 𝕜 S.mixedTopology).symm ∧
      S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) := by
  have hU_seq : U.IsLocallySeqEquicontinuous :=
    (isLocallyEquicontinuous_of_global hU).isLocallySeqEquicontinuous
  let T := U.toBiContinuousSemigroup hU_seq
  have hT_eq : ∀ (t : ℝ≥0) (x : X),
      T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x)) :=
    fun t x ↦ U.toBiContinuousSemigroup_apply hU_seq t x
  have hT_gen : T.generator =
      (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure.conj
        (toWithLinTop 𝕜 S.mixedTopology).symm := by
    rw [U.generator_toBiContinuousSemigroup hU_seq, hgen]
  have hT_equi : IsEquicontinuousFamily (E := S.Mixed) ℝ≥0 (fun t ↦
      (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap)) := by
    rw [isEquicontinuousFamily_iff]
    intro q hq
    obtain ⟨p, hp, hbd⟩ := (isEquicontinuousFamily_iff _ _).mp hU q hq
    refine ⟨p, hp, fun t x ↦ ?_⟩
    have hUtx : (toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap) x = U t x := by
      simp [hT_eq]
    simpa [hUtx] using hbd t x
  exact ⟨T, hT_eq, hT_gen, S.isEquitightFamily_of_isEquicontinuousFamily_mixed hT_equi⟩

/-- **Theorem 3.10** (`thm:lumer_phillips_mixed_type`): on a complete Saks space `(X, ‖·‖, τ)`,
if `A` is `γ`-densely defined, `Γ_γ`-dissipative, and `Ran(λ - A)` is `γ`-dense for some `λ > 0`:
(a) its `γ`-closure generates a `γ`-strongly continuous, `γ`-equicontinuous semigroup `U` (which
induces a `τ`-bi-continuous semigroup `T` with the transported closure as generator);
(b) if `Γ_γ` is norming, then `T` is a contraction semigroup;
(c) `T` is `(‖·‖, τ)`-equitight (as noted in `BiAdmissibleSaks`, Wiweger's seminorm
characterization yields `(‖·‖, τ)`-equitightness directly from `γ`-equicontinuity without needing
`γ = γ_s`). -/
theorem lumer_phillips_mixed_type [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X}
    (hD : Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed))
    (hA : A.IsSeminormDissipative Γ)
    (hrange : ∃ lam : ℝ, 0 < lam ∧
      Dense (Set.range fun x : A.domain ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (x : X) - A x))) :
    ∃ (U : LCSemigroup 𝕜 S.Mixed) (T : BiContinuousSemigroup S),
      IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap) ∧
      (∀ (t : ℝ≥0) (x : X),
        T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x))) ∧
      U.lcGenerator = (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure ∧
      T.generator =
        (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure.conj
          (toWithLinTop 𝕜 S.mixedTopology).symm ∧
      S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) ∧
      (IsNormingSeminormSystem 𝕜 S.mixedTopology Γ → T.IsContraction) := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  have hws := withSeminorms_image_comp_symm hΓ
  have hA' := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  obtain ⟨lam₀, hlam₀, hd_rng⟩ := hrange
  have hd_rng' : Dense (Set.range fun x : (A.conj e).domain ↦
      algebraMap ℝ 𝕜 lam₀ • (x : S.Mixed) - (A.conj e) x) := by
    rw [range_conj_smul_sub_eq A lam₀]; exact hd_rng
  obtain ⟨U, hU_equi, hU_contr, hU_gen⟩ :=
    lumer_phillips_locallyConvex hws hD hA' ⟨lam₀, hlam₀, hd_rng'⟩
  obtain ⟨T, hT_eq, hT_gen, hT_equitight⟩ :=
    generator_of_toBiContinuousSemigroup_closure S A U hU_equi hU_gen
  exact ⟨U, T, hU_equi, hT_eq, hU_gen, hT_gen, hT_equitight,
    fun hnorm ↦ isContraction_of_lcSemigroup_contractive hnorm hT_eq hU_contr⟩

/-- **Theorem 3.10 (b)–(c) packaged for norming `Γ_γ`** (`thm:lumer_phillips_mixed_type`). -/
theorem lumer_phillips_mixed_type_norming [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.mixedTopology Γ) {A : X →ₗ.[𝕜] X}
    (hD : Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed))
    (hA : A.IsSeminormDissipative Γ)
    (hrange : ∃ lam : ℝ, 0 < lam ∧
      Dense (Set.range fun x : A.domain ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (x : X) - A x))) :
    ∃ (U : LCSemigroup 𝕜 S.Mixed) (T : BiContinuousSemigroup S),
      IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap) ∧
      T.IsContraction ∧
      S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) ∧
      U.lcGenerator = (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure ∧
      T.generator =
        (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure.conj
          (toWithLinTop 𝕜 S.mixedTopology).symm := by
  obtain ⟨U, T, hU_equi, _, hU_gen, hT_gen, hT_equitight, hcontr⟩ :=
    lumer_phillips_mixed_type S hΓ.isSeminormSystem hD hA hrange
  exact ⟨U, T, hU_equi, hcontr hΓ, hT_equitight, hU_gen, hT_gen⟩

private noncomputable def toBiContinuousOfSubmixed
    (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (U : LCSemigroup 𝕜 (S.SubmixedOf hΓ)) (hU_seq : U.IsLocallySeqEquicontinuous) :
    BiContinuousSemigroup S :=
  let es := toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)
  BiContinuousSemigroup.ofSeqEquicontinuous
    (S.isHausdorffLCS_submixedOf hΓ).toIsTopologicalAddGroup
    (fun _ _ ↦ S.tendsto_submixedTopologyOf_iff hΓ)
    (fun t ↦
      { toFun := fun x ↦ es.symm (U t (es x))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp })
    (by ext x; simp)
    (fun t s ↦ by ext x; simp [U.map_add_apply])
    (fun x ↦ (U.continuous_orbit (es x)).congr fun _ ↦ rfl)
    (fun T₀ u hu ↦ ((LCSemigroup.isLocallySeqEquicontinuous_iff U).mp hU_seq T₀
      (fun n ↦ es (u n)) hu).congr (Eventually.of_forall fun _ _ _ ↦ rfl))

private lemma generator_toBiContinuousOfSubmixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (U : LCSemigroup 𝕜 (S.SubmixedOf hΓ)) (hU_seq : U.IsLocallySeqEquicontinuous) :
    (toBiContinuousOfSubmixed S hΓ U hU_seq).generator =
      U.lcGenerator.conj (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm := by
  let es := toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)
  let T := toBiContinuousOfSubmixed S hΓ U hU_seq
  have hseq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X (S.submixedTopologyOf hΓ) x) ↔
        Tendsto u atTop (@nhds X S.mixedTopology x) :=
    fun _ _ ↦ S.tendsto_submixedTopologyOf_iff hΓ
  have hT_apply (t : ℝ≥0) (x : X) : T t x = es.symm (U t (es x)) := by
    dsimp only [T, toBiContinuousOfSubmixed]
    rw [BiContinuousSemigroup.ofSeqEquicontinuous_apply]
    rfl
  have hpt (x : X) (t : ℝ) : es (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) =
      t⁻¹ • (U t.toNNReal (es x) - es x) := by
    rw [map_smul, map_sub, algebraMap_smul, hT_apply, toWithLinTop_apply_symm]
  ext x
  · rw [T.mem_generator_domain_iff_tendsto_of_seqEq hseq, LinearPMap.mem_conj_domain,
      U.mem_lcGenerator_domain_iff]
    simp only [LinearEquiv.symm_symm]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨es y, hy.congr (hpt x)⟩, fun ⟨y, hy⟩ ↦ ⟨es.symm y, ?_⟩⟩
    change Tendsto (fun t : ℝ ↦ es _) (𝓝[>] 0) (𝓝 (es (es.symm y)))
    rw [toWithLinTop_apply_symm]
    exact hy.congr fun t ↦ (hpt x t).symm
  · rename_i hx₁ hx₂
    have hx₂' : es x ∈ U.lcGenerator.domain := by simpa using LinearPMap.mem_conj_domain.mp hx₂
    rw [LinearPMap.conj_apply]
    have hT := T.tendsto_generator_of_seqEq hseq ⟨x, hx₁⟩
    have hU := (U.tendsto_lcGenerator ⟨es x, hx₂'⟩).congr fun t ↦ (hpt x t).symm
    change Tendsto (fun t : ℝ ↦ es (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))) (𝓝[>] 0)
      (𝓝 (U.lcGenerator ⟨es x, hx₂'⟩)) at hU
    change Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) (𝓝[>] 0)
      (@nhds X (S.submixedTopologyOf hΓ) (es.symm (U.lcGenerator ⟨es x, hx₂'⟩))) at hU
    let _ : TopologicalSpace X := S.submixedTopologyOf hΓ
    let _ : T2Space X := (S.isHausdorffLCS_submixedOf hΓ).toT2Space
    exact tendsto_nhds_unique hT hU

/-- **Theorem 3.11** (`thm:lumer_phillips_budde_wegner`) & **Remark 3.12 (a)**
(`rem:gap_budde_wegner`): on a sequentially complete Saks space `S` for which `(X, γ_s)` is
complete, if `A` is bi-densely defined, `Γ`-dissipative for a norming system `Γ` generating `τ`,
and `Ran(λ - A)` is bi-dense (equivalently sequentially `γ`-dense) for some `λ > 0`, then the
`γ_s`-closure of `A` generates a `τ`-bi-continuous contraction semigroup on `S`. (Contractivity is
established via Theorem 3.9 with `υ = γ_s` per Remark 3.12 (a).) -/
theorem lumer_phillips_budde_wegner [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    [CompleteSpace (S.SubmixedOf hΓ)] {A : X →ₗ.[𝕜] X}
    (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ)
    (hrange : ∃ lam : ℝ, 0 < lam ∧ ∀ y : X, ∃ u : ℕ → A.domain,
      Bornology.IsBounded (Set.range fun n ↦ algebraMap ℝ 𝕜 lam • (u n : X) - A (u n)) ∧
      Tendsto (fun n ↦ algebraMap ℝ 𝕜 lam • (u n : X) - A (u n))
        atTop (@nhds X S.coarseTopology y)) :
    let es := toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)
    ∃ T : BiContinuousSemigroup S,
      T.IsContraction ∧
      T.generator = (A.conj es).closure.conj es.symm := by
  let es := toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)
  have hsub_diss := isSeminormDissipative_submixed_of_coarse S hΓ hA
  have hnorm_s := hsub_diss.2.1
  have hA_s : A.IsSeminormDissipative (submixedUnitSeminorms 𝕜 fun _ hp ↦ hΓ.le_norm_of_mem hp) :=
    hsub_diss.2.2
  have hws_s := withSeminorms_image_comp_symm hnorm_s.isSeminormSystem
  have hA_conj := isSeminormDissipative_conj_image (υ := S.submixedTopologyOf hΓ) hA_s
  have hD_s : Dense ((A.conj es).domain : Set (S.SubmixedOf hΓ)) :=
    ((S.isBiDenseDomain_iff_isSeqDenseDomain_of_seqEq (S.submixedTopologyOf hΓ)
      (fun _ _ ↦ S.tendsto_submixedTopologyOf_iff hΓ) A).mp hD).dense_domain
  obtain ⟨lam₀, hlam₀, hbi_rng⟩ := hrange
  have hd_rng_s : Dense (Set.range fun x : (A.conj es).domain ↦
      algebraMap ℝ 𝕜 lam₀ • (x : S.SubmixedOf hΓ) - (A.conj es) x) := by
    rw [range_conj_smul_sub_eq A lam₀]
    intro y
    obtain ⟨u, hbdd, htau⟩ := hbi_rng (es.symm y)
    have hs_lim : Tendsto (fun n ↦ es (algebraMap ℝ 𝕜 lam₀ • (u n : X) - A (u n))) atTop
        (𝓝 y) :=
      (S.tendsto_submixedTopologyOf_iff_isBounded_and_coarse hΓ).mpr ⟨hbdd, htau⟩
    exact mem_closure_of_tendsto hs_lim (Eventually.of_forall fun n ↦ mem_range_self (u n))
  obtain ⟨U, hU_equi, _, hU_gen⟩ :=
    lumer_phillips_locallyConvex hws_s hD_s hA_conj ⟨lam₀, hlam₀, hd_rng_s⟩
  have hU_seq : U.IsLocallySeqEquicontinuous :=
    (isLocallyEquicontinuous_of_global hU_equi).isLocallySeqEquicontinuous
  let T := toBiContinuousOfSubmixed S hΓ U hU_seq
  have hT_gen : T.generator = (A.conj es).closure.conj es.symm := by
    rw [generator_toBiContinuousOfSubmixed S hΓ U hU_seq, hU_gen]
  have hbar_diss :
      T.generator.IsSeminormDissipative
        (submixedUnitSeminorms 𝕜 fun _ hp ↦ hΓ.le_norm_of_mem hp) := by
    have hcl_diss := hA_conj.closure fun _ hp ↦ hws_s.continuous_seminorm ⟨_, hp⟩
    rw [hT_gen, LinearPMap.isSeminormDissipative_iff]
    intro lam hlam x q hq
    let x₀ : (A.conj es).closure.domain :=
      ⟨es (x : X), LinearPMap.mem_conj_domain.mp x.2⟩
    have hstep := (LinearPMap.isSeminormDissipative_iff _ _).mp hcl_diss hlam x₀
      (q.comp es.symm.toLinearMap) (mem_image_of_mem _ hq)
    change lam * q (es.symm x₀) ≤
      q (es.symm (algebraMap ℝ 𝕜 lam • (x₀ : _) - (A.conj es).closure x₀)) at hstep
    rw [map_sub, map_smul] at hstep
    simpa [x₀, LinearPMap.conj_apply] using hstep
  have hbar_surj : ∃ lam : ℝ, 0 < lam ∧ Function.Surjective
      (fun x : T.generator.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - T.generator x) := by
    refine ⟨lam₀, hlam₀, ?_⟩
    rw [hT_gen, ← conj_smul_sub_surjective_iff (υ := S.submixedTopologyOf hΓ) lam₀]
    have hconj : ((A.conj es).closure.conj es.symm).conj es = (A.conj es).closure := by
      simpa using LinearPMap.conj_symm_conj es.symm (A.conj es).closure
    change Function.Surjective (fun x : (((A.conj es).closure.conj es.symm).conj es).domain ↦ _)
    rw [hconj]
    exact (hA_conj.closure_surjective_and_mem_resolventSet hws_s hD_s hlam₀ hd_rng_s hlam₀).1
  obtain ⟨T', hT'_contr, hT'_gen⟩ :=
    (gen_bi_cont_contraction_submixed S hΓ hnorm_s T.isBiDenseDomain_generator hbar_diss).mpr
      hbar_surj
  exact ⟨T, (BiContinuousSemigroup.eq_of_generator_eq hT'_gen.symm) ▸ hT'_contr, hT_gen⟩

/-- **Remark 3.12 (b)** (`rem:gap_budde_wegner`): `(X, ‖·‖, τ)` is complete as a Saks space
(i.e. `(X, γ)` is complete) iff the closed `‖·‖`-unit ball is `τ`-complete. -/
theorem completeSpace_mixed_iff_isComplete_closedBall_coarse (S : SaksSpace 𝕜 X) :
    CompleteSpace S.Mixed ↔
      IsComplete (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) :=
  S.completeSpace_mixed_iff_isComplete_closedBall

/-- **Remark 3.12 (c)** (`rem:gap_budde_wegner`): when `γ = γ_s`, the hypotheses of Theorem 3.11
(bi-densely defined, bi-dissipative, and bi-dense range of `λ - A`) yield all hypotheses of
Theorem 3.10 (a) and (b). -/
theorem budde_wegner_hypotheses_of_submixed_eq_mixed (S : SaksSpace 𝕜 X)
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (h_eq : S.submixedTopologyOf hΓ = S.mixedTopology) {A : X →ₗ.[𝕜] X}
    (hD : S.IsBiDenseDomain A) (hA : A.IsSeminormDissipative Γ)
    (hrange : ∃ lam : ℝ, 0 < lam ∧ ∀ y : X, ∃ u : ℕ → A.domain,
      Bornology.IsBounded (Set.range fun n ↦ algebraMap ℝ 𝕜 lam • (u n : X) - A (u n)) ∧
      Tendsto (fun n ↦ algebraMap ℝ 𝕜 lam • (u n : X) - A (u n))
        atTop (@nhds X S.coarseTopology y)) :
    Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed) ∧
      (∃ Γ_γ : Set (Seminorm 𝕜 X),
        IsNormingSeminormSystem 𝕜 S.mixedTopology Γ_γ ∧ A.IsSeminormDissipative Γ_γ) ∧
      ∃ lam : ℝ, 0 < lam ∧ Dense (Set.range fun x : A.domain ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (x : X) - A x)) := by
  have hsub := isSeminormDissipative_submixed_of_coarse S hΓ hA
  refine ⟨hD.dense_mixed, ?_, ?_⟩
  · refine ⟨submixedUnitSeminorms 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp), ?_, hsub.2.2⟩
    simpa [h_eq] using hsub.2.1
  · obtain ⟨lam, hlam, hr⟩ := hrange
    refine ⟨lam, hlam, fun y ↦ ?_⟩
    obtain ⟨u, hbdd, htau⟩ := hr ((toWithLinTop 𝕜 S.mixedTopology).symm y)
    have hmix : Tendsto (fun n ↦
        toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 lam • (u n : X) - A (u n)))
        atTop (𝓝 y) :=
      S.tendsto_mixedTopology_iff.mpr ⟨hbdd, htau⟩
    exact mem_closure_of_tendsto hmix (Eventually.of_forall fun n ↦ mem_range_self (u n))

end Theorems3_10To3_12

/-! ### 5. Mazur Space, `X°`, Dual Norm, and Dual Lumer--Phillips (Lines 815–847) -/

section MazurAndDual

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- The closed subspace `X°` of `StrongDual 𝕜 X` (`lumer_phillips-rev01.tex:824`): norm-continuous
functionals that are `τ`-sequentially continuous on `‖·‖`-bounded sets. -/
def saksSeqDual (S : SaksSpace 𝕜 X) : Submodule 𝕜 (StrongDual 𝕜 X) := S.seqContDual

theorem saksSeqDual_def (S : SaksSpace 𝕜 X) : saksSeqDual S = S.seqContDual := by rfl

@[simp]
theorem mem_saksSeqDual_iff {S : SaksSpace 𝕜 X} {f : StrongDual 𝕜 X} :
    f ∈ saksSeqDual S ↔
      ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
        ∀ x : X, Tendsto u atTop (@nhds X S.coarseTopology x) →
          Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  S.mem_seqContDual_iff

/-- **Cooper--Wilansky Mazur characterization** (`lumer_phillips-rev01.tex:820–826`):
`(X, γ)` is a Mazur space iff `X_γ' = X°`. -/
theorem isMazurSpace_mixed_iff_eq_saksSeqDual (S : SaksSpace 𝕜 X) :
    IsMazurSpace 𝕜 S.Mixed ↔ LinearMap.range S.mixedDualToNormDual.toLinearMap = saksSeqDual S :=
  S.isMazurSpace_mixed_iff_range_eq_seqContDual

/-- **Cooper I.1.18** (`lumer_phillips-rev01.tex:818–819, 842–843`): `X_γ'` is a closed subspace
(hence a Banach space) of `X'`, and the strong topology `τ_b = β(X_γ', X)` coincides with the
operator-norm topology `‖·‖_{X_γ'}`. -/
theorem strongDual_mixed_complete_and_topology_eq_norm (S : SaksSpace 𝕜 X) :
    IsClosed (Set.range S.mixedDualToNormDual) ∧
      CompleteSpace (StrongDual 𝕜 S.Mixed) ∧
      StrongDualB.instTopologicalSpace 𝕜 S.Mixed =
        TopologicalSpace.induced
          (S.mixedDualToNormDual ∘ (toStrongDualB 𝕜 S.Mixed).symm) inferInstance ∧
      (UniformSpace.toTopologicalSpace : TopologicalSpace (StrongDual 𝕜 S.Mixed)) =
        TopologicalSpace.induced S.mixedDualToNormDual inferInstance ∧
      ∀ φ : StrongDual 𝕜 S.Mixed,
        boundedPolarSeminorm 𝕜 (S.isVonNBounded_mixed_iff_isBounded.mpr
          (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : X) 1))) φ =
          ‖S.mixedDualToNormDual φ‖ :=
  ⟨S.isClosed_range_mixedDualToNormDual,
    S.completeSpace_strongDual_mixed,
    S.strongDualB_mixed_topology_eq_induced_norm,
    S.strongDual_mixed_topology_eq_induced_norm,
    S.boundedPolarSeminorm_closedBall_eq_norm_mixedDualToNormDual⟩

/-- **Corollary 3.15** (`cor:lumer_phillips_dual`): on a complete Saks space `(X, ‖·‖, τ)`, if
`A` is `γ`-densely defined and `Γ_γ`-dissipative and its `γ`-dual operator `A'` is
`‖·‖_{X_γ'}`-dissipative, then `A`'s `γ`-closure generates a `γ`-equicontinuous, `γ`-strongly
continuous semigroup (hence `τ`-bi-continuous and `(‖·‖, τ)`-equitight), and contractive whenever
`Γ_γ` is norming. -/
theorem lumer_phillips_dual [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X}
    (hD : Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed))
    (hA : A.IsSeminormDissipative Γ)
    (hA' : ∀ ⦃lam : ℝ⦄, 0 < lam →
      ∀ x' : ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).dualOperator hD).domain,
        lam * ‖S.mixedDualToNormDual (x' : StrongDual 𝕜 S.Mixed)‖ ≤
          ‖S.mixedDualToNormDual (algebraMap ℝ 𝕜 lam • (x' : StrongDual 𝕜 S.Mixed) -
            (A.conj (toWithLinTop 𝕜 S.mixedTopology)).dualOperator hD x')‖) :
    ∃ (U : LCSemigroup 𝕜 S.Mixed) (T : BiContinuousSemigroup S),
      IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap) ∧
      (∀ (t : ℝ≥0) (x : X),
        T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x))) ∧
      U.lcGenerator = (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure ∧
      T.generator =
        (A.conj (toWithLinTop 𝕜 S.mixedTopology)).closure.conj
          (toWithLinTop 𝕜 S.mixedTopology).symm ∧
      S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) ∧
      (IsNormingSeminormSystem 𝕜 S.mixedTopology Γ → T.IsContraction) := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  have hws := withSeminorms_image_comp_symm hΓ
  have hAγ := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  let q' : Seminorm 𝕜 (StrongDual 𝕜 S.Mixed) :=
    (normSeminorm 𝕜 (StrongDual 𝕜 X)).comp S.mixedDualToNormDual.toLinearMap
  have hsep : ∀ φ : StrongDual 𝕜 S.Mixed, φ ≠ 0 → ∃ q ∈ ({q'} : Set _), q φ ≠ 0 := by
    intro φ hφ
    refine ⟨q', mem_singleton q', ?_⟩
    change ‖S.mixedDualToNormDual φ‖ ≠ 0
    exact norm_ne_zero_iff.mpr fun h0 ↦ hφ (S.injective_mixedDualToNormDual (by simpa using h0))
  have hA'diss : ((A.conj e).dualOperator hD).IsSeminormDissipative {q'} := by
    rw [LinearPMap.isSeminormDissipative_iff]
    rintro lam hlam x' _ rfl
    exact hA' hlam x'
  obtain ⟨U, hU_equi, hU_contr, hU_gen⟩ :=
    lumer_phillips_locallyConvex_of_dual_dissipative hws hD hAγ hsep hA'diss
  obtain ⟨T, hT_eq, hT_gen, hT_equitight⟩ :=
    generator_of_toBiContinuousSemigroup_closure S A U hU_equi hU_gen
  exact ⟨U, T, hU_equi, hT_eq, hU_gen, hT_gen, hT_equitight,
    fun hnorm ↦ isContraction_of_lcSemigroup_contractive hnorm hT_eq hU_contr⟩

end MazurAndDual

/-! ### 6. Semi-Reflexive Lumer--Phillips (Remark 3.17 & Theorem 3.18) -/

section SemiReflexive

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Remark 3.17** (`rem:semireflexive`): on a complete, semi-reflexive Saks space `(X, ‖·‖, τ)`,
any `Γ_γ`-dissipative operator `A` with `Ran(λ - A) = X` for some `λ > 0` is automatically
`γ`-densely defined and `γ`-closed. -/
theorem semiReflexive_automatic_dense_and_closed [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (S : SaksSpace 𝕜 X) [CompleteSpace S.Mixed] [IsSemiReflexive 𝕜 S.Mixed]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ)
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) :
    Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed) ∧
      (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsClosed := by
  have hws := withSeminorms_image_comp_symm hΓ
  have hAγ := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  obtain ⟨lam₀, hlam₀, hsurj₀⟩ := hsurj
  have hsurjγ := (conj_smul_sub_surjective_iff (υ := S.mixedTopology) lam₀).mpr hsurj₀
  have hD := dense_domain_of_weakCompact_bounded hws hAγ hlam₀ hsurjγ
    ((isSemiReflexive_iff_weakCompact_bounded).mp inferInstance)
  have hclosed := (lumer_phillips_locallyConvex_of_semiReflexive hws hAγ hlam₀ hsurjγ).1
  exact ⟨hD, hclosed⟩

/-- **Theorem 3.18** (`thm:lumer_phillips_semi_reflexive`, sharpened per Remark 3.17): on a
complete, semi-reflexive Saks space `(X, ‖·‖, τ)`, if `A` is `Γ_γ`-dissipative and
`Ran(λ - A) = X` for some `λ > 0`, then `A` is automatically `γ`-densely defined and `γ`-closed,
and `A` generates a `γ`-equicontinuous, `γ`-strongly continuous semigroup `U` (hence
`τ`-bi-continuous and `(‖·‖, τ)`-equitight `T` with `T.generator = A`), which is contractive
whenever `Γ_γ` is norming. -/
theorem lumer_phillips_semi_reflexive [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (S : SaksSpace 𝕜 X)
    [CompleteSpace S.Mixed] [IsSemiReflexive 𝕜 S.Mixed]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsSeminormSystem 𝕜 S.mixedTopology Γ)
    {A : X →ₗ.[𝕜] X} (hA : A.IsSeminormDissipative Γ)
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective (fun x : A.domain ↦ algebraMap ℝ 𝕜 lam • (x : X) - A x)) :
    Dense ((A.conj (toWithLinTop 𝕜 S.mixedTopology)).domain : Set S.Mixed) ∧
      (A.conj (toWithLinTop 𝕜 S.mixedTopology)).IsClosed ∧
      ∃ (U : LCSemigroup 𝕜 S.Mixed) (T : BiContinuousSemigroup S),
        IsEquicontinuousFamily ℝ≥0 (fun t ↦ (U t).toLinearMap) ∧
        (∀ (t : ℝ≥0) (x : X),
          T t x = (toWithLinTop 𝕜 S.mixedTopology).symm (U t (toWithLinTop 𝕜 S.mixedTopology x))) ∧
        U.lcGenerator = A.conj (toWithLinTop 𝕜 S.mixedTopology) ∧
        T.generator = A ∧
        S.IsEquitightFamily ℝ≥0 (fun t ↦ (T t).toLinearMap) ∧
        (IsNormingSeminormSystem 𝕜 S.mixedTopology Γ → T.IsContraction) := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  have hws := withSeminorms_image_comp_symm hΓ
  have hAγ := isSeminormDissipative_conj_image (υ := S.mixedTopology) hA
  obtain ⟨lam₀, hlam₀, hsurj₀⟩ := hsurj
  have hsurjγ := (conj_smul_sub_surjective_iff (υ := S.mixedTopology) lam₀).mpr hsurj₀
  have hD := dense_domain_of_weakCompact_bounded hws hAγ hlam₀ hsurjγ
    ((isSemiReflexive_iff_weakCompact_bounded).mp inferInstance)
  obtain ⟨hclosed, U, hU_equi, hU_contr, hU_gen⟩ :=
    lumer_phillips_locallyConvex_of_semiReflexive hws hAγ hlam₀ hsurjγ
  have hcl_eq : (A.conj e).closure = A.conj e := LinearPMap.eq_of_eq_graph
    (hclosed.isClosable.graph_closure_eq_closure_graph.symm.trans
      hclosed.submodule_topologicalClosure_eq)
  obtain ⟨T, hT_eq, hT_gen, hT_equitight⟩ :=
    generator_of_toBiContinuousSemigroup_closure S A U hU_equi (hU_gen.trans hcl_eq.symm)
  have hT_gen' : T.generator = A := by rw [hT_gen, hcl_eq, LinearPMap.conj_symm_conj]
  exact ⟨hD, hclosed, U, T, hU_equi, hT_eq, hU_gen, hT_gen', hT_equitight,
    fun hnorm ↦ isContraction_of_lcSemigroup_contractive hnorm hT_eq hU_contr⟩

end SemiReflexive

end Papers.arxiv_2206_00887
