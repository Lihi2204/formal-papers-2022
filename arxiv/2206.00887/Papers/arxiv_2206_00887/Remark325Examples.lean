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

public import PaperLib.Analysis.LocallyConvex.BoundedContinuousSaks
public import PaperLib.Analysis.Semigroups.BiContinuous
public import PaperLib.Analysis.Semigroups.BiContinuousGeneration
public import PaperLib.Analysis.Semigroups.BiContinuousYosida
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_00887.LumerPhillips
public import Papers.arxiv_2206_00887.EquicontinuityDuality

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Section 3 (Remark 3.25 Examples): Left Translation and Gauss--Weierstrass Semigroups

This module formalizes the two main counterexample semigroups in Remark 3.25
(`rem:bi_dissip_not_reasonable`) of Karsten Kruse and Christian Seifert, *A note on the
Lumer--Phillips theorem for bi-continuous semigroups* (`arXiv:2206.00887v1`,
`lumer_phillips-rev01.tex`, lines 1074–1104), using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2206.00887v1`)

* Left translation semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` (lines 1090–1100):
  `leftTranslationOp`, `leftTranslationSemigroup`, `leftTranslationSemigroup_isContraction`,
  `leftTranslationSemigroup_isLocallyEquicontinuous_coarse`,
  `leftTranslationSemigroup_not_isQuasiEquicontinuous_coarse`,
  `leftTranslationSemigroup_rescale_generator_not_isBiDissipative`,
  `leftTranslationSemigroup_exists_rescale_mixed_dissipative`
* Gauss--Weierstrass semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` for `0 < d` (lines 1081–1100):
  `gaussMeasure`, `gaussWeierstrassOp`, `gaussWeierstrassSemigroup`,
  `gaussWeierstrassSemigroup_isContraction`,
  `gaussWeierstrassSemigroup_not_isLocallyEquicontinuous_coarse`,
  `gaussWeierstrassSemigroup_not_isQuasiEquicontinuous_coarse`,
  `gaussWeierstrassSemigroup_rescale_generator_not_isBiDissipative`,
  `gaussWeierstrassSemigroup_exists_rescale_mixed_dissipative`
-/

public section

namespace Papers.arxiv_2206_00887

open Filter Function MeasureTheory ProbabilityTheory Set Topology LocallyConvex
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Uniformity

universe v

/-! ### 1. Shared Criterion: Rescaled Bi-Dissipative Generator Implies Quasi-`τ`-Equicontinuity -/

section Shared

/-- If a `τ`-bi-continuous semigroup `T` on a sequentially complete Saks space `S` has a rescaling
`T.rescale α` whose generator is bi-dissipative, then `T` is quasi-`τ`-equicontinuous (via
Proposition 3.21 and `mem_resolventSet_generator`). -/
private lemma isQuasiEquicontinuous_coarse_of_rescale_biDissipative
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : SaksSpace ℝ X) [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S)
    {α : ℝ} (hbd : IsBiDissipative S (T.rescale α).generator) :
    ∃ β : ℝ, IsEquicontinuousFamily (E := S.Coarse) ℝ≥0
      (fun t ↦ Real.exp (-β * (t : ℝ)) •
        ((toWithLinTop ℝ S.coarseTopology).toLinearMap.comp
          ((T t).toLinearMap.comp (toWithLinTop ℝ S.coarseTopology).symm.toLinearMap))) := by
  obtain ⟨Γ, hΓ, hA⟩ := (isBiDissipative_iff S _).mp hbd
  obtain ⟨ω, hω⟩ := (T.rescale α).exists_hasType
  have hlam_pos : 0 < max 1 (ω + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam_gt : ω < max 1 (ω + 1) := lt_of_lt_of_le (lt_add_one ω) (le_max_right _ _)
  have hsurj : ∃ lam : ℝ, 0 < lam ∧ Function.Surjective
      (fun x : (T.rescale α).generator.domain ↦
        algebraMap ℝ ℝ lam • (x : X) - (T.rescale α).generator x) :=
    ⟨max 1 (ω + 1), hlam_pos,
      ((T.rescale α).isResolventAt_generator_laplaceResolvent hω hlam_gt).smul_sub_surjective⟩
  obtain ⟨T', hT'_gen, _, Γ', hΓ', hT'_p⟩ :=
    (biContinuous_contraction_seminorms_iff_coarse S (T.rescale α).isBiDenseDomain_generator).mpr
      ⟨hsurj, Γ, hΓ, hA⟩
  have hT'_eq : T' = T.rescale α := BiContinuousSemigroup.eq_of_generator_eq hT'_gen
  subst hT'_eq
  refine ⟨α, ?_⟩
  rw [isEquicontinuousFamily_iff]
  intro q hq
  have hq_cont : @Continuous X ℝ S.coarseTopology _
      (q.comp (toWithLinTop ℝ S.coarseTopology).toLinearMap) :=
    @Continuous.comp X S.Coarse ℝ S.coarseTopology _ _ _ _ hq (@continuous_id X S.coarseTopology)
  obtain ⟨p, hp, C, hqC⟩ := hΓ'.isSeminormSystem.continuous_seminorm_iff.mp hq_cont
  have hp_cont : Continuous (p.comp (toWithLinTop ℝ S.coarseTopology).symm.toLinearMap) :=
    hΓ'.isSeminormSystem.continuous_of_mem hp
  refine ⟨C • p.comp (toWithLinTop ℝ S.coarseTopology).symm.toLinearMap,
    hp_cont.const_smul (C : ℝ), fun t y ↦ ?_⟩
  have hpt : (Real.exp (-α * (t : ℝ)) •
      ((toWithLinTop ℝ S.coarseTopology).toLinearMap.comp
        ((T t).toLinearMap.comp (toWithLinTop ℝ S.coarseTopology).symm.toLinearMap))) y =
      toWithLinTop ℝ S.coarseTopology
        ((T.rescale α) t ((toWithLinTop ℝ S.coarseTopology).symm y)) := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearMap.coe_coe, BiContinuousSemigroup.rescale_apply, map_smul,
      algebraMap_smul]
  rw [hpt]
  calc q (toWithLinTop ℝ S.coarseTopology
        ((T.rescale α) t ((toWithLinTop ℝ S.coarseTopology).symm y)))
      ≤ (C : ℝ) * p ((T.rescale α) t ((toWithLinTop ℝ S.coarseTopology).symm y)) := hqC _
    _ ≤ (C : ℝ) * p ((toWithLinTop ℝ S.coarseTopology).symm y) :=
        mul_le_mul_of_nonneg_left (hT'_p t p hp _) C.coe_nonneg

private lemma continuous_boundedCompactSupSeminorm_coarse {Ω : Type v} [TopologicalSpace Ω]
    {K : Set Ω} (hK : IsCompact K) :
    Continuous ((boundedCompactSupSeminorm ℝ K hK).comp
      (toWithLinTop ℝ (boundedContinuousSaks ℝ Ω).coarseTopology).symm.toLinearMap) := by
  have hS := (isNormingSeminormSystem_compactOpenSeminorms ℝ Ω).isSeminormSystem
  have hc : @Continuous (Ω →ᵇ ℝ) ℝ (compactOpenTopology ℝ Ω) _ (boundedCompactSupSeminorm ℝ K hK) :=
    hS.continuous_of_mem ((mem_compactOpenSeminorms_iff ℝ).mpr ⟨K, hK, rfl⟩)
  change @Continuous (Ω →ᵇ ℝ) ℝ (boundedContinuousSaks ℝ Ω).coarseTopology _
    (boundedCompactSupSeminorm ℝ K hK)
  rw [boundedContinuousSaks_coarseTopology]
  exact hc

private lemma exists_boundedCompactSupSeminorm_ge_of_continuous {Ω : Type v} [TopologicalSpace Ω]
    {q : Seminorm ℝ (boundedContinuousSaks ℝ Ω).Coarse} (hq : Continuous q) :
    ∃ (K : Set Ω) (hK : IsCompact K) (C : ℝ≥0),
      ∀ f : Ω →ᵇ ℝ,
        q (toWithLinTop ℝ (boundedContinuousSaks ℝ Ω).coarseTopology f) ≤
          (C : ℝ) * boundedCompactSupSeminorm ℝ K hK f := by
  have hS := (isNormingSeminormSystem_compactOpenSeminorms ℝ Ω).isSeminormSystem
  have hq_cont : @Continuous (Ω →ᵇ ℝ) ℝ (compactOpenTopology ℝ Ω) _
      (q.comp (toWithLinTop ℝ (boundedContinuousSaks ℝ Ω).coarseTopology).toLinearMap) := by
    rw [← boundedContinuousSaks_coarseTopology ℝ Ω]
    exact @Continuous.comp (Ω →ᵇ ℝ) (boundedContinuousSaks ℝ Ω).Coarse ℝ
      (boundedContinuousSaks ℝ Ω).coarseTopology _ _ _ _ hq
      (@continuous_id (Ω →ᵇ ℝ) (boundedContinuousSaks ℝ Ω).coarseTopology)
  obtain ⟨p, hp, C, hqC⟩ := hS.continuous_seminorm_iff.mp hq_cont
  obtain ⟨K, hK, rfl⟩ := (mem_compactOpenSeminorms_iff ℝ).mp hp
  exact ⟨K, hK, C, fun f ↦ hqC f⟩

end Shared

/-! ### 2. Remark 3.25: The Left Translation Semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` -/

section LeftTranslation

/-- The left translation operator `(T_L(t) f)(x) = f(x + t)` on `C_b(ℝ, ℝ)`. -/
noncomputable def leftTranslationOp (t : ℝ≥0) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ f (x + (t : ℝ)), f.continuous.comp (continuous_id.add continuous_const)⟩
          (2 * ‖f‖)
          fun x y ↦ by
            change dist (f (x + t)) (f (y + t)) ≤ 2 * ‖f‖
            rw [dist_eq_norm]
            calc ‖f (x + t) - f (y + t)‖
                ≤ ‖f (x + t)‖ + ‖f (y + t)‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := by ring
      map_add' := fun f g ↦ by ext x; rfl
      map_smul' := fun c f ↦ by ext x; rfl }
    1 (fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
      exact f.norm_coe_le_norm (x + (t : ℝ)))

@[simp]
theorem leftTranslationOp_apply (t : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    leftTranslationOp t f x = f (x + (t : ℝ)) := by
  dsimp only [leftTranslationOp]
  rfl

/-- The **left translation semigroup** on `(C_b(ℝ), ‖·‖_∞, τ_co)` (`rem:bi_dissip_not_reasonable`,
`lumer_phillips-rev01.tex:1090–1095`). -/
noncomputable def leftTranslationSemigroup :
    BiContinuousSemigroup (boundedContinuousSaks ℝ ℝ) where
  toFun := leftTranslationOp
  map_zero' := by ext f x; simp
  map_add' := fun t s ↦ by
    ext f x
    simp only [ContinuousLinearMap.comp_apply, leftTranslationOp_apply, NNReal.coe_add]
    ring_nf
  exp_bounded' := ⟨1, 0, le_rfl, fun t ↦ by
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦
        f.norm_coe_le_norm (x + (t : ℝ))⟩
  coarse_strongly_continuous' := fun f ↦ by
    have hws := (isNormingSeminormSystem_compactOpenSeminorms ℝ ℝ).isSeminormSystem.withSeminorms
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    change Tendsto (fun t : ℝ≥0 ↦ toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology
      (leftTranslationOp t f)) (𝓝 t₀)
      (𝓝 (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology (leftTranslationOp t₀ f)))
    rw [boundedContinuousSaks_coarseTopology, hws.tendsto_nhds _ _]
    rintro ⟨p, hp⟩ ε hε
    obtain ⟨K, hK, rfl⟩ := (mem_compactOpenSeminorms_iff ℝ).mp hp
    let K' : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K ×ˢ Set.Icc ((t₀ : ℝ) - 1) ((t₀ : ℝ) + 1))
    have hK' : IsCompact K' :=
      (hK.prod isCompact_Icc).image (continuous_fst.add continuous_snd)
    have huc := hK'.uniformContinuousOn_of_continuous f.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
    have hnhds : Set.Ioo ((t₀ : ℝ) - min 1 δ) ((t₀ : ℝ) + min 1 δ) ∈ 𝓝 (t₀ : ℝ) :=
      Ioo_mem_nhds (by linarith [lt_min zero_lt_one hδ]) (by linarith [lt_min zero_lt_one hδ])
    have hmem : (fun t : ℝ≥0 ↦ (t : ℝ)) ⁻¹'
        Set.Ioo ((t₀ : ℝ) - min 1 δ) ((t₀ : ℝ) + min 1 δ) ∈ 𝓝 t₀ :=
      continuous_subtype_val.continuousAt hnhds
    filter_upwards [hmem] with t ht
    change boundedCompactSupSeminorm ℝ K hK (leftTranslationOp t f - leftTranslationOp t₀ f) < ε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · have h0 : boundedCompactSupSeminorm ℝ ∅ isCompact_empty
          (leftTranslationOp t f - leftTranslationOp t₀ f) = 0 := by
        rw [boundedCompactSupSeminorm_apply]; simp
      linarith
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne
        (continuous_norm.comp
          (leftTranslationOp t f - leftTranslationOp t₀ f).continuous).continuousOn
      have hle : boundedCompactSupSeminorm ℝ K hK (leftTranslationOp t f - leftTranslationOp t₀ f) ≤
          ‖(leftTranslationOp t f - leftTranslationOp t₀ f) x₀‖ :=
        (boundedCompactSupSeminorm_le_iff ℝ hK (norm_nonneg _)).mpr fun x hx ↦ hmax hx
      refine hle.trans_lt ?_
      have h1 : x₀ + (t : ℝ) ∈ K' :=
        ⟨(x₀, (t : ℝ)), ⟨hx₀, by linarith [ht.1, min_le_left 1 δ],
          by linarith [ht.2, min_le_left 1 δ]⟩, rfl⟩
      have h2 : x₀ + (t₀ : ℝ) ∈ K' :=
        ⟨(x₀, (t₀ : ℝ)), ⟨hx₀, by linarith, by linarith⟩, rfl⟩
      have hdist : dist (x₀ + (t : ℝ)) (x₀ + (t₀ : ℝ)) < δ := by
        rw [Real.dist_eq]
        have heq : (x₀ + (t : ℝ)) - (x₀ + (t₀ : ℝ)) = (t : ℝ) - (t₀ : ℝ) := by ring
        rw [heq, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right 1 δ], by linarith [ht.2, min_le_right 1 δ]⟩
      simpa [Real.dist_eq] using hδ_uc _ h1 _ h2 hdist
  locally_bi_equicontinuous' := fun T₀ u x _ hu ↦ by
    have hws := (isNormingSeminormSystem_compactOpenSeminorms ℝ ℝ).isSeminormSystem.withSeminorms
    intro U hU
    rw [uniformity_eq_comap_neg_add_nhds_zero] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hV' : V ∈ @nhds (WithLinTop (compactOpenTopology ℝ ℝ))
        (WithLinTop.instTopologicalSpace (compactOpenTopology ℝ ℝ)) 0 := by
      rw [WithLinTop.toTopologicalSpace_uniformSpace, boundedContinuousSaks_coarseTopology] at hV
      exact hV
    obtain ⟨s, ε, hε, hsV⟩ := (hws.mem_nhds_iff 0 V).mp hV'
    have hmem_K (p : compactOpenSeminorms ℝ ℝ) :
        ∃ K : Set ℝ, ∃ hK : IsCompact K, boundedCompactSupSeminorm ℝ K hK = p.1 :=
      (mem_compactOpenSeminorms_iff ℝ).mp p.2
    let K_all : Set ℝ := ⋃ p ∈ s, Classical.choose (hmem_K p)
    have hK_all : IsCompact K_all := s.isCompact_biUnion fun p _ ↦
      Classical.choose (Classical.choose_spec (hmem_K p))
    let K' : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K_all ×ˢ Set.Icc (0 : ℝ) (T₀ : ℝ))
    have hK' : IsCompact K' :=
      (hK_all.prod isCompact_Icc).image (continuous_fst.add continuous_snd)
    have hu_co : Tendsto (fun n ↦ toWithLinTop ℝ (compactOpenTopology ℝ ℝ) (u n))
        atTop (𝓝 (toWithLinTop ℝ (compactOpenTopology ℝ ℝ) x)) := by
      rw [boundedContinuousSaks_coarseTopology] at hu
      exact hu
    have hu_K' := (hws.tendsto_nhds _ _).mp hu_co
      ⟨boundedCompactSupSeminorm ℝ K' hK', (mem_compactOpenSeminorms_iff ℝ).mpr ⟨K', hK', rfl⟩⟩ ε hε
    filter_upwards [hu_K'] with n hn t ht
    refine hVU (hsV ?_)
    rw [boundedContinuousSaks_coarseTopology]
    change -(0 : WithLinTop (compactOpenTopology ℝ ℝ)) +
      toWithLinTop ℝ (compactOpenTopology ℝ ℝ) (leftTranslationOp t (u n - x)) ∈ _
    rw [neg_zero, zero_add, Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun p hp ↦ ?_
    change p.1 (leftTranslationOp t (u n - x)) < ε
    have hp_eq : boundedCompactSupSeminorm ℝ (Classical.choose (hmem_K p))
        (Classical.choose (Classical.choose_spec (hmem_K p))) = p.1 :=
      Classical.choose_spec (Classical.choose_spec (hmem_K p))
    rw [← hp_eq]
    have hle : boundedCompactSupSeminorm ℝ (Classical.choose (hmem_K p))
        (Classical.choose (Classical.choose_spec (hmem_K p)))
        (leftTranslationOp t (u n - x)) ≤ boundedCompactSupSeminorm ℝ K' hK' (u n - x) := by
      rw [boundedCompactSupSeminorm_le_iff ℝ _ (apply_nonneg _ _)]
      intro z hz
      have hz' : z + (t : ℝ) ∈ K' :=
        ⟨(z, (t : ℝ)), ⟨Set.mem_biUnion hp hz, t.coe_nonneg, ht.2⟩, rfl⟩
      exact norm_apply_le_boundedCompactSupSeminorm ℝ hK' (u n - x) hz'
    exact hle.trans_lt (by simpa using hn)

@[simp]
theorem leftTranslationSemigroup_apply (t : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    leftTranslationSemigroup t f x = f (x + (t : ℝ)) := by
  dsimp only [leftTranslationSemigroup]
  exact leftTranslationOp_apply t f x

theorem leftTranslationSemigroup_isContraction : leftTranslationSemigroup.IsContraction := by
  rw [BiContinuousSemigroup.isContraction_iff]
  intro t
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦
    f.norm_coe_le_norm (x + (t : ℝ))

/-- The left translation semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` IS locally `τ_co`-equicontinuous
(`rem:bi_dissip_not_reasonable`, `lumer_phillips-rev01.tex:1093`). -/
theorem leftTranslationSemigroup_isLocallyEquicontinuous_coarse :
    ∀ T₀ : ℝ≥0, IsEquicontinuousFamily (E := (boundedContinuousSaks ℝ ℝ).Coarse)
      (Set.Icc (0 : ℝ≥0) T₀)
      (fun t ↦ (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).toLinearMap.comp
        ((leftTranslationSemigroup t.1).toLinearMap.comp
          (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).symm.toLinearMap)) := by
  intro T₀
  rw [isEquicontinuousFamily_iff]
  intro q hq
  obtain ⟨K, hK, C, hqC⟩ := exists_boundedCompactSupSeminorm_ge_of_continuous hq
  let K' : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K ×ˢ Set.Icc (0 : ℝ) (T₀ : ℝ))
  have hK' : IsCompact K' := (hK.prod isCompact_Icc).image (continuous_fst.add continuous_snd)
  refine ⟨C • (boundedCompactSupSeminorm ℝ K' hK').comp
      (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).symm.toLinearMap,
    (continuous_boundedCompactSupSeminorm_coarse hK').const_smul (C : ℝ), fun t y ↦ ?_⟩
  let f : ℝ →ᵇ ℝ := (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).symm y
  have hle : boundedCompactSupSeminorm ℝ K hK (leftTranslationSemigroup t.1 f) ≤
      boundedCompactSupSeminorm ℝ K' hK' f := by
    rw [boundedCompactSupSeminorm_le_iff ℝ hK (apply_nonneg _ _)]
    intro x hx
    exact norm_apply_le_boundedCompactSupSeminorm ℝ hK' f
      ⟨(x, (t.1 : ℝ)), ⟨hx, t.1.coe_nonneg, t.2.2⟩, rfl⟩
  calc q (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology
        (leftTranslationSemigroup t.1 f))
      ≤ (C : ℝ) * boundedCompactSupSeminorm ℝ K hK (leftTranslationSemigroup t.1 f) := hqC _
    _ ≤ (C : ℝ) * boundedCompactSupSeminorm ℝ K' hK' f := mul_le_mul_of_nonneg_left hle C.coe_nonneg

/-- The left translation semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` is NOT quasi-`τ_co`-equicontinuous
(`rem:bi_dissip_not_reasonable`, `lumer_phillips-rev01.tex:1093–1095`). -/
theorem leftTranslationSemigroup_not_isQuasiEquicontinuous_coarse :
    ¬ ∃ α : ℝ, IsEquicontinuousFamily (E := (boundedContinuousSaks ℝ ℝ).Coarse) ℝ≥0
      (fun t ↦ Real.exp (-α * (t : ℝ)) •
        ((toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).toLinearMap.comp
          ((leftTranslationSemigroup t).toLinearMap.comp
            (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).symm.toLinearMap))) := by
  rintro ⟨α, hα⟩
  let q0 : Seminorm ℝ (boundedContinuousSaks ℝ ℝ).Coarse :=
    (boundedCompactSupSeminorm ℝ ({0} : Set ℝ) isCompact_singleton).comp
      (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology).symm.toLinearMap
  have hq0 : Continuous q0 := continuous_boundedCompactSupSeminorm_coarse isCompact_singleton
  obtain ⟨p, hp, hbd⟩ := (isEquicontinuousFamily_iff _ _).mp hα q0 hq0
  obtain ⟨K, hK, C, hpC⟩ := exists_boundedCompactSupSeminorm_ge_of_continuous hp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let t₀ : ℝ≥0 := ⟨max 1 (R + 2), by positivity⟩
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (1 - |x - (t₀ : ℝ)|),
      continuous_const.max (continuous_const.sub (continuous_abs.comp
        (continuous_id.sub continuous_const)))⟩ 1
    fun x y ↦ by
      change dist (max 0 (1 - |x - (t₀ : ℝ)|)) (max 0 (1 - |y - (t₀ : ℝ)|)) ≤ 1
      rw [Real.dist_eq]
      have h01 (z : ℝ) : 0 ≤ max 0 (1 - |z - (t₀ : ℝ)|) ∧ max 0 (1 - |z - (t₀ : ℝ)|) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (z - (t₀ : ℝ))])⟩
      exact abs_sub_le_iff.mpr ⟨by linarith [(h01 x).2, (h01 y).1],
        by linarith [(h01 y).2, (h01 x).1]⟩
  have hK_zero : boundedCompactSupSeminorm ℝ K hK f = 0 := by
    refine le_antisymm ((boundedCompactSupSeminorm_le_iff ℝ hK le_rfl).mpr fun x hx ↦ ?_)
      (apply_nonneg _ _)
    have hxR : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    have hgt : 1 ≤ |x - (t₀ : ℝ)| := by
      have h1 : R + 2 ≤ (t₀ : ℝ) := le_max_right 1 (R + 2)
      have h2 : x ≤ R := (le_abs_self x).trans hxR
      rw [abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith)
    change |max 0 (1 - |x - (t₀ : ℝ)|)| ≤ 0
    rw [max_eq_left (by linarith), abs_zero]
  have hineq := hbd t₀ (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology f)
  have hrhs : p (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology f) = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    calc p (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology f)
        ≤ (C : ℝ) * boundedCompactSupSeminorm ℝ K hK f := hpC f
      _ = 0 := by rw [hK_zero, mul_zero]
  have hlhs : Real.exp (-α * (t₀ : ℝ)) ≤
      q0 (Real.exp (-α * (t₀ : ℝ)) •
        toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).coarseTopology
          (leftTranslationSemigroup t₀ f)) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : (1 : ℝ) ≤ boundedCompactSupSeminorm ℝ ({0} : Set ℝ) isCompact_singleton
        (leftTranslationSemigroup t₀ f) := by
      have hpt := norm_apply_le_boundedCompactSupSeminorm ℝ isCompact_singleton
        (leftTranslationSemigroup t₀ f) (Set.mem_singleton (0 : ℝ))
      have hval : leftTranslationSemigroup t₀ f 0 = 1 := by
        rw [leftTranslationSemigroup_apply, zero_add]
        change max 0 (1 - |(t₀ : ℝ) - (t₀ : ℝ)|) = 1
        simp
      rw [hval, Real.norm_eq_abs, abs_one] at hpt
      exact hpt
    simpa [q0, mul_one] using mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hpos : (0 : ℝ) < Real.exp (-α * (t₀ : ℝ)) := Real.exp_pos _
  linarith [hlhs.trans hineq, hrhs]

/-- **Remark 3.25 (left translation)**: for every rescaling `α ∈ ℝ`, the generator of the rescaled
left translation semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` is NOT bi-dissipative. -/
theorem leftTranslationSemigroup_rescale_generator_not_isBiDissipative (α : ℝ) :
    ¬ IsBiDissipative (boundedContinuousSaks ℝ ℝ)
        (leftTranslationSemigroup.rescale α).generator := by
  have _ : CompleteSpace (boundedContinuousSaks ℝ ℝ).Mixed :=
    completeSpace_boundedContinuousSaks_mixed ℝ ℝ
  have _ : IsSeqComplete (boundedContinuousSaks ℝ ℝ).Mixed := inferInstance
  intro hbd
  exact leftTranslationSemigroup_not_isQuasiEquicontinuous_coarse
    (isQuasiEquicontinuous_coarse_of_rescale_biDissipative (boundedContinuousSaks ℝ ℝ)
      leftTranslationSemigroup hbd)

/-- **Remark 3.25 (left translation)**: the left translation semigroup on
`(C_b(ℝ), ‖·‖_∞, τ_co)` IS quasi-`β₀`-equicontinuous and admits a rescaling `α ∈ ℝ` whose
generator is `Γ_{β₀}`-dissipative for a directed system `Γ_{β₀}` generating `β₀`. -/
theorem leftTranslationSemigroup_exists_rescale_mixed_dissipative :
    let S := boundedContinuousSaks ℝ ℝ
    ∃ α : ℝ,
      IsEquicontinuousFamily (E := S.Mixed) ℝ≥0
        (fun t ↦ (toWithLinTop ℝ S.mixedTopology).toLinearMap.comp
          (((leftTranslationSemigroup.rescale α) t).toLinearMap.comp
            (toWithLinTop ℝ S.mixedTopology).symm.toLinearMap)) ∧
      ∃ Γ : Set (Seminorm ℝ (ℝ →ᵇ ℝ)),
        IsSeminormSystem ℝ S.mixedTopology Γ ∧
        (leftTranslationSemigroup.rescale α).generator.IsSeminormDissipative Γ := by
  have _ : CompleteSpace (boundedContinuousSaks ℝ ℝ).Mixed :=
    completeSpace_boundedContinuousSaks_mixed ℝ ℝ
  have _ : IsCSequential (boundedContinuousSaks ℝ ℝ).Mixed :=
    isCSequential_boundedContinuousSaks_mixed_of_polish ℝ ℝ
  obtain ⟨α, hequi, Γ, hΓ, hdiss⟩ :=
    exists_rescale_mixed_equicontinuous_and_seminormDissipative
      (boundedContinuousSaks ℝ ℝ) leftTranslationSemigroup
  refine ⟨α, ?_, Γ, hΓ, hdiss⟩
  have hfun : (fun t : ℝ≥0 ↦
      (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).mixedTopology).toLinearMap.comp
        (((leftTranslationSemigroup.rescale α) t).toLinearMap.comp
          (toWithLinTop ℝ (boundedContinuousSaks ℝ ℝ).mixedTopology).symm.toLinearMap)) =
      fun t : ℝ≥0 ↦ ((leftTranslationSemigroup.rescale α).toLCSemigroupMixed t).toLinearMap := by
    ext t y
    simp [BiContinuousSemigroup.toLCSemigroupMixed_apply]
  rw [hfun]
  exact hequi

end LeftTranslation

/-! ### 3. Remark 3.25: The Gauss--Weierstrass Semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` -/

section GaussWeierstrass

/-- The `d`-dimensional centered Gaussian measure with covariance `2 t I_d` (Dirac at `0` for
`t = 0`), constructed as the product of `d` copies of `ProbabilityTheory.gaussianReal 0 (2 * t)`. -/
noncomputable def gaussMeasure (d : ℕ) (t : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (2 * t)

private instance instIsProbabilityMeasureGaussMeasure (d : ℕ) (t : ℝ≥0) :
    IsProbabilityMeasure (gaussMeasure d t) := by
  unfold gaussMeasure
  infer_instance

private lemma gaussMeasure_zero (d : ℕ) :
    gaussMeasure d 0 = Measure.dirac (0 : Fin d → ℝ) := by
  unfold gaussMeasure
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [mul_zero, ProbabilityTheory.gaussianReal_zero_var]
  by_cases h : (0 : Fin d → ℝ) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi : (0 : ℝ) ∈ s i := h i trivial
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem hi, Pi.one_apply]
  · rw [Set.indicator_of_notMem h]
    rw [Set.mem_univ_pi] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : (0 : ℝ) ∉ s i := hi
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi'])).symm

private lemma gaussMeasure_eq_map_sqrt (d : ℕ) (t : ℝ≥0) :
    gaussMeasure d t = (gaussMeasure d 1).map (fun z : Fin d → ℝ ↦ Real.sqrt (t : ℝ) • z) := by
  unfold gaussMeasure
  have hpi := (Measure.pi_map_pi (μ := fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (2 * 1))
    (f := fun _ : Fin d ↦ fun r : ℝ ↦ Real.sqrt (t : ℝ) * r)
    (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)).symm
  have hmap : (fun x : Fin d → ℝ ↦ fun i : Fin d ↦ Real.sqrt (t : ℝ) * x i) =
      (fun z : Fin d → ℝ ↦ Real.sqrt (t : ℝ) • z) := by
    ext z i; rfl
  rw [hmap] at hpi
  rw [← hpi]
  congr 1
  funext _
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [Real.sq_sqrt t.coe_nonneg, mul_comm]

private lemma gaussMeasure_conv (d : ℕ) (t s : ℝ≥0) :
    ((gaussMeasure d t).prod (gaussMeasure d s)).map
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) = gaussMeasure d (t + s) := by
  symm
  unfold gaussMeasure
  refine Measure.pi_eq fun S hS ↦ ?_
  have hadd : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  rw [Measure.map_apply hadd (MeasurableSet.univ_pi hS)]
  rw [Measure.prod_apply ((MeasurableSet.univ_pi hS).preimage hadd)]
  have hsec (x : Fin d → ℝ) :
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (2 * s))
        (Prod.mk x ⁻¹' ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi S)) =
      ∏ i : Fin d, ProbabilityTheory.gaussianReal 0 (2 * s) {r : ℝ | x i + r ∈ S i} := by
    have hpre : Prod.mk x ⁻¹'
        ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi S) =
        Set.univ.pi fun i : Fin d ↦ {r : ℝ | x i + r ∈ S i} := by
      ext y; simp
    rw [hpre, Measure.pi_pi]
  simp_rw [hsec]
  have hadd1 : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hmeas (i : Fin d) :
      Measurable fun r : ℝ ↦ ProbabilityTheory.gaussianReal 0 (2 * s) {y : ℝ | r + y ∈ S i} := by
    have heq : (fun r : ℝ ↦ ProbabilityTheory.gaussianReal 0 (2 * s) {y : ℝ | r + y ∈ S i}) =
        fun r : ℝ ↦ ProbabilityTheory.gaussianReal 0 (2 * s)
          (Prod.mk r ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S i)) := rfl
    rw [heq]
    exact measurable_measure_prodMk_left ((hS i).preimage hadd1)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconv : ProbabilityTheory.gaussianReal 0 (2 * (t + s)) =
      ProbabilityTheory.gaussianReal 0 (2 * t) ∗ ProbabilityTheory.gaussianReal 0 (2 * s) := by
    rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero, mul_add]
  rw [hconv, Measure.conv, Measure.map_apply hadd1 (hS i),
    Measure.prod_apply ((hS i).preimage hadd1)]
  rfl

/-- The Gauss--Weierstrass operator `(T_G(t) f)(x) = ∫ y, f(x + y) dγ_t(y)` on
`C_b(Fin d → ℝ, ℝ)`. -/
noncomputable def gaussWeierstrassOp (d : ℕ) (t : ℝ≥0) :
    ((Fin d → ℝ) →ᵇ ℝ) →L[ℝ] ((Fin d → ℝ) →ᵇ ℝ) := by
  have hint (f : (Fin d → ℝ) →ᵇ ℝ) (x : Fin d → ℝ) :
      Integrable (fun y : Fin d → ℝ ↦ f (x + y)) (gaussMeasure d t) :=
    Integrable.of_bound
      (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun y ↦ f.norm_coe_le_norm (x + y))
  have hcont (f : (Fin d → ℝ) →ᵇ ℝ) :
      Continuous (fun x : Fin d → ℝ ↦ ∫ y, f (x + y) ∂(gaussMeasure d t)) :=
    continuous_of_dominated
      (fun x ↦ (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ f.norm_coe_le_norm (x + y))
      (integrable_const ‖f‖)
      (Eventually.of_forall fun y ↦ f.continuous.comp (continuous_id.add continuous_const))
  have hbd (f : (Fin d → ℝ) →ᵇ ℝ) (x : Fin d → ℝ) :
      ‖∫ y, f (x + y) ∂(gaussMeasure d t)‖ ≤ ‖f‖ := by
    calc ‖∫ y, f (x + y) ∂(gaussMeasure d t)‖
        ≤ ∫ y, ‖f (x + y)‖ ∂(gaussMeasure d t) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖f‖ ∂(gaussMeasure d t) :=
          integral_mono (hint f x).norm (integrable_const ‖f‖) fun y ↦ f.norm_coe_le_norm _
      _ = ‖f‖ := by simp
  exact LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ ∫ y, f (x + y) ∂(gaussMeasure d t), hcont f⟩ (2 * ‖f‖)
          fun x₁ x₂ ↦ by
            change dist (∫ y, f (x₁ + y) ∂(gaussMeasure d t))
              (∫ y, f (x₂ + y) ∂(gaussMeasure d t)) ≤ 2 * ‖f‖
            rw [dist_eq_norm]
            calc ‖(∫ y, f (x₁ + y) ∂(gaussMeasure d t)) - ∫ y, f (x₂ + y) ∂(gaussMeasure d t)‖
                ≤ ‖∫ y, f (x₁ + y) ∂(gaussMeasure d t)‖ +
                  ‖∫ y, f (x₂ + y) ∂(gaussMeasure d t)‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbd f x₁) (hbd f x₂)
              _ = 2 * ‖f‖ := by ring
      map_add' := fun f g ↦ by
        ext x
        change (∫ y, (f (x + y) + g (x + y)) ∂(gaussMeasure d t)) = _
        exact integral_add (hint f x) (hint g x)
      map_smul' := fun c f ↦ by
        ext x
        change (∫ y, c * f (x + y) ∂(gaussMeasure d t)) = c * ∫ y, f (x + y) ∂(gaussMeasure d t)
        exact integral_const_mul c _ }
    1 (fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (hbd f))

@[simp]
theorem gaussWeierstrassOp_apply (d : ℕ) (t : ℝ≥0) (f : (Fin d → ℝ) →ᵇ ℝ) (x : Fin d → ℝ) :
    gaussWeierstrassOp d t f x = ∫ y, f (x + y) ∂(gaussMeasure d t) := by
  dsimp only [gaussWeierstrassOp]
  rfl

private lemma gaussWeierstrassOp_apply_sqrt (d : ℕ) (t : ℝ≥0) (f : (Fin d → ℝ) →ᵇ ℝ)
    (x : Fin d → ℝ) :
    gaussWeierstrassOp d t f x =
      ∫ z, f (x + Real.sqrt (t : ℝ) • z) ∂(gaussMeasure d 1) := by
  rw [gaussWeierstrassOp_apply, gaussMeasure_eq_map_sqrt d t]
  have hsmul : Measurable (fun z : Fin d → ℝ ↦ Real.sqrt (t : ℝ) • z) :=
    (continuous_const_smul (Real.sqrt (t : ℝ))).measurable
  have hfm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ f (x + y))
      ((gaussMeasure d 1).map (fun z : Fin d → ℝ ↦ Real.sqrt (t : ℝ) • z)) :=
    (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  exact integral_map hsmul.aemeasurable hfm

private lemma exists_radius_gaussMeasure_tail_lt (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} < η := by
  have hanti : Antitone (fun n : ℕ ↦ {z : Fin d → ℝ | (n : ℝ) + 1 < ‖z‖}) := by
    intro m n hmn z hz
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact hmn'.trans_lt hz
  have hinter : (⋂ n : ℕ, {z : Fin d → ℝ | (n : ℝ) + 1 < ‖z‖}) = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by linarith⟩
  have hmeas (n : ℕ) : NullMeasurableSet {z : Fin d → ℝ | (n : ℝ) + 1 < ‖z‖} (gaussMeasure d 1) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet
  have htend : Tendsto (fun n : ℕ ↦ (gaussMeasure d 1) {z : Fin d → ℝ | (n : ℝ) + 1 < ‖z‖})
      atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter, measure_empty] at h
  have htend_real :
      Tendsto (fun n : ℕ ↦ (gaussMeasure d 1).real {z : Fin d → ℝ | (n : ℝ) + 1 < ‖z‖})
        atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp htend
    exact h.congr fun _ ↦ rfl
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_real η hη)
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  exact hlt

/-- The **Gauss--Weierstrass semigroup** on `(C_b(ℝ^d), ‖·‖_∞, τ_co)`
(`rem:bi_dissip_not_reasonable`, `lumer_phillips-rev01.tex:1082–1089`). -/
noncomputable def gaussWeierstrassSemigroup (d : ℕ) :
    BiContinuousSemigroup (boundedContinuousSaks ℝ (Fin d → ℝ)) where
  toFun := gaussWeierstrassOp d
  map_zero' := by
    ext f x
    simp only [gaussWeierstrassOp_apply, ContinuousLinearMap.id_apply, gaussMeasure_zero,
      integral_dirac, add_zero]
  map_add' := fun t s ↦ by
    ext f x
    simp only [ContinuousLinearMap.comp_apply, gaussWeierstrassOp_apply]
    rw [← gaussMeasure_conv d t s]
    have hadd : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hfm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ f (x + y))
        (((gaussMeasure d t).prod (gaussMeasure d s)).map
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2)) :=
      (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    rw [integral_map hadd.aemeasurable hfm]
    have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f (x + (p.1 + p.2)))
        ((gaussMeasure d t).prod (gaussMeasure d s)) :=
      Integrable.of_bound
        (f.continuous.comp
          (continuous_const.add (continuous_fst.add continuous_snd))).aestronglyMeasurable
        ‖f‖ (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [add_assoc]
  exp_bounded' := ⟨1, 0, le_rfl, fun t ↦ by
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
      rw [gaussWeierstrassOp_apply]
      calc ‖∫ y, f (x + y) ∂(gaussMeasure d t)‖
          ≤ ∫ y, ‖f (x + y)‖ ∂(gaussMeasure d t) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂(gaussMeasure d t) :=
            integral_mono
              (Integrable.of_bound
                (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
                ‖f‖ (Eventually.of_forall fun y ↦ f.norm_coe_le_norm _)).norm
              (integrable_const ‖f‖) fun y ↦ f.norm_coe_le_norm _
        _ = ‖f‖ := by simp⟩
  coarse_strongly_continuous' := fun f ↦ by
    have hws :=
      (isNormingSeminormSystem_compactOpenSeminorms ℝ (Fin d → ℝ)).isSeminormSystem.withSeminorms
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    change Tendsto
      (fun t : ℝ≥0 ↦ toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology
        (gaussWeierstrassOp d t f))
      (𝓝 t₀)
      (𝓝 (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology
        (gaussWeierstrassOp d t₀ f)))
    rw [boundedContinuousSaks_coarseTopology, hws.tendsto_nhds _ _]
    rintro ⟨p, hp⟩ ε hε
    obtain ⟨K, hK, rfl⟩ := (mem_compactOpenSeminorms_iff ℝ).mp hp
    have hη_pos : 0 < ε / (4 * (‖f‖ + 1)) := by positivity
    obtain ⟨R, hR_pos, hR_tail⟩ := exists_radius_gaussMeasure_tail_lt d hη_pos
    let M_t : ℝ := Real.sqrt ((t₀ : ℝ) + 1)
    let K' : Set (Fin d → ℝ) := (fun p : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) ↦ p.1 + p.2.1 • p.2.2) ''
      (K ×ˢ (Set.Icc (0 : ℝ) M_t ×ˢ Metric.closedBall (0 : Fin d → ℝ) R))
    have hK' : IsCompact K' :=
      (hK.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))).image
        (continuous_fst.add ((continuous_fst.comp continuous_snd).smul
          (continuous_snd.comp continuous_snd)))
    have huc := hK'.uniformContinuousOn_of_continuous f.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    have hsqrt_cont : Continuous (fun t : ℝ≥0 ↦ Real.sqrt (t : ℝ)) :=
      Real.continuous_sqrt.comp continuous_subtype_val
    have hnhds1 : {t : ℝ≥0 | |Real.sqrt (t : ℝ) - Real.sqrt (t₀ : ℝ)| < δ / R} ∈ 𝓝 t₀ :=
      (hsqrt_cont.continuousAt.sub continuousAt_const).abs
        (Iio_mem_nhds (by simpa [sub_self] using div_pos hδ hR_pos))
    have hnhds2 : {t : ℝ≥0 | (t : ℝ) < (t₀ : ℝ) + 1} ∈ 𝓝 t₀ :=
      continuous_subtype_val.continuousAt (Iio_mem_nhds (lt_add_one _))
    filter_upwards [Filter.inter_mem hnhds1 hnhds2] with t ⟨ht1, ht2⟩
    change boundedCompactSupSeminorm ℝ K hK
      (gaussWeierstrassOp d t f - gaussWeierstrassOp d t₀ f) < ε
    have hle : boundedCompactSupSeminorm ℝ K hK
        (gaussWeierstrassOp d t f - gaussWeierstrassOp d t₀ f) ≤
        ε / 2 + 2 * ‖f‖ * (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} := by
      rw [boundedCompactSupSeminorm_le_iff ℝ hK (by positivity)]
      intro x hx
      change ‖gaussWeierstrassOp d t f x - gaussWeierstrassOp d t₀ f x‖ ≤ _
      rw [gaussWeierstrassOp_apply_sqrt, gaussWeierstrassOp_apply_sqrt]
      have hcont1 : Continuous fun z : Fin d → ℝ ↦ f (x + Real.sqrt (t : ℝ) • z) :=
        f.continuous.comp (continuous_const.add (continuous_const_smul (Real.sqrt (t : ℝ))))
      have hcont2 : Continuous fun z : Fin d → ℝ ↦ f (x + Real.sqrt (t₀ : ℝ) • z) :=
        f.continuous.comp (continuous_const.add (continuous_const_smul (Real.sqrt (t₀ : ℝ))))
      have hint1 : Integrable (fun z : Fin d → ℝ ↦ f (x + Real.sqrt (t : ℝ) • z))
          (gaussMeasure d 1) :=
        Integrable.of_bound hcont1.aestronglyMeasurable
          ‖f‖ (Eventually.of_forall fun z ↦ f.norm_coe_le_norm _)
      have hint2 : Integrable (fun z : Fin d → ℝ ↦ f (x + Real.sqrt (t₀ : ℝ) • z))
          (gaussMeasure d 1) :=
        Integrable.of_bound hcont2.aestronglyMeasurable
          ‖f‖ (Eventually.of_forall fun z ↦ f.norm_coe_le_norm _)
      rw [← integral_sub hint1 hint2]
      let A : Set (Fin d → ℝ) := {z : Fin d → ℝ | R < ‖z‖}
      have hA_meas : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet
      let g : (Fin d → ℝ) → ℝ := fun z ↦
        ‖f (x + Real.sqrt (t : ℝ) • z) - f (x + Real.sqrt (t₀ : ℝ) • z)‖
      have hg_int : Integrable g (gaussMeasure d 1) := (hint1.sub hint2).norm
      have hdom : ∀ z : Fin d → ℝ, g z ≤ ε / 2 + A.indicator (fun _ ↦ 2 * ‖f‖) z := by
        intro z
        by_cases hz : z ∈ A
        · rw [Set.indicator_of_mem hz]
          have h2 : g z ≤ 2 * ‖f‖ :=
            (norm_sub_le _ _).trans (by
              linarith [f.norm_coe_le_norm (x + Real.sqrt (t : ℝ) • z),
                f.norm_coe_le_norm (x + Real.sqrt (t₀ : ℝ) • z)])
          linarith
        · rw [Set.indicator_of_notMem hz, add_zero]
          have hzR : ‖z‖ ≤ R := not_lt.mp hz
          have h1 : x + Real.sqrt (t : ℝ) • z ∈ K' :=
            ⟨(x, (Real.sqrt (t : ℝ), z)), ⟨hx, ⟨Real.sqrt_nonneg _,
              Real.sqrt_le_sqrt ht2.le⟩, by simpa [Metric.mem_closedBall] using hzR⟩, rfl⟩
          have h2 : x + Real.sqrt (t₀ : ℝ) • z ∈ K' :=
            ⟨(x, (Real.sqrt (t₀ : ℝ), z)), ⟨hx, ⟨Real.sqrt_nonneg _,
              Real.sqrt_le_sqrt (le_of_lt (lt_add_one _))⟩,
              by simpa [Metric.mem_closedBall] using hzR⟩, rfl⟩
          have hdist : dist (x + Real.sqrt (t : ℝ) • z) (x + Real.sqrt (t₀ : ℝ) • z) < δ := by
            rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
            calc |Real.sqrt (t : ℝ) - Real.sqrt (t₀ : ℝ)| * ‖z‖
                ≤ |Real.sqrt (t : ℝ) - Real.sqrt (t₀ : ℝ)| * R :=
                  mul_le_mul_of_nonneg_left hzR (abs_nonneg _)
              _ < (δ / R) * R := mul_lt_mul_of_pos_right ht1 hR_pos
              _ = δ := div_mul_cancel₀ δ hR_pos.ne'
          exact le_of_lt (by simpa [Real.dist_eq, g] using hδ_uc _ h1 _ h2 hdist)
      calc ‖∫ z, (f (x + Real.sqrt (t : ℝ) • z) - f (x + Real.sqrt (t₀ : ℝ) • z))
              ∂(gaussMeasure d 1)‖
          ≤ ∫ z, g z ∂(gaussMeasure d 1) := norm_integral_le_integral_norm _
        _ ≤ ∫ z, (ε / 2 + A.indicator (fun _ ↦ 2 * ‖f‖) z) ∂(gaussMeasure d 1) :=
            integral_mono hg_int
              ((integrable_const (ε / 2)).add ((integrable_const (2 * ‖f‖)).indicator hA_meas)) hdom
        _ = (∫ _, ε / 2 ∂(gaussMeasure d 1)) +
            ∫ z, A.indicator (fun _ ↦ 2 * ‖f‖) z ∂(gaussMeasure d 1) :=
            integral_add (integrable_const _) ((integrable_const _).indicator hA_meas)
        _ = ε / 2 + 2 * ‖f‖ * (gaussMeasure d 1).real A := by
            rw [integral_const, probReal_univ, one_smul, integral_indicator hA_meas,
              setIntegral_const, smul_eq_mul, mul_comm]
    have htail_lt : 2 * ‖f‖ * (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} < ε / 2 := by
      have h1 : 2 * ‖f‖ * (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} ≤
          2 * (‖f‖ + 1) * (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} :=
        mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      have h2 : 2 * (‖f‖ + 1) * (gaussMeasure d 1).real {z : Fin d → ℝ | R < ‖z‖} <
          2 * (‖f‖ + 1) * (ε / (4 * (‖f‖ + 1))) :=
        mul_lt_mul_of_pos_left hR_tail (by positivity)
      have h3 : 2 * (‖f‖ + 1) * (ε / (4 * (‖f‖ + 1))) = ε / 2 := by
        have hne : ‖f‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    linarith
  locally_bi_equicontinuous' := fun T₀ u x hu_bdd hu ↦ by
    have hws :=
      (isNormingSeminormSystem_compactOpenSeminorms ℝ (Fin d → ℝ)).isSeminormSystem.withSeminorms
    obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hu_bdd
    let M : ℝ := max 0 M₀ + ‖x‖
    have hM_nn : 0 ≤ M := by positivity
    have huM (n : ℕ) : ‖u n - x‖ ≤ M := by
      have h1 := hM₀ (mem_range_self n)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact (norm_sub_le _ _).trans (add_le_add (h1.trans (le_max_right 0 M₀)) le_rfl)
    rw [tendstoUniformlyOn_iff_tendsto, tendsto_prod_iff]
    intro U hU
    rw [uniformity_eq_comap_neg_add_nhds_zero] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hV' : V ∈ @nhds (WithLinTop (compactOpenTopology ℝ (Fin d → ℝ)))
        (WithLinTop.instTopologicalSpace (compactOpenTopology ℝ (Fin d → ℝ))) 0 := by
      rw [WithLinTop.toTopologicalSpace_uniformSpace, boundedContinuousSaks_coarseTopology] at hV
      exact hV
    obtain ⟨s, ε, hε, hsV⟩ := (hws.mem_nhds_iff 0 V).mp hV'
    have hmem_K (p : compactOpenSeminorms ℝ (Fin d → ℝ)) :
        ∃ K : Set (Fin d → ℝ), ∃ hK : IsCompact K, boundedCompactSupSeminorm ℝ K hK = p.1 :=
      (mem_compactOpenSeminorms_iff ℝ).mp p.2
    let K_all : Set (Fin d → ℝ) := ⋃ p ∈ s, Classical.choose (hmem_K p)
    have hK_all : IsCompact K_all := s.isCompact_biUnion fun p _ ↦
      Classical.choose (Classical.choose_spec (hmem_K p))
    have hη_pos : 0 < ε / (2 * (M + 1)) := by positivity
    obtain ⟨R, _, hR_tail⟩ := exists_radius_gaussMeasure_tail_lt d hη_pos
    let K' : Set (Fin d → ℝ) := (fun p : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) ↦ p.1 + p.2.1 • p.2.2) ''
      (K_all ×ˢ (Set.Icc (0 : ℝ) (Real.sqrt (T₀ : ℝ)) ×ˢ Metric.closedBall (0 : Fin d → ℝ) R))
    have hK' : IsCompact K' :=
      (hK_all.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))).image
        (continuous_fst.add ((continuous_fst.comp continuous_snd).smul
          (continuous_snd.comp continuous_snd)))
    have hu_co : Tendsto (fun n ↦ toWithLinTop ℝ (compactOpenTopology ℝ (Fin d → ℝ)) (u n))
        atTop (𝓝 (toWithLinTop ℝ (compactOpenTopology ℝ (Fin d → ℝ)) x)) := by
      rw [boundedContinuousSaks_coarseTopology] at hu
      exact hu
    have hu_K' := (hws.tendsto_nhds _ _).mp hu_co
      ⟨boundedCompactSupSeminorm ℝ K' hK', (mem_compactOpenSeminorms_iff ℝ).mpr ⟨K', hK', rfl⟩⟩
      (ε / 2) (half_pos hε)
    refine ⟨{n : ℕ | boundedCompactSupSeminorm ℝ K' hK' (u n - x) < ε / 2}, hu_K',
      Set.Icc (0 : ℝ≥0) T₀, mem_principal_self _, fun n t hn ht ↦ ?_⟩
    refine hVU (hsV ?_)
    rw [boundedContinuousSaks_coarseTopology]
    change -(0 : WithLinTop (compactOpenTopology ℝ (Fin d → ℝ))) +
      toWithLinTop ℝ (compactOpenTopology ℝ (Fin d → ℝ)) (gaussWeierstrassOp d t (u n - x)) ∈ _
    rw [neg_zero, zero_add, Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun p hp ↦ ?_
    change p.1 (gaussWeierstrassOp d t (u n - x)) < ε
    have hp_eq : boundedCompactSupSeminorm ℝ (Classical.choose (hmem_K p))
        (Classical.choose (Classical.choose_spec (hmem_K p))) = p.1 :=
      Classical.choose_spec (Classical.choose_spec (hmem_K p))
    rw [← hp_eq]
    let A : Set (Fin d → ℝ) := {z : Fin d → ℝ | R < ‖z‖}
    have hA_meas : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hle : boundedCompactSupSeminorm ℝ (Classical.choose (hmem_K p))
        (Classical.choose (Classical.choose_spec (hmem_K p)))
        (gaussWeierstrassOp d t (u n - x)) ≤
        ε / 2 + M * (gaussMeasure d 1).real A := by
      rw [boundedCompactSupSeminorm_le_iff ℝ _ (by positivity)]
      intro y hy
      rw [gaussWeierstrassOp_apply_sqrt]
      have hcont : Continuous fun z : Fin d → ℝ ↦ (u n - x) (y + Real.sqrt (t : ℝ) • z) :=
        (u n - x).continuous.comp (continuous_const.add (continuous_const_smul (Real.sqrt (t : ℝ))))
      have hint : Integrable (fun z : Fin d → ℝ ↦ (u n - x) (y + Real.sqrt (t : ℝ) • z))
          (gaussMeasure d 1) :=
        Integrable.of_bound hcont.aestronglyMeasurable
          ‖u n - x‖ (Eventually.of_forall fun z ↦ (u n - x).norm_coe_le_norm _)
      have hdom : ∀ z : Fin d → ℝ,
          ‖(u n - x) (y + Real.sqrt (t : ℝ) • z)‖ ≤ ε / 2 + A.indicator (fun _ ↦ M) z := by
        intro z
        by_cases hz : z ∈ A
        · rw [Set.indicator_of_mem hz]
          linarith [((u n - x).norm_coe_le_norm (y + Real.sqrt (t : ℝ) • z)).trans (huM n)]
        · rw [Set.indicator_of_notMem hz, add_zero]
          have hzR : ‖z‖ ≤ R := not_lt.mp hz
          have hy' : y + Real.sqrt (t : ℝ) • z ∈ K' :=
            ⟨(y, (Real.sqrt (t : ℝ), z)),
              ⟨Set.mem_biUnion hp hy, ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ht.2⟩,
                by simpa [Metric.mem_closedBall] using hzR⟩, rfl⟩
          exact (norm_apply_le_boundedCompactSupSeminorm ℝ hK' (u n - x) hy').trans
            (le_of_lt (by simpa using hn))
      calc ‖∫ z, (u n - x) (y + Real.sqrt (t : ℝ) • z) ∂(gaussMeasure d 1)‖
          ≤ ∫ z, ‖(u n - x) (y + Real.sqrt (t : ℝ) • z)‖ ∂(gaussMeasure d 1) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z, (ε / 2 + A.indicator (fun _ ↦ M) z) ∂(gaussMeasure d 1) :=
            integral_mono hint.norm
              ((integrable_const (ε / 2)).add ((integrable_const M).indicator hA_meas)) hdom
        _ = (∫ _, ε / 2 ∂(gaussMeasure d 1)) +
            ∫ z, A.indicator (fun _ ↦ M) z ∂(gaussMeasure d 1) :=
            integral_add (integrable_const _) ((integrable_const _).indicator hA_meas)
        _ = ε / 2 + M * (gaussMeasure d 1).real A := by
            rw [integral_const, probReal_univ, one_smul, integral_indicator hA_meas,
              setIntegral_const, smul_eq_mul, mul_comm]
    have htail_lt : M * (gaussMeasure d 1).real A < ε / 2 := by
      have h1 : M * (gaussMeasure d 1).real A ≤ (M + 1) * (gaussMeasure d 1).real A :=
        mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      have h2 : (M + 1) * (gaussMeasure d 1).real A < (M + 1) * (ε / (2 * (M + 1))) :=
        mul_lt_mul_of_pos_left hR_tail (by positivity)
      have h3 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
        have hne : M + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith

@[simp]
theorem gaussWeierstrassSemigroup_apply (d : ℕ) (t : ℝ≥0) (f : (Fin d → ℝ) →ᵇ ℝ)
    (x : Fin d → ℝ) :
    gaussWeierstrassSemigroup d t f x = ∫ y, f (x + y) ∂(gaussMeasure d t) := by
  dsimp only [gaussWeierstrassSemigroup]
  exact gaussWeierstrassOp_apply d t f x

theorem gaussWeierstrassSemigroup_isContraction (d : ℕ) :
    (gaussWeierstrassSemigroup d).IsContraction := by
  rw [BiContinuousSemigroup.isContraction_iff]
  intro t
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
  rw [gaussWeierstrassSemigroup_apply]
  calc ‖∫ y, f (x + y) ∂(gaussMeasure d t)‖
      ≤ ∫ y, ‖f (x + y)‖ ∂(gaussMeasure d t) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖f‖ ∂(gaussMeasure d t) :=
        integral_mono
          (Integrable.of_bound
            (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
            ‖f‖ (Eventually.of_forall fun y ↦ f.norm_coe_le_norm _)).norm
          (integrable_const ‖f‖) fun y ↦ f.norm_coe_le_norm _
    _ = ‖f‖ := by simp

/-- For `0 < d`, the Gauss--Weierstrass semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` is NOT locally
`τ_co`-equicontinuous (Kühnemund 2003, Example 6(a); `rem:bi_dissip_not_reasonable`,
`lumer_phillips-rev01.tex:1082–1084`). -/
theorem gaussWeierstrassSemigroup_not_isLocallyEquicontinuous_coarse {d : ℕ} (hd : 0 < d) :
    ¬ IsEquicontinuousFamily (E := (boundedContinuousSaks ℝ (Fin d → ℝ)).Coarse)
      (Set.Icc (0 : ℝ≥0) 1)
      (fun t ↦
        (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).toLinearMap.comp
          ((gaussWeierstrassSemigroup d t.1).toLinearMap.comp
            (toWithLinTop ℝ
              (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).symm.toLinearMap)) := by
  intro hequi
  let q0 : Seminorm ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).Coarse :=
    (boundedCompactSupSeminorm ℝ ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) isCompact_singleton).comp
      (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).symm.toLinearMap
  have hq0 : Continuous q0 := continuous_boundedCompactSupSeminorm_coarse isCompact_singleton
  obtain ⟨p, hp, hbd⟩ := (isEquicontinuousFamily_iff _ _).mp hequi q0 hq0
  obtain ⟨K, hK, C, hpC⟩ := exists_boundedCompactSupSeminorm_ge_of_continuous hp
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R : ℝ := max 0 R₀
  let f : (Fin d → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ min 1 (max 0 (‖y‖ - R)),
      continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))⟩ 1
    fun x y ↦ by
      change dist (min 1 (max 0 (‖x‖ - R))) (min 1 (max 0 (‖y‖ - R))) ≤ 1
      rw [Real.dist_eq]
      have h01 (z : Fin d → ℝ) :
          0 ≤ min 1 (max 0 (‖z‖ - R)) ∧ min 1 (max 0 (‖z‖ - R)) ≤ 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      exact abs_sub_le_iff.mpr ⟨by linarith [(h01 x).2, (h01 y).1],
        by linarith [(h01 y).2, (h01 x).1]⟩
  have hK_zero : boundedCompactSupSeminorm ℝ K hK f = 0 := by
    refine le_antisymm ((boundedCompactSupSeminorm_le_iff ℝ hK le_rfl).mpr fun y hy ↦ ?_)
      (apply_nonneg _ _)
    have hyR : ‖y‖ ≤ R := by
      have h1 : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
      exact h1.trans (le_max_right 0 R₀)
    change |min 1 (max 0 (‖y‖ - R))| ≤ 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one, abs_zero]
  have hineq := hbd ⟨1, zero_le_one, le_rfl⟩
    (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology f)
  have hrhs : p (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology f) = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    calc p (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology f)
        ≤ (C : ℝ) * boundedCompactSupSeminorm ℝ K hK f := hpC f
      _ = 0 := by rw [hK_zero, mul_zero]
  have hpos_val : 0 < gaussWeierstrassSemigroup d 1 f 0 := by
    rw [gaussWeierstrassSemigroup_apply]
    simp_rw [zero_add]
    let B : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioi (R + 1)
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hB_pos : 0 < (gaussMeasure d 1).real B := by
      have hmeas_ne : gaussMeasure d 1 B ≠ 0 := by
        unfold gaussMeasure B
        rw [Measure.pi_pi]
        refine Finset.prod_ne_zero_iff.mpr fun _ _ h0 ↦ ?_
        have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioi (R + 1)) := by
          rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
        have hne : (2 * (1 : ℝ≥0)) ≠ 0 := by norm_num
        exact hvol_pos.ne' (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hne h0)
      exact ENNReal.toReal_pos hmeas_ne (measure_ne_top _ _)
    have hint_f : Integrable (fun y : Fin d → ℝ ↦ f y) (gaussMeasure d 1) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)
    have hle_ind : ∀ y : Fin d → ℝ, B.indicator (fun _ ↦ (1 : ℝ)) y ≤ f y := by
      intro y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        have hy0 : R + 1 < y ⟨0, hd⟩ := hy ⟨0, hd⟩ trivial
        have hnorm_ge : R + 1 ≤ ‖y‖ :=
          hy0.le.trans ((le_abs_self _).trans (norm_le_pi_norm y ⟨0, hd⟩))
        change (1 : ℝ) ≤ min 1 (max 0 (‖y‖ - R))
        exact le_min le_rfl (le_max_of_le_right (by linarith))
      · rw [Set.indicator_of_notMem hy]
        change (0 : ℝ) ≤ min 1 (max 0 (‖y‖ - R))
        exact le_min zero_le_one (le_max_left _ _)
    calc 0 < (gaussMeasure d 1).real B := hB_pos
      _ = ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂(gaussMeasure d 1) := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ y, f y ∂(gaussMeasure d 1) :=
          integral_mono ((integrable_const 1).indicator hB_meas) hint_f hle_ind
  have hlhs : gaussWeierstrassSemigroup d 1 f 0 ≤
      q0 (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology
        (gaussWeierstrassSemigroup d 1 f)) := by
    have hpt := norm_apply_le_boundedCompactSupSeminorm ℝ isCompact_singleton
      (gaussWeierstrassSemigroup d 1 f) (Set.mem_singleton (0 : Fin d → ℝ))
    exact (le_abs_self _).trans hpt
  linarith [hlhs.trans hineq, hrhs]

/-- For `0 < d`, the Gauss--Weierstrass semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` is NOT
quasi-`τ_co`-equicontinuous (`rem:bi_dissip_not_reasonable`,
`lumer_phillips-rev01.tex:1081–1084`). -/
theorem gaussWeierstrassSemigroup_not_isQuasiEquicontinuous_coarse {d : ℕ} (hd : 0 < d) :
    ¬ ∃ α : ℝ, IsEquicontinuousFamily (E := (boundedContinuousSaks ℝ (Fin d → ℝ)).Coarse) ℝ≥0
      (fun t ↦ Real.exp (-α * (t : ℝ)) •
        ((toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).toLinearMap.comp
          ((gaussWeierstrassSemigroup d t).toLinearMap.comp
            (toWithLinTop ℝ
              (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).symm.toLinearMap))) := by
  rintro ⟨α, hα⟩
  refine gaussWeierstrassSemigroup_not_isLocallyEquicontinuous_coarse hd ?_
  rw [isEquicontinuousFamily_iff] at hα ⊢
  intro q hq
  obtain ⟨p, hp, hbd⟩ := hα q hq
  let C : ℝ≥0 := ⟨max 1 (Real.exp α), by positivity⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C • p, hp.const_smul (C : ℝ), fun t y ↦ ?_⟩
  have ht_le : (t.1 : ℝ) ≤ 1 := t.2.2
  have hexp_ge : (C : ℝ)⁻¹ ≤ Real.exp (-α * (t.1 : ℝ)) := by
    rw [inv_le_iff_one_le_mul₀ hC_pos, mul_comm]
    have hle : Real.exp (α * (t.1 : ℝ)) ≤ (C : ℝ) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right 1 _)
      · push Not at hα0
        have hnonpos : α * (t.1 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0.le t.1.coe_nonneg
        exact (Real.exp_le_one_iff.mpr hnonpos).trans (le_max_left 1 _)
    have h1 : Real.exp (α * (t.1 : ℝ)) * Real.exp (-α * (t.1 : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc 1 = Real.exp (α * (t.1 : ℝ)) * Real.exp (-α * (t.1 : ℝ)) := h1.symm
      _ ≤ (C : ℝ) * Real.exp (-α * (t.1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hstep := hbd t.1 y
  simp only [LinearMap.smul_apply, map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hC_pos.le
  have hge1 : 1 ≤ (C : ℝ) * Real.exp (-α * (t.1 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hexp_ge hC_pos.le
    rwa [mul_inv_cancel₀ hC_pos.ne'] at this
  have hq_nn : 0 ≤ q (((toWithLinTop ℝ
      (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).toLinearMap.comp
      ((gaussWeierstrassSemigroup d t.1).toLinearMap.comp
        (toWithLinTop ℝ
          (boundedContinuousSaks ℝ (Fin d → ℝ)).coarseTopology).symm.toLinearMap)) y) :=
    apply_nonneg _ _
  calc q _ = 1 * q _ := (one_mul _).symm
    _ ≤ ((C : ℝ) * Real.exp (-α * (t.1 : ℝ))) * q _ := mul_le_mul_of_nonneg_right hge1 hq_nn
    _ = (C : ℝ) * (Real.exp (-α * (t.1 : ℝ)) * q _) := by ring
    _ ≤ (C : ℝ) * p y := hmul

/-- **Remark 3.25 (Gauss--Weierstrass)**: for `0 < d` and every rescaling `α ∈ ℝ`, the generator
of the rescaled Gauss--Weierstrass semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` is NOT bi-dissipative. -/
theorem gaussWeierstrassSemigroup_rescale_generator_not_isBiDissipative {d : ℕ} (hd : 0 < d)
    (α : ℝ) :
    ¬ IsBiDissipative (boundedContinuousSaks ℝ (Fin d → ℝ))
        ((gaussWeierstrassSemigroup d).rescale α).generator := by
  have _ : CompleteSpace (boundedContinuousSaks ℝ (Fin d → ℝ)).Mixed :=
    completeSpace_boundedContinuousSaks_mixed ℝ (Fin d → ℝ)
  have _ : IsSeqComplete (boundedContinuousSaks ℝ (Fin d → ℝ)).Mixed := inferInstance
  intro hbd
  exact gaussWeierstrassSemigroup_not_isQuasiEquicontinuous_coarse hd
    (isQuasiEquicontinuous_coarse_of_rescale_biDissipative
      (boundedContinuousSaks ℝ (Fin d → ℝ)) (gaussWeierstrassSemigroup d) hbd)

/-- **Remark 3.25 (Gauss--Weierstrass)**: the Gauss--Weierstrass semigroup on
`(C_b(ℝ^d), ‖·‖_∞, τ_co)` IS quasi-`β₀`-equicontinuous and admits a rescaling `α ∈ ℝ` whose
generator is `Γ_{β₀}`-dissipative for a directed system `Γ_{β₀}` generating `β₀`. -/
theorem gaussWeierstrassSemigroup_exists_rescale_mixed_dissipative (d : ℕ) :
    let S := boundedContinuousSaks ℝ (Fin d → ℝ)
    ∃ α : ℝ,
      IsEquicontinuousFamily (E := S.Mixed) ℝ≥0
        (fun t ↦ (toWithLinTop ℝ S.mixedTopology).toLinearMap.comp
          ((((gaussWeierstrassSemigroup d).rescale α) t).toLinearMap.comp
            (toWithLinTop ℝ S.mixedTopology).symm.toLinearMap)) ∧
      ∃ Γ : Set (Seminorm ℝ ((Fin d → ℝ) →ᵇ ℝ)),
        IsSeminormSystem ℝ S.mixedTopology Γ ∧
        ((gaussWeierstrassSemigroup d).rescale α).generator.IsSeminormDissipative Γ := by
  have _ : CompleteSpace (boundedContinuousSaks ℝ (Fin d → ℝ)).Mixed :=
    completeSpace_boundedContinuousSaks_mixed ℝ (Fin d → ℝ)
  have _ : IsCSequential (boundedContinuousSaks ℝ (Fin d → ℝ)).Mixed :=
    isCSequential_boundedContinuousSaks_mixed_of_polish ℝ (Fin d → ℝ)
  obtain ⟨α, hequi, Γ, hΓ, hdiss⟩ :=
    exists_rescale_mixed_equicontinuous_and_seminormDissipative
      (boundedContinuousSaks ℝ (Fin d → ℝ)) (gaussWeierstrassSemigroup d)
  refine ⟨α, ?_, Γ, hΓ, hdiss⟩
  have hfun : (fun t : ℝ≥0 ↦
      (toWithLinTop ℝ (boundedContinuousSaks ℝ (Fin d → ℝ)).mixedTopology).toLinearMap.comp
        ((((gaussWeierstrassSemigroup d).rescale α) t).toLinearMap.comp
          (toWithLinTop ℝ
            (boundedContinuousSaks ℝ (Fin d → ℝ)).mixedTopology).symm.toLinearMap)) =
      fun t : ℝ≥0 ↦
        (((gaussWeierstrassSemigroup d).rescale α).toLCSemigroupMixed t).toLinearMap := by
    ext t y
    simp [BiContinuousSemigroup.toLCSemigroupMixed_apply]
  rw [hfun]
  exact hequi

end GaussWeierstrass

end Papers.arxiv_2206_00887
