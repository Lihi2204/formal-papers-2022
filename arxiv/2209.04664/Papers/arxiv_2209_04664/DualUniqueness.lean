module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.OptimalityChar

/-!
# Uniqueness of Dual Solutions over the Target Support (Section 3, Theorem 5)

This module formalizes Theorem 5 (`\label{th:5}`) from Section 3 (`\label{sec:prop-an-optim}`)
of Kramkov and Sîrbu (`arXiv:2209.04664v3`):

- **Dual uniqueness over $\mathrm{supp}(\nu)$ (`unique_dual_solution_on_support`)**:
  If $\mathrm{supp}(\nu)$ is bounded or convex, then for any two optimal maximal
  $S$-monotone sets $G, \widetilde{G} \in \mathfrak{M}(S)$ solving `\eqref{eq:6}`, their
  Fitzpatrick functions coincide on $\mathrm{supp}(\nu)$ ($\psi_{\widetilde{G}}(y) =
  \psi_G(y)$ for all $y \in \mathrm{supp}(\nu)$) and $G \cap \mathrm{supp}(\nu) =
  \widetilde{G} \cap \mathrm{supp}(\nu)$. In particular, if $\mathrm{supp}(\nu)$ is
  convex and there exists an optimal set $G \subseteq \mathrm{supp}(\nu)$, then $G$ is
  the unique optimal set for `\eqref{eq:6}`.

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v3`), Section 3
(`\label{sec:prop-an-optim}`): Theorem 5 (`\label{th:5}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### Uniqueness of Dual Solutions over `supp(ν)` (Theorem 5, `\label{th:5}`) -/

section DualUniqueness

variable {d : ℕ}

/-- For any backward martingale plan $\gamma \in \Gamma(\nu)$, the second-coordinate projection
$F = \mathrm{Prod.snd} '' \mathrm{supp}(\gamma)$ satisfies $F \subseteq
\mathrm{supp}(\nu)$ and $\overline{F} = \mathrm{supp}(\nu)$. -/
private lemma closure_snd_image_support_eq_support
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    Prod.snd '' γ.support ⊆ ν.support ∧
      closure (Prod.snd '' γ.support) = ν.support := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub : Prod.snd '' γ.support ⊆ ν.support := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra hnot
    have hpre_open : IsOpen (Prod.snd ⁻¹' ν.supportᶜ :
        Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      continuous_snd.isOpen_preimage _ ν.isClosed_support.isOpen_compl
    have hnull_pre : γ (Prod.snd ⁻¹' ν.supportᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd ν.isClosed_support.measurableSet.compl,
        hγ.map_snd_eq]
      exact MeasureTheory.Measure.measure_compl_support (μ := ν)
    exact Measure.subset_compl_support_of_isOpen hpre_open hnull_pre hnot hp
  refine ⟨hsub, subset_antisymm (ν.isClosed_support.closure_subset_iff.mpr hsub) ?_⟩
  intro y hy
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hpos_ν : 0 < ν (Metric.ball y δ) := by
    by_contra hle0
    have h0 : ν (Metric.ball y δ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    exact Measure.subset_compl_support_of_isOpen Metric.isOpen_ball h0 (Metric.mem_ball_self hδ) hy
  rw [← hγ.map_snd_eq, Measure.map_apply measurable_snd Metric.isOpen_ball.measurableSet] at hpos_ν
  have hne : ((Prod.snd ⁻¹' Metric.ball y δ) ∩ γ.support).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_compl : γ.support ⊆ (Prod.snd ⁻¹' Metric.ball y δ)ᶜ := by
      intro p hp hmem
      exact Set.eq_empty_iff_forall_notMem.mp hempty p ⟨hmem, hp⟩
    have hnull_ball : γ (Prod.snd ⁻¹' Metric.ball y δ) = 0 :=
      measure_mono_null (Set.subset_compl_comm.mp hsub_compl)
        (MeasureTheory.Measure.measure_compl_support (μ := γ))
    exact (pos_iff_ne_zero.mp hpos_ν) hnull_ball
  obtain ⟨p, hp_ball, hp_supp⟩ := hne
  exact ⟨p.2, ⟨p, hp_supp, rfl⟩, by simpa [dist_comm] using hp_ball⟩

/-- When $\mathrm{supp}(\nu)$ is bounded and $\gamma \in \Gamma(\nu)$, the first marginal
$\mu = \gamma \circ \mathrm{Prod.fst}^{-1}$ is supported in any closed ball containing
$\mathrm{supp}(\nu)$, so $\mathrm{supp}(\gamma)$ is compact and
$\mathrm{Prod.snd} '' \mathrm{supp}(\gamma) = \mathrm{supp}(\nu)$. -/
private lemma snd_image_support_eq_support_of_isBounded
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    (hbd : Bornology.IsBounded ν.support) :
    Prod.snd '' γ.support = ν.support := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μ := γ.map Prod.fst
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hcoupl : TauCeti.IsCoupling γ μ ν := ⟨rfl, hγ.map_snd_eq⟩
  have hmc_meas : ProbabilityTheory.IsMartingaleCouplingMeasure γ μ ν :=
    isMartingaleCouplingMeasure_iff.mpr ⟨hcoupl, hγ.isMartingaleCoupling⟩
  have hγ_disint : μ ⊗ₘ γ.condKernel = γ := hcoupl.compProd_condKernel
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hB_cl : IsClosed B := Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall 0 R
  have hB_comp : IsCompact B := isCompact_closedBall 0 R
  have hν_B : ν Bᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hR)
      (MeasureTheory.Measure.measure_compl_support (μ := ν))
  have hcomp_B : (μ ⊗ₘ γ.condKernel) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ B}ᶜ = 0 := by
    rw [hγ_disint]
    have hpre : (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) ⁻¹' Bᶜ = {p | p.2 ∈ B}ᶜ := rfl
    rw [← hpre, ← Measure.map_apply measurable_snd hB_cl.measurableSet.compl, hγ.map_snd_eq]
    exact hν_B
  have hset_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ B} := measurable_snd hB_cl.measurableSet
  rw [Measure.compProd_apply hset_meas.compl, lintegral_eq_zero_iff'
    (γ.condKernel.measurable_kernel_prodMk_left hset_meas.compl).aemeasurable] at hcomp_B
  have hae_int_y_κ : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (γ.condKernel x) :=
    hmc_meas.integrable_snd.condKernel_ae
  have hae_mean_κ : ∀ᵐ x ∂μ, ∫ y, y ∂(γ.condKernel x) = x :=
    hmc_meas.ae_integral_condKernel_eq
  have hae_x_B : ∀ᵐ x ∂μ, x ∈ B := by
    filter_upwards [hcomp_B, hae_int_y_κ, hae_mean_κ] with x hnull_x hint_x hmean_x
    have hnull_Bc : (γ.condKernel x) Bᶜ = 0 := by
      have hsub : Bᶜ ⊆ Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) | p.2 ∈ B}ᶜ := fun y hy hmem ↦ hy hmem
      exact measure_mono_null hsub hnull_x
    have hsupp_κ : (γ.condKernel x).support ⊆ B := fun y hy ↦ by_contra fun hnot ↦
      Measure.subset_compl_support_of_isOpen hB_cl.isOpen_compl hnull_Bc hnot hy
    have hmom1 : ProbabilityTheory.HasFiniteFirstMoment (γ.condKernel x) :=
      ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hint_x⟩
    have hmem_B := (integral_mem_and_support_subset_intrinsicInteriorSubset
      hB_conv hB_cl hmom1 hsupp_κ).1
    rwa [hmean_x] at hmem_B
  have hμ_supp_B : μ.support ⊆ B := fun x hx ↦ by_contra fun hnot ↦
    Measure.subset_compl_support_of_isOpen hB_cl.isOpen_compl (ae_iff.mp hae_x_B) hnot hx
  have hγ_supp_prod : γ.support ⊆ B ×ˢ ν.support := by
    have hnull_prod : γ (B ×ˢ ν.support)ᶜ = 0 := by
      have hsub : (B ×ˢ ν.support)ᶜ ⊆
          (Prod.fst ⁻¹' Bᶜ) ∪ (Prod.snd ⁻¹' ν.supportᶜ) := by
        rintro ⟨x, y⟩ hmem
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hmem
        rcases hmem with hx | hy
        · exact Or.inl hx
        · exact Or.inr hy
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [← Measure.map_apply measurable_fst hB_cl.measurableSet.compl]
        exact measure_mono_null (Set.compl_subset_compl.mpr hμ_supp_B)
          (MeasureTheory.Measure.measure_compl_support (μ := μ))
      · rw [← Measure.map_apply measurable_snd ν.isClosed_support.measurableSet.compl,
          hγ.map_snd_eq]
        exact MeasureTheory.Measure.measure_compl_support (μ := ν)
    exact fun p hp ↦ by_contra fun hnot ↦
      Measure.subset_compl_support_of_isOpen
        (hB_cl.prod ν.isClosed_support).isOpen_compl hnull_prod hnot hp
  have hν_comp : IsCompact ν.support := hB_comp.of_isClosed_subset ν.isClosed_support hR
  have hγ_comp : IsCompact γ.support :=
    (hB_comp.prod hν_comp).of_isClosed_subset γ.isClosed_support hγ_supp_prod
  have hF_closed : IsClosed (Prod.snd '' γ.support) := (hγ_comp.image continuous_snd).isClosed
  obtain ⟨_, hcl_F⟩ := closure_snd_image_support_eq_support hγ
  rw [← hcl_F]
  exact hF_closed.closure_eq.symm

/-- **Theorem 5 (`\label{th:5}`)**: Let $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. If $\mathrm{supp}(\nu)$ is bounded or convex,
then for any two optimal sets $G, \widetilde{G} \in \mathfrak{M}(S)$ for `\eqref{eq:6}`:
$$\psi_{\widetilde{G}}(y) = \psi_G(y), \quad y \in \mathrm{supp}(\nu), \qquad
\text{and} \qquad G \cap \mathrm{supp}(\nu) = \widetilde{G} \cap \mathrm{supp}(\nu).$$
In particular, if $\mathrm{supp}(\nu)$ is convex and there exists an optimal set
$G \subseteq \mathrm{supp}(\nu)$, then $G$ is the unique optimal set for `\eqref{eq:6}`. -/
theorem unique_dual_solution_on_support
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hsupp_bc : Bornology.IsBounded ν.support ∨ Convex ℝ ν.support)
    {G G' : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) (hG' : IsMaximalSMonotone S G')
    (hG_opt : ∀ H, IsMaximalSMonotone S H → dualValue S ν G ≤ dualValue S ν H)
    (hG'_opt : ∀ H, IsMaximalSMonotone S H → dualValue S ν G' ≤ dualValue S ν H) :
    ((∀ y ∈ ν.support, fitzpatrickS S G' y = fitzpatrickS S G y) ∧
      G ∩ ν.support = G' ∩ ν.support) ∧
    (Convex ℝ ν.support → G ⊆ ν.support → G = G') := by
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_backwardMartingalePlan hS hν
  have hsupp_G : ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2 :=
    (optimal_iff_mem_sProj_support hS hν hγ hG).mp ⟨hγ_opt, hG_opt⟩
  have hsupp_G' : ∀ p ∈ γ.support, p.1 ∈ sProj S G' p.2 :=
    (optimal_iff_mem_sProj_support hS hν hγ hG').mp ⟨hγ_opt, hG'_opt⟩
  have h12_G : (∀ p ∈ γ.support, p.1 ∈ sProj S G p.2) ↔
      ∀ p ∈ γ.support,
        fitzpatrickS S G p.2 =
          (((pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal)) ∧
          p.1 ∈ G :=
    (mem_sProj_tfae (γ := γ) hS hG).out 1 2
  have h12_G' : (∀ p ∈ γ.support, p.1 ∈ sProj S G' p.2) ↔
      ∀ p ∈ γ.support,
        fitzpatrickS S G' p.2 =
          (((pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal)) ∧
          p.1 ∈ G' :=
    (mem_sProj_tfae (γ := γ) hS hG').out 1 2
  have hval_G := h12_G.mp hsupp_G
  have hval_G' := h12_G'.mp hsupp_G'
  let F : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' γ.support
  have hF_eq_fin : ∀ y ∈ F, fitzpatrickS S G' y = fitzpatrickS S G y ∧ fitzpatrickS S G' y ≠ ⊤ := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := (hval_G p hp).1
    have h2 := (hval_G' p hp).1
    refine ⟨h2.trans h1.symm, ?_⟩
    rw [h2]
    exact EReal.coe_ne_top _
  have hfitz_supp : ∀ y ∈ ν.support, fitzpatrickS S G' y = fitzpatrickS S G y := by
    rcases hsupp_bc with hbd | hconv
    · have hF_eq_supp : F = ν.support := snd_image_support_eq_support_of_isBounded hγ hbd
      intro y hy
      rw [← hF_eq_supp] at hy
      exact (hF_eq_fin y hy).1
    · obtain ⟨_, hcl_F⟩ := closure_snd_image_support_eq_support hγ
      obtain ⟨⟨hG_conv, hG_lsc, hG_bot, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
      obtain ⟨⟨hG'_conv, hG'_lsc, hG'_bot, _⟩, _, _⟩ :=
        fitzpatrickS_closed_convex_and_sandwich hS hG'
      have hcl_F_conv : Convex ℝ (closure F) := by rwa [hcl_F]
      have heq_cl := ConvexAnalysis.eqOn_of_eqOn_dense_convex hG'_conv hG_conv hG'_lsc hG_lsc
        hG'_bot hG_bot hcl_F_conv hF_eq_fin
      intro y hy
      rw [← hcl_F] at hy
      exact heq_cl y hy
  have hinter_eq : G ∩ ν.support = G' ∩ ν.support := by
    ext y
    simp only [Set.mem_inter_iff]
    have h14_G : y ∈ G ↔ fitzpatrickS S G y = (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) :=
      (mem_iff_subdifferential_fitzpatrickS hS hG y).out 1 4
    have h14_G' : y ∈ G' ↔ fitzpatrickS S G' y = (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) :=
      (mem_iff_subdifferential_fitzpatrickS hS hG' y).out 1 4
    refine ⟨fun ⟨hyG, hys⟩ ↦ ⟨?_, hys⟩, fun ⟨hyG', hys⟩ ↦ ⟨?_, hys⟩⟩
    · have h1 := h14_G.mp hyG
      rw [← hfitz_supp y hys] at h1
      exact h14_G'.mpr h1
    · have h1 := h14_G'.mp hyG'
      rw [hfitz_supp y hys] at h1
      exact h14_G.mpr h1
  refine ⟨⟨hfitz_supp, hinter_eq⟩, fun _ hG_sub ↦ ?_⟩
  have hsub_G' : G ⊆ G' := by
    calc G = G ∩ ν.support := (Set.inter_eq_left.mpr hG_sub).symm
      _ = G' ∩ ν.support := hinter_eq
      _ ⊆ G' := Set.inter_subset_left
  exact (hG.2 G' hG'.isSMonotone hsub_G').symm

end DualUniqueness

end Papers.arxiv_2209_04664
