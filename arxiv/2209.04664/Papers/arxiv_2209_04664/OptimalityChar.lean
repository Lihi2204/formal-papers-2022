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

public import Papers.arxiv_2209_04664.StrongDuality

/-!
# Optimality Characterizations: Backward and Forward Evolution (Section 2)

This module proves the main optimality characterizations of Section 2 (`\label{sec:3}`) of
Kramkov and Sîrbu (`arXiv:2209.04664v3`):

- **Support characterization (`optimal_iff_mem_sProj_support`)**:
  Lemma 5 (`\label{lem:5}`): $\gamma \in \Gamma(\nu)$ and $G \in \mathfrak{M}(S)$ are jointly
  optimal if and only if $x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$.
- **Backward–forward equivalence (`mem_sProj_support_iff_ae_mem_sForwardSet`)**:
  Lemma 8 (`\label{lem:8}`): $x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$
  if and only if $x \in G$ and $y \in Q_G(x)$ $\gamma$-almost surely.
- **Main characterization theorem (`backward_martingale_duality_tfae`, `mem_sProj_tfae`)**:
  Theorem 1 (`\label{th:1}`) and Remark 1 (`\label{rem:1}`).

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v3`), Section 2
(`\label{sec:3}`): Lemma 5 (`\label{lem:5}`), Lemma 8 (`\label{lem:8}`), Theorem 1
(`\label{th:1}`), and Remark 1 (`\label{rem:1}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### Optimality Characterizations (Lemmas 5 & 8, Theorem 1, Remark 1) -/

section OptimalityCharacterizations

variable {d : ℕ}

/-- Bridge between `dualValue S ν G` and the Bochner integral `∫ y, (fitzpatrickS S G y).toReal ∂ν`
when `fitzpatrickS S G y ≠ ⊤` holds `ν`-almost everywhere and `y ↦ (fitzpatrickS S G y).toReal`
is `ν`-integrable. -/
private lemma dualValue_eq_coe_integral_toReal
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    (hae_fin : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤)
    (hint_ψ : Integrable (fun y ↦ (fitzpatrickS S G y).toReal) ν) :
    dualValue S ν G = ((∫ y, (fitzpatrickS S G y).toReal ∂ν : ℝ) : EReal) := by
  obtain ⟨⟨_, hlsc_ψ, hbot_ψ, hhalf_le_ψ⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have hint_yy_ν : Integrable (fun y ↦ pseudoSq S y) ν := by
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 : ℝ)) ν :=
      MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
        hν (by norm_num) (by norm_num)
    refine Integrable.mono' ((h2.add (integrable_const 1)).const_mul
      ‖S.toEuclideanLin.toContinuousLinearMap‖)
      (continuous_pseudoSq S).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_pseudoSq_le S y).trans
      (mul_le_mul_of_nonneg_left (by simp [add_comm]) (norm_nonneg _))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toReal
  have hae_of : (fun y ↦
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal) =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (g y) := by
    refine hae_fin.mono fun y hy ↦ ?_
    have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
      (EReal.coe_toReal hy (hbot_ψ y)).symm
    dsimp [g]
    rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub]
    rfl
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    rcases eq_or_ne (fitzpatrickS S G y) ⊤ with hyt | hyt
    · rw [hyt, ← EReal.coe_mul, EReal.top_sub_coe, EReal.toReal_top]
    · have h1 := hhalf_le_ψ y
      rw [← EReal.coe_toReal hyt (hbot_ψ y), EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hyt (hbot_ψ y), ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
      linarith
  have hae_eq : g =ᵐ[ν] fun y ↦ (fitzpatrickS S G y).toReal - (1 / 2 : ℝ) * pseudoSq S y := by
    refine hae_fin.mono fun y hy ↦ ?_
    dsimp [g]
    have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
      (EReal.coe_toReal hy (hbot_ψ y)).symm
    conv_lhs => rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
  have hint_g : Integrable g ν :=
    (hint_ψ.sub (hint_yy_ν.const_mul (1 / 2 : ℝ))).congr hae_eq.symm
  rw [dualValue_def, lintegral_congr_ae hae_of,
    ← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hg_nonneg),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hg_nonneg), ← EReal.coe_add]
  congr 1
  rw [integral_congr_ae hae_eq,
    integral_sub hint_ψ (hint_yy_ν.const_mul (1 / 2 : ℝ)), integral_const_mul]
  ring

/-- Forward implication of Lemma 5 (`\label{lem:5}`): joint optimality of $\gamma$ and $G$
implies $x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$. -/
private lemma optimal_imp_mem_sProj_support
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    (hγ_opt : ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)
    (hG_opt : ∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G') :
    ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2 := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  obtain ⟨⟨_, hlsc_ψ, hbot_ψ, hhalf_le_ψ⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have hint_xy := integrable_pseudoInner_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xx := integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_yy_γ := integrable_pseudoSq_snd_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_yy_ν : Integrable (fun y ↦ pseudoSq S y) ν := by
    rw [← hγ.map_snd_eq]
    exact (integrable_map_measure (continuous_pseudoSq S).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hint_yy_γ
  have hψ_meas : Measurable (fun y ↦ (fitzpatrickS S G y).toReal) :=
    hlsc_ψ.measurable.ereal_toReal
  obtain ⟨γ₀, G₀, hγ₀, hG₀, heq₀, _, _⟩ := exists_optimal_primal_and_dual hS hν
  have hval_eq : (primalValue S γ : EReal) = dualValue S ν G := by
    have h1 : (primalValue S γ₀ : EReal) ≤ (primalValue S γ : EReal) :=
      EReal.coe_le_coe_iff.mpr (hγ_opt γ₀ hγ₀)
    have h2 : dualValue S ν G ≤ dualValue S ν G₀ := hG_opt G₀ hG₀
    have h3 := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG
    rw [← heq₀] at h2
    exact le_antisymm h3 (h2.trans h1)
  have hdual_ne_top : dualValue S ν G ≠ ⊤ := by
    rw [← hval_eq]; exact EReal.coe_ne_top _
  have hlint_ne_top : ∫⁻ y,
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal ∂ν ≠ ⊤ := by
    intro htop
    rw [dualValue_def, htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hdual_ne_top
    exact hdual_ne_top rfl
  have hae_fin_ν : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤ := by
    have hsub_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal) :=
      (hlsc_ψ.measurable.sub (measurable_coe_real_ereal.comp
        (continuous_const.mul (continuous_pseudoSq S)).measurable)).ereal_toENNReal
    have hae_lt := ae_lt_top' hsub_meas.aemeasurable hlint_ne_top
    refine hae_lt.mono fun y hy htop ↦ ?_
    rw [htop, EReal.top_sub_coe, EReal.toENNReal_top] at hy
    exact lt_irrefl ⊤ hy
  have hae_fin_γ : ∀ᵐ p ∂γ, fitzpatrickS S G p.2 ≠ ⊤ := by
    rw [← hγ.map_snd_eq] at hae_fin_ν
    exact (ae_map_iff measurable_snd.aemeasurable
      ((hlsc_ψ.measurable (measurableSet_singleton ⊤)).compl)).mp hae_fin_ν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toReal
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    rcases eq_or_ne (fitzpatrickS S G y) ⊤ with hyt | hyt
    · rw [hyt, ← EReal.coe_mul, EReal.top_sub_coe, EReal.toReal_top]
    · have h1 := hhalf_le_ψ y
      rw [← EReal.coe_toReal hyt (hbot_ψ y), EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hyt (hbot_ψ y), ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
      linarith
  have hint_g_ν : Integrable g ν := by
    have hae_of : (fun y ↦
        (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal) =ᵐ[ν]
        fun y ↦ ENNReal.ofReal (g y) := by
      refine hae_fin_ν.mono fun y hy ↦ ?_
      have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
        (EReal.coe_toReal hy (hbot_ψ y)).symm
      dsimp [g]
      rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub]
      rfl
    have hlint_g : ∫⁻ y, ENNReal.ofReal (g y) ∂ν ≠ ⊤ := by
      rwa [← lintegral_congr_ae hae_of]
    have hg_meas : Measurable g :=
      (hlsc_ψ.measurable.sub (measurable_coe_real_ereal.comp
        (continuous_const.mul (continuous_pseudoSq S)).measurable)).ereal_toReal
    exact ⟨hg_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nonneg)).mpr
        (lt_top_iff_ne_top.mpr hlint_g)⟩
  have hint_ψ_ν : Integrable (fun y ↦ (fitzpatrickS S G y).toReal) ν := by
    have hae_eq : (fun y ↦ (fitzpatrickS S G y).toReal) =ᵐ[ν]
        fun y ↦ g y + (1 / 2 : ℝ) * pseudoSq S y := by
      refine hae_fin_ν.mono fun y hy ↦ ?_
      dsimp [g]
      have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
        (EReal.coe_toReal hy (hbot_ψ y)).symm
      conv_rhs => rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
      ring
    exact (hint_g_ν.add (hint_yy_ν.const_mul (1 / 2 : ℝ))).congr hae_eq.symm
  have hint_ψ_γ : Integrable (fun p ↦ (fitzpatrickS S G p.2).toReal) γ := by
    rw [← hγ.map_snd_eq] at hint_ψ_ν
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint_ψ_ν
  have hint_ψ_eq_primal : ∫ y, (fitzpatrickS S G y).toReal ∂ν = primalValue S γ := by
    rw [dualValue_eq_coe_integral_toReal hS hν hG hae_fin_ν hint_ψ_ν, EReal.coe_eq_coe_iff]
      at hval_eq
    exact hval_eq.symm
  have hint_ψ_snd_eq : ∫ p, (fitzpatrickS S G p.2).toReal ∂γ = primalValue S γ := by
    rw [← hint_ψ_eq_primal, ← hγ.map_snd_eq,
      integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable]
  -- Conditional Jensen: ψ_G(p.1) ≤ γ[(ψ_G ∘ snd).toReal | fst] p γ-a.e.
  have hhmc := hγ.isMartingaleCoupling
  have hm_le : MeasurableSpace.comap (Prod.fst :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
      (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    (measurable_fst : Measurable (Prod.fst :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))).comap_le
  let ce : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    γ[fun q ↦ (fitzpatrickS S G q.2).toReal |
      MeasurableSpace.comap Prod.fst inferInstance]
  have hce_int : Integrable ce γ := integrable_condExp
  have h_all_z : ∀ z ∈ G, ∀ᵐ p ∂γ,
      pseudoInner S p.1 z - (1 / 2 : ℝ) * pseudoSq S z ≤ ce p := by
    intro z hz
    let Lz : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (S.toEuclideanLin z)
    have hLz_apply : ∀ w : EuclideanSpace ℝ (Fin d), Lz w = pseudoInner S w z := fun w ↦ by
      rw [innerSL_apply_apply, ← pseudoInner_eq_inner_symm hS.isSymm, pseudoInner_symm hS.isSymm]
    have hint_Lz2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z) γ := by
      have h1' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Lz p.2) γ := Lz.integrable_comp hhmc.integrable_right
      simp_rw [← hLz_apply]
      exact h1'.sub (integrable_const ((1 / 2 : ℝ) * pseudoSq S z))
    have hae_le_φ : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z) ≤ᵐ[γ]
        fun p ↦ (fitzpatrickS S G p.2).toReal := by
      refine hae_fin_γ.mono fun p hp ↦ ?_
      have hle_fitz : (((pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)) ≤
          fitzpatrickS S G p.2 := by
        rw [pseudoInner_symm hS.isSymm]
        exact le_fitzpatrickS (S := S) hz p.2
      rw [← EReal.coe_toReal hp (hbot_ψ p.2), EReal.coe_le_coe_iff] at hle_fitz
      exact hle_fitz
    have hce_mono := condExp_mono (m := MeasurableSpace.comap Prod.fst inferInstance)
      hint_Lz2 hint_ψ_γ hae_le_φ
    have hce_affine : γ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S q.2 z - (1 / 2 : ℝ) * pseudoSq S z |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ]
        fun p ↦ pseudoInner S p.1 z - (1 / 2 : ℝ) * pseudoSq S z := by
      have h1' := Lz.comp_condExp_comm
        (m := MeasurableSpace.comap Prod.fst inferInstance) hhmc.integrable_right
      have h2' := condExp_const (m := MeasurableSpace.comap Prod.fst inferInstance) hm_le
        ((1 / 2 : ℝ) * pseudoSq S z) (μ := γ)
      have hsub' := condExp_sub (m := MeasurableSpace.comap Prod.fst inferInstance)
        (Lz.integrable_comp hhmc.integrable_right)
        (integrable_const ((1 / 2 : ℝ) * pseudoSq S z))
      simp_rw [← hLz_apply]
      refine hsub'.trans ?_
      filter_upwards [h1', hhmc.condExp_ae_eq] with p hp1 hp2
      dsimp only [Pi.sub_apply]
      rw [h2']
      change γ[⇑Lz ∘ Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p -
        (1 / 2 : ℝ) * pseudoSq S z = Lz p.1 - (1 / 2 : ℝ) * pseudoSq S z
      rw [← hp1]
      dsimp only [Function.comp_apply]
      rw [hp2]
    filter_upwards [hce_mono, hce_affine] with p hp1 hp2
    exact hp2.symm.le.trans hp1
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  have : Countable D := hD_count.to_subtype
  have hae_D : ∀ᵐ p ∂γ, ∀ z : D,
      pseudoInner S p.1 z.1.1 - (1 / 2 : ℝ) * pseudoSq S z.1.1 ≤ ce p :=
    ae_all_iff.mpr fun z ↦ h_all_z z.1.1 z.1.2
  have hae_fitz_fst : ∀ᵐ p ∂γ, fitzpatrickS S G p.1 ≤ ((ce p : ℝ) : EReal) := by
    refine hae_D.mono fun p hpD ↦ ?_
    rw [fitzpatrickS_def]
    refine iSup_le fun z ↦ iSup_le fun hzG ↦ ?_
    rw [EReal.coe_le_coe_iff, pseudoInner_symm hS.isSymm]
    have hcont_z : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.1 w - (1 / 2 : ℝ) * pseudoSq S w) :=
      ((continuous_pseudoInner S).comp (continuous_const.prodMk continuous_id)).sub
        (continuous_const.mul (continuous_pseudoSq S))
    have hmem_G : z ∈ closure (Subtype.val '' D) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨z, hzG⟩) δ hδ
      exact ⟨w.1, ⟨w, hwD, rfl⟩, hw_dist⟩
    refine isClosed_le hcont_z continuous_const |>.closure_subset_iff.mpr ?_ hmem_G
    rintro _ ⟨w, hwD, rfl⟩
    exact hpD ⟨w, hwD⟩
  have hae_fin_fst : ∀ᵐ p ∂γ, fitzpatrickS S G p.1 ≠ ⊤ := by
    refine hae_fitz_fst.mono fun p hp htop ↦ ?_
    rw [htop] at hp
    exact EReal.coe_ne_top _ (top_le_iff.mp hp)
  have hae_fst_le_ce : ∀ᵐ p ∂γ, (fitzpatrickS S G p.1).toReal ≤ ce p := by
    filter_upwards [hae_fitz_fst, hae_fin_fst] with p hp hfin
    rw [← EReal.coe_toReal hfin (hbot_ψ p.1), EReal.coe_le_coe_iff] at hp
    exact hp
  have hae_half_le_fst : ∀ᵐ p ∂γ,
      (1 / 2 : ℝ) * pseudoSq S p.1 ≤ (fitzpatrickS S G p.1).toReal := by
    filter_upwards [hae_fin_fst] with p hfin
    have h1 := hhalf_le_ψ p.1
    rw [← EReal.coe_toReal hfin (hbot_ψ p.1), EReal.coe_le_coe_iff] at h1
    exact h1
  have hint_ψ_fst : Integrable (fun p ↦ (fitzpatrickS S G p.1).toReal) γ := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(1 / 2 : ℝ) * pseudoSq S p.1‖ + ‖ce p‖) γ :=
      (hint_xx.const_mul (1 / 2 : ℝ)).norm.add hce_int.norm
    refine hdom.mono' (hψ_meas.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [hae_half_le_fst, hae_fst_le_ce] with p hlow hhigh
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · have : -|(1 / 2 : ℝ) * pseudoSq S p.1| ≤ (1 / 2 : ℝ) * pseudoSq S p.1 := neg_abs_le _
      have : 0 ≤ |ce p| := abs_nonneg _
      linarith
    · have : ce p ≤ |ce p| := le_abs_self _
      have : 0 ≤ |(1 / 2 : ℝ) * pseudoSq S p.1| := abs_nonneg _
      linarith
  have hint_fst_eq_primal : ∫ p, (fitzpatrickS S G p.1).toReal ∂γ = primalValue S γ := by
    have hlow_int : primalValue S γ ≤ ∫ p, (fitzpatrickS S G p.1).toReal ∂γ := by
      rw [(primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1, ← integral_const_mul]
      exact integral_mono_ae (hint_xx.const_mul _) hint_ψ_fst hae_half_le_fst
    have hhigh_int : ∫ p, (fitzpatrickS S G p.1).toReal ∂γ ≤ primalValue S γ := by
      calc ∫ p, (fitzpatrickS S G p.1).toReal ∂γ
          ≤ ∫ p, ce p ∂γ := integral_mono_ae hint_ψ_fst hce_int hae_fst_le_ce
        _ = ∫ p, (fitzpatrickS S G p.2).toReal ∂γ := integral_condExp hm_le
        _ = primalValue S γ := hint_ψ_snd_eq
    exact le_antisymm hhigh_int hlow_int
  have hae_mem_G : ∀ᵐ p ∂γ, p.1 ∈ G := by
    have hdiff_zero :
        ∫ p, ((fitzpatrickS S G p.1).toReal - (1 / 2 : ℝ) * pseudoSq S p.1) ∂γ = 0 := by
      rw [integral_sub hint_ψ_fst (hint_xx.const_mul _), integral_const_mul, hint_fst_eq_primal,
        (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1]
      ring
    have hae_eq_zero := (integral_eq_zero_iff_of_nonneg_ae
      (hae_half_le_fst.mono fun p hp ↦ sub_nonneg.mpr hp)
      (hint_ψ_fst.sub (hint_xx.const_mul _))).mp hdiff_zero
    filter_upwards [hae_eq_zero, hae_fin_fst] with p hp hfin
    dsimp only [Pi.zero_apply] at hp
    have hval : fitzpatrickS S G p.1 = (((1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hfin (hbot_ψ p.1), EReal.coe_eq_coe_iff]
      linarith
    exact ((mem_iff_subdifferential_fitzpatrickS hS hG p.1).out 1 4).mpr hval
  -- Now use Fenchel-Young: S(x,y) ≤ ψ_G(y) + ψ_G^*(Sx) = ψ_G(y) + 1/2 S(x,x) for x ∈ G
  let f1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1
  let f2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ pseudoInner S p.1 p.2
  have hf1_int : Integrable f1 γ := hint_ψ_γ.add (hint_xx.const_mul (1 / 2 : ℝ))
  have hae_fy_nonneg : ∀ᵐ p ∂γ, 0 ≤ f1 p - f2 p := by
    filter_upwards [hae_mem_G, hae_fin_γ] with p hxG hfin2
    have hconj := ((mem_iff_subdifferential_fitzpatrickS hS hG p.1).out 1 5).mp hxG
    have hle : (((pseudoInner S p.1 p.2 : ℝ) : EReal)) - fitzpatrickS S G p.2 ≤
        fenchelConj (fitzpatrickS S G) (S.toEuclideanLin p.1) := by
      rw [fenchelConj_apply]
      refine le_trans ?_ (le_iSup (fun z ↦ (((⟪z, S.toEuclideanLin p.1⟫_ℝ : ℝ) : EReal)) -
        fitzpatrickS S G z) p.2)
      rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm p.2 p.1]
    rw [hconj, ← EReal.coe_toReal hfin2 (hbot_ψ p.2), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    dsimp [f1, f2]
    linarith
  have hfy_int_zero : ∫ p, (f1 p - f2 p) ∂γ = 0 := by
    rw [integral_sub hf1_int hint_xy]
    have hf1_eq : ∫ p, f1 p ∂γ = primalValue S γ + (1 / 2 : ℝ) * ∫ p, pseudoSq S p.1 ∂γ := by
      dsimp [f1]
      rw [integral_add hint_ψ_γ (hint_xx.const_mul (1 / 2 : ℝ)), integral_const_mul,
        hint_ψ_snd_eq]
    have h1 := (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1
    have h2 : primalValue S γ = (1 / 2 : ℝ) * ∫ p, pseudoInner S p.1 p.2 ∂γ := rfl
    linarith
  have hae_fy_zero := (integral_eq_zero_iff_of_nonneg_ae hae_fy_nonneg (hf1_int.sub hint_xy)).mp
    hfy_int_zero
  have hae_sproj : ∀ᵐ p ∂γ, p.1 ∈ sProj S G p.2 := by
    filter_upwards [hae_mem_G, hae_fin_γ, hae_fy_zero] with p hxG hfin2 heq0
    dsimp [Pi.zero_apply, f1, f2] at heq0
    rw [mem_sProj_iff]
    refine ⟨hxG, ?_⟩
    rw [← EReal.coe_toReal hfin2 (hbot_ψ p.2), EReal.coe_eq_coe_iff,
      pseudoInner_symm hS.isSymm p.2 p.1]
    linarith
  exact fun p hp ↦ by_contra fun hnot ↦
    Measure.subset_compl_support_of_isOpen
      (isClosed_sProj_graph hS.isSymm hG.isClosed).isOpen_compl hae_sproj hnot hp

/-- **Lemma 5 (`\label{lem:5}`)**: Let $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. For any $\gamma \in \Gamma(\nu)$ and
$G \in \mathfrak{M}(S)$, $\gamma$ and $G$ are optimal for `\eqref{eq:4}` and `\eqref{eq:6}`
if and only if $x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$. -/
theorem optimal_iff_mem_sProj_support
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    ((∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ) ∧
      (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G')) ↔
      ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2 := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  obtain ⟨⟨_, hlsc_ψ, hbot_ψ, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have hint_xy := integrable_pseudoInner_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xx := integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hψ_meas : Measurable (fun y ↦ (fitzpatrickS S G y).toReal) :=
    hlsc_ψ.measurable.ereal_toReal
  refine ⟨fun ⟨hγ_opt, hG_opt⟩ ↦
    optimal_imp_mem_sProj_support hS hν hγ hG hγ_opt hG_opt, fun hsupp ↦ ?_⟩
  have hae_supp : ∀ᵐ p ∂γ, p ∈ γ.support := by
    rw [ae_iff]
    change γ γ.supportᶜ = 0
    exact MeasureTheory.Measure.measure_compl_support (μ := γ)
  have hae_sproj : ∀ᵐ p ∂γ, p.1 ∈ sProj S G p.2 := hae_supp.mono fun p hp ↦ hsupp p hp
  have hae_fin_γ : ∀ᵐ p ∂γ, fitzpatrickS S G p.2 ≠ ⊤ := by
    refine hae_sproj.mono fun p hp htop ↦ ?_
    rw [mem_sProj_iff] at hp
    have h2 := hp.2
    rw [htop] at h2
    exact EReal.top_ne_coe _ h2
  have hae_fin_ν : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤ := by
    rw [← hγ.map_snd_eq]
    exact (ae_map_iff measurable_snd.aemeasurable
      ((hlsc_ψ.measurable (measurableSet_singleton ⊤)).compl)).mpr hae_fin_γ
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) γ :=
    hint_xy.sub (hint_xx.const_mul _)
  have hint_ψ_γ : Integrable (fun p ↦ (fitzpatrickS S G p.2).toReal) γ := by
    refine hint_rhs.congr ?_
    filter_upwards [hae_sproj, hae_fin_γ] with p hp hfin
    rw [mem_sProj_iff] at hp
    have h2 := hp.2
    rw [← EReal.coe_toReal hfin (hbot_ψ p.2), EReal.coe_eq_coe_iff,
      pseudoInner_symm hS.isSymm p.2 p.1] at h2
    exact h2.symm
  have hint_ψ_ν : Integrable (fun y ↦ (fitzpatrickS S G y).toReal) ν := by
    rw [← hγ.map_snd_eq]
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hint_ψ_γ
  have hval_eq : dualValue S ν G = (primalValue S γ : EReal) := by
    rw [dualValue_eq_coe_integral_toReal hS hν hG hae_fin_ν hint_ψ_ν, EReal.coe_eq_coe_iff]
    have hmap : ∫ y, (fitzpatrickS S G y).toReal ∂ν = ∫ p, (fitzpatrickS S G p.2).toReal ∂γ := by
      rw [← hγ.map_snd_eq, integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable]
    have hae_eq_γ : (fun p ↦ (fitzpatrickS S G p.2).toReal) =ᵐ[γ]
        fun p ↦ pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 := by
      filter_upwards [hae_sproj, hae_fin_γ] with p hp hfin
      rw [mem_sProj_iff] at hp
      have h2 := hp.2
      rw [← EReal.coe_toReal hfin (hbot_ψ p.2), EReal.coe_eq_coe_iff,
        pseudoInner_symm hS.isSymm p.2 p.1] at h2
      exact h2
    rw [hmap, integral_congr_ae hae_eq_γ, primalValue_def]
    rw [integral_sub hint_xy (hint_xx.const_mul _), integral_const_mul]
    have h1 := (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1
    simp only [primalValue_def] at h1 ⊢
    linarith
  refine ⟨fun γ' hγ' ↦ ?_, fun G' hG' ↦ ?_⟩
  · have h1 := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ' hG
    rw [hval_eq, EReal.coe_le_coe_iff] at h1
    exact h1
  · rw [hval_eq]
    exact primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG'

/-- **Lemma 8 (`\label{lem:8}`)**: Let $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. For $\gamma \in \Gamma(\nu)$ and $G \in \mathfrak{M}(S)$,
$x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$ if and only if
$x \in G$ and $y \in Q_G(x)$ $\gamma$-almost surely. -/
theorem mem_sProj_support_iff_ae_mem_sForwardSet
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (_hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    (∀ p ∈ γ.support, p.1 ∈ sProj S G p.2) ↔
      ∀ᵐ p ∂γ, p.1 ∈ G ∧ p.2 ∈ sForwardSet S G p.1 := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := γ.map Prod.fst
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hcoupl : TauCeti.IsCoupling γ μ ν := ⟨rfl, hγ.map_snd_eq⟩
  have hmc_meas : IsMartingaleCouplingMeasure γ μ ν :=
    isMartingaleCouplingMeasure_iff.mpr ⟨hcoupl, hγ.isMartingaleCoupling⟩
  have hγ_disint : μ ⊗ₘ γ.condKernel = γ := hcoupl.compProd_condKernel
  constructor
  · intro hsupp
    have hae_supp : ∀ᵐ p ∂γ, p ∈ γ.support := by
      rw [ae_iff]
      change γ γ.supportᶜ = 0
      exact MeasureTheory.Measure.measure_compl_support (μ := γ)
    have hae_sproj : ∀ᵐ p ∂γ, p.1 ∈ sProj S G p.2 := hae_supp.mono fun p hp ↦ hsupp p hp
    have hae_mem_G_μ : ∀ᵐ x ∂μ, x ∈ G := by
      rw [ae_iff]
      change μ Gᶜ = 0
      have hpre : (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) ⁻¹' Gᶜ = {p | p.1 ∉ G} := rfl
      rw [Measure.map_apply measurable_fst hG.isClosed.measurableSet.compl, hpre]
      exact measure_mono_null
        (show {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∉ G} ⊆
          {p | ¬p.1 ∈ sProj S G p.2} from fun _ hp hmem ↦ hp (mem_sProj_iff.mp hmem).1)
        (ae_iff.mp hae_sproj)
    have hPgraph_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ sProj S G p.2} := (isClosed_sProj_graph hS.isSymm hG.isClosed).measurableSet
    have hcomp_zero : (μ ⊗ₘ γ.condKernel)
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ sProj S G p.2}ᶜ = 0 := by
      rw [hγ_disint]
      exact ae_iff.mp hae_sproj
    rw [Measure.compProd_apply hPgraph_meas.compl, lintegral_eq_zero_iff'
      (γ.condKernel.measurable_kernel_prodMk_left hPgraph_meas.compl).aemeasurable] at hcomp_zero
    have hae_int_y_κ : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
        (γ.condKernel x) :=
      hmc_meas.integrable_snd.condKernel_ae
    have hae_mean_κ : ∀ᵐ x ∂μ, ∫ y, y ∂(γ.condKernel x) = x :=
      hmc_meas.ae_integral_condKernel_eq
    have hae_kern_fwd : ∀ᵐ x ∂μ, x ∈ G ∧ (γ.condKernel x) (sForwardSet S G x)ᶜ = 0 := by
      filter_upwards [hae_mem_G_μ, hcomp_zero, hae_int_y_κ, hae_mean_κ] with
        x hxG hnull_x hint_x hmean_x
      refine ⟨hxG, ?_⟩
      obtain ⟨hP_cl, hP_conv⟩ := isClosed_and_convex_sProjPreimage hS hG hxG
      have hnull_pre : (γ.condKernel x) (sProjPreimage S G x)ᶜ = 0 := by
        have hsub : (sProjPreimage S G x)ᶜ ⊆
            Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ sProj S G p.2}ᶜ := by
          intro y hy hmem
          apply hy
          rw [mem_sProjPreimage_iff]
          exact hmem
        exact measure_mono_null hsub hnull_x
      have hsupp_pre : (γ.condKernel x).support ⊆ sProjPreimage S G x := fun y hy ↦ by_contra
        fun hnot ↦ Measure.subset_compl_support_of_isOpen hP_cl.isOpen_compl hnull_pre hnot hy
      have hmom1 : ProbabilityTheory.HasFiniteFirstMoment (γ.condKernel x) :=
        ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hint_x⟩
      have hloc := (integral_mem_and_support_subset_intrinsicInteriorSubset
        hP_conv hP_cl hmom1 hsupp_pre).2
      rw [hmean_x, ← sForwardSet_eq_intrinsicInteriorSubset hS.isSymm hG.isSMonotone hxG] at hloc
      have hae_supp_κ : ∀ᵐ y ∂(γ.condKernel x), y ∈ (γ.condKernel x).support := by
        rw [ae_iff]
        change (γ.condKernel x) (γ.condKernel x).supportᶜ = 0
        exact MeasureTheory.Measure.measure_compl_support (μ := γ.condKernel x)
      exact ae_iff.mp (hae_supp_κ.mono fun y hy ↦ hloc hy)
    have hQgraph_meas : MeasurableSet (sForwardGraph S G) :=
      measurableSet_sForwardGraph hS.isSymm hG.isClosed
    rw [ae_iff]
    have hcomp_Q : (μ ⊗ₘ γ.condKernel) (sForwardGraph S G)ᶜ = 0 := by
      rw [Measure.compProd_apply hQgraph_meas.compl, lintegral_eq_zero_iff'
        (γ.condKernel.measurable_kernel_prodMk_left hQgraph_meas.compl).aemeasurable]
      filter_upwards [hae_kern_fwd] with x ⟨hxG, hnull_fwd⟩
      have hsub : Prod.mk x ⁻¹' (sForwardGraph S G)ᶜ ⊆ (sForwardSet S G x)ᶜ := by
        intro y hy hmem
        exact hy ⟨hxG, hmem⟩
      exact measure_mono_null hsub hnull_fwd
    rwa [hγ_disint] at hcomp_Q
  · intro hae_fwd
    have hae_sproj : ∀ᵐ p ∂γ, p.1 ∈ sProj S G p.2 := by
      refine hae_fwd.mono fun p ⟨_, hpQ⟩ ↦ ?_
      simp only [sForwardSet_def, mem_iUnion, sForwardSetEps_def, mem_ofPred_eq] at hpQ
      obtain ⟨_, hpP, _⟩ := hpQ
      exact mem_sProjPreimage_iff.mp hpP
    exact fun p hp ↦ by_contra fun hnot ↦
      Measure.subset_compl_support_of_isOpen
        (isClosed_sProj_graph hS.isSymm hG.isClosed).isOpen_compl hae_sproj hnot hp

/-- **Theorem 1 (`\label{th:1}`)**: Let $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. Problems `\eqref{eq:4}` and `\eqref{eq:6}` have
solutions and identical values (`\eqref{eq:8}`), and for any $\gamma \in \Gamma(\nu)$ and
$G \in \mathfrak{M}(S)$, the following are equivalent:
(a) $\gamma$ is an optimal plan for `\eqref{eq:4}` and $G$ is an optimal set for `\eqref{eq:6}`;
(b) (Backward evolution) $x \in P_G(y)$ for every $(x, y) \in \mathrm{supp}(\gamma)$;
(c) (Forward evolution) $x \in G$ and $y \in Q_G(x)$ $\gamma$-almost surely. -/
theorem backward_martingale_duality_tfae
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    List.TFAE [
      (∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ) ∧
        (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G'),
      ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2,
      ∀ᵐ p ∂γ, p.1 ∈ G ∧ p.2 ∈ sForwardSet S G p.1
    ] := by
  tfae_have 1 ↔ 2 := optimal_iff_mem_sProj_support hS hν hγ hG
  tfae_have 2 ↔ 3 := mem_sProj_support_iff_ae_mem_sForwardSet hS hν hγ hG
  tfae_finish

/-- **Remark 1 (`\label{rem:1}`)**: Under the assumptions of Theorem 1, condition (b) is
equivalent to:
(d) $\psi_G(y) = S(x, y) - \frac{1}{2} S(x, x)$ and $x \in G$ for every
    $(x, y) \in \mathrm{supp}(\gamma)$;
(e) $Sx \in \partial \psi_G(y)$ and $x \in G$ for every $(x, y) \in \mathrm{supp}(\gamma)$. -/
theorem mem_sProj_tfae
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    List.TFAE [
      ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2,
      ∀ p ∈ γ.support,
        fitzpatrickS S G p.2 =
          (((pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal)) ∧
          p.1 ∈ G,
      ∀ p ∈ γ.support,
        S.toEuclideanLin p.1 ∈ subdiff (fitzpatrickS S G) p.2 ∧ p.1 ∈ G
    ] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · obtain ⟨hxG, hval⟩ := mem_sProj_iff.mp (h p hp)
      rw [pseudoInner_symm hS.isSymm p.2 p.1] at hval
      exact ⟨hval, hxG⟩
    · obtain ⟨hval, hxG⟩ := h p hp
      rw [pseudoInner_symm hS.isSymm p.1 p.2] at hval
      exact mem_sProj_iff.mpr ⟨hxG, hval⟩
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · have hmem := h p hp
      rw [(sProj_eq_setOf_mem_subdiff hS hG p.2).1] at hmem
      exact ⟨hmem.2, hmem.1⟩
    · obtain ⟨hsub, hxG⟩ := h p hp
      rw [(sProj_eq_setOf_mem_subdiff hS hG p.2).1]
      exact ⟨hxG, hsub⟩
  tfae_finish

end OptimalityCharacterizations

end Papers.arxiv_2209_04664
