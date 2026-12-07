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

public import Papers.arxiv_2209_04664.FirstOrderOpt

/-!
# Strong Duality and Attainment (Section 2, Lemma 4)

This module proves primal attainment (`exists_optimal_backwardMartingalePlan`) and strong duality
with joint primal and dual attainment (Lemma 4, `\label{lem:4}`, `\eqref{eq:8}`) from Section 2
(`\label{sec:3}`) of Kramkov and Sîrbu (`arXiv:2209.04664v3`):

- **Primal attainment (`exists_optimal_backwardMartingalePlan`)**:
  Existence of an optimal backward martingale plan $\gamma \in \Gamma(\nu)$ for `\eqref{eq:4}` by
  $\mathcal{W}_2$-compactness (Lemma 2) and quadratic-growth continuity.
- **Strong duality and dual attainment (`exists_optimal_primal_and_dual`)**:
  Lemma 4 (`\label{lem:4}`, `\eqref{eq:8}`): existence of an optimal backward martingale plan
  $\gamma \in \Gamma(\nu)$ and an optimal maximal $S$-monotone set $G \in \mathfrak{M}(S)$ with
  $$\max_{\gamma \in \Gamma(\nu)} \frac{1}{2} \int S(x, y)\,d\gamma =
    \min_{G \in \mathfrak{M}(S)} \int \psi_G(y)\,d\nu.$$

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v3`), Section 2
(`\label{sec:3}`): Lemma 4 (`\label{lem:4}`, `\eqref{eq:8}`, `\eqref{eq:14}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### Strong Duality and Attainment (Lemma 4, `\label{lem:4}`, `\eqref{eq:8}`) -/

section StrongDualityAttainment

variable {d : ℕ}

/-- Finite second moment of a product measure `μ.prod ν` when both marginals have finite
second moments. -/
private lemma hasFiniteMoment_two_prod
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    TauCeti.HasFiniteMoment 2 (μ.prod ν) := by
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) (μ.prod ν)).2 ?_
  have hle : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      edist ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) p ^
        (2 : ℝ≥0∞).toReal ≤
        edist (0 : EuclideanSpace ℝ (Fin d)) p.1 ^ (2 : ℝ) +
          edist (0 : EuclideanSpace ℝ (Fin d)) p.2 ^ (2 : ℝ) := by
    intro p
    simp only [Prod.edist_eq, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rcases le_total (edist (0 : EuclideanSpace ℝ (Fin d)) p.1)
        (edist (0 : EuclideanSpace ℝ (Fin d)) p.2) with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) p.1 ^ (2 : ℝ)) :=
    (measurable_const.edist measurable_fst).pow_const _
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) p.2 ^ (2 : ℝ)) :=
    (measurable_const.edist measurable_snd).pow_const _
  have hmono : ∫⁻ p, edist ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) p ^
        (2 : ℝ≥0∞).toReal ∂(μ.prod ν) ≤
      ∫⁻ p, (edist (0 : EuclideanSpace ℝ (Fin d)) p.1 ^ (2 : ℝ) +
        edist (0 : EuclideanSpace ℝ (Fin d)) p.2 ^ (2 : ℝ)) ∂(μ.prod ν) :=
    lintegral_mono hle
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) x ^ (2 : ℝ)) := by fun_prop
  rw [lintegral_add_left hm1, ← lintegral_map hm0 measurable_fst,
    ← lintegral_map hm0 measurable_snd, Measure.map_fst_prod, Measure.map_snd_prod] at hmono
  simp only [measure_univ, one_smul] at hmono
  have hμ_fin : ∫⁻ x, edist (0 : EuclideanSpace ℝ (Fin d)) x ^ (2 : ℝ) ∂μ < ⊤ :=
    lt_top_iff_ne_top.mpr (by
      simpa using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) 0 μ).1 hμ)
  have hν_fin : ∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ) ∂ν < ⊤ :=
    lt_top_iff_ne_top.mpr (by
      simpa using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) 0 ν).1 hν)
  exact ne_of_lt (hmono.trans_lt (ENNReal.add_lt_top.2 ⟨hμ_fin, hν_fin⟩))

/-- The trivial backward martingale plan $\delta_{\mathbb{E}[\nu]} \otimes \nu \in \Gamma(\nu)$
certifying nonemptiness of $\Gamma(\nu)$ for every $\nu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
private lemma exists_backwardMartingalePlan {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν) :
    ∃ γ, IsBackwardMartingalePlan ν γ := by
  let mν : EuclideanSpace ℝ (Fin d) := ∫ y, y ∂ν
  let γ₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (Measure.dirac mν).prod ν
  have hγ₀_prob : IsProbabilityMeasure γ₀ := inferInstance
  have hγ₀_mom : TauCeti.HasFiniteMoment 2 γ₀ :=
    hasFiniteMoment_two_prod (TauCeti.hasFiniteMoment_dirac 2 mν) hν
  have hγ₀_snd : γ₀.map Prod.snd = ν := Measure.snd_prod
  have hγ₀_mart : IsMartingaleCoupling Prod.fst Prod.snd γ₀ := by
    have hfst_id : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) γ₀ :=
      (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
        hγ₀_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
        continuous_fst.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by simpa using norm_fst_le p)
    have hsnd_id : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) γ₀ :=
      (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
        hγ₀_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
        continuous_snd.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by simpa using norm_snd_le p)
    refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
      ⟨inferInstance, measurable_fst, hfst_id, hsnd_id, fun s hs ↦ ?_⟩
    have hpre : (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) ⁻¹' s = s ×ˢ Set.univ := by ext; simp
    rw [hpre,
      MeasureTheory.setIntegral_prod (f := fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p.1) hfst_id.integrableOn,
      MeasureTheory.setIntegral_prod (f := fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p.2) hsnd_id.integrableOn]
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    change ∫ x in s, x ∂(Measure.dirac mν) = ((Measure.dirac mν).restrict s).real univ • mν
    by_cases hm : mν ∈ s
    · have hres : (Measure.dirac mν).restrict s = Measure.dirac mν :=
        Measure.ext fun A hA ↦ by
          rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hs),
            Measure.dirac_apply' _ hA]
          by_cases hA_mem : mν ∈ A <;> simp [hA_mem, hm]
      rw [hres, integral_dirac, probReal_univ, one_smul]
    · rw [Measure.restrict_eq_zero.mpr (by simp [Measure.dirac_apply' _ hs, hm]),
        integral_zero_measure]
      simp
  exact ⟨γ₀, hγ₀_prob, hγ₀_mom, hγ₀_snd, hγ₀_mart⟩

/-- Existence of an optimal primal plan $\gamma \in \Gamma(\nu)$ for `\eqref{eq:4}` by
$\mathcal{W}_2$-compactness (Lemma 2) and quadratic-growth continuity. -/
theorem exists_optimal_backwardMartingalePlan
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (_hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    ∃ γ, IsBackwardMartingalePlan ν γ ∧
      ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ := by
  let νW : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    TauCeti.WassersteinSpace.mk ⟨ν, inferInstance⟩ hν
  have hνW_coe : ((νW : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = ν := by
    have h1 : (νW : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = ⟨ν, inferInstance⟩ :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h1]; rfl
  let D := {γW : TauCeti.WassersteinSpace 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
    ∃ ν' ∈ ({νW} : Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))),
      IsBackwardMartingalePlan
        ((ν' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
        ((γW : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
  have hD_comp : IsCompact D :=
    isCompact_iUnion_backwardMartingalePlans {νW} isCompact_singleton
  obtain ⟨γ₀, hγ₀⟩ := exists_backwardMartingalePlan hν
  let γ₀W : TauCeti.WassersteinSpace 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    TauCeti.WassersteinSpace.mk ⟨γ₀, hγ₀.isProbabilityMeasure⟩ hγ₀.hasFiniteMoment
  have hγ₀W_coe : ((γ₀W : ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = γ₀ := by
    have h1 : (γ₀W : ProbabilityMeasure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        ⟨γ₀, hγ₀.isProbabilityMeasure⟩ :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h1]; rfl
  have hD_ne : D.Nonempty := ⟨γ₀W, νW, mem_singleton νW, by rwa [hνW_coe, hγ₀W_coe]⟩
  let obj : TauCeti.WassersteinSpace 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun γW ↦
    primalValue S ((γW : ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
  have hobj_cont : Continuous obj := by
    rw [continuous_iff_seqContinuous]
    intro γs γ_lim hlim
    simp only [obj, primalValue_def]
    refine tendsto_const_nhds.mul ?_
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      S.toEuclideanLin.toContinuousLinearMap
    refine MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace (p := 2) (by norm_num)
      hlim 0 (q := 2) (C := ‖L‖) (by norm_num) (by norm_num)
      ((continuous_pseudoInner S).comp (continuous_fst.prodMk continuous_snd)) fun p ↦ ?_
    rw [dist_zero_right, Real.rpow_two]
    have h1 := norm_pseudoInner_le S p.1 p.2
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have hprod : ‖p.1‖ * ‖p.2‖ ≤ 1 + ‖p‖ ^ 2 := by
      have hsq : ‖p.1‖ * ‖p.2‖ ≤ ‖p‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul hp1 hp2 (norm_nonneg p.2) (norm_nonneg p)
      linarith
    calc ‖pseudoInner S p.1 p.2‖
        ≤ ‖L‖ * ‖p.1‖ * ‖p.2‖ := h1
      _ = ‖L‖ * (‖p.1‖ * ‖p.2‖) := by ring
      _ ≤ ‖L‖ * (1 + ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left hprod (norm_nonneg L)
  obtain ⟨γ_optW, hγ_optW_mem, hγ_optW_max⟩ :=
    hD_comp.exists_isMaxOn hD_ne hobj_cont.continuousOn
  rcases hγ_optW_mem with ⟨ν', hν'_eq, hplan_opt⟩
  rw [mem_singleton_iff] at hν'_eq
  subst hν'_eq
  rw [hνW_coe] at hplan_opt
  let γ_opt := ((γ_optW : ProbabilityMeasure
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
  refine ⟨γ_opt, hplan_opt, fun γ' hγ' ↦ ?_⟩
  let γ'W : TauCeti.WassersteinSpace 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    TauCeti.WassersteinSpace.mk ⟨γ', hγ'.isProbabilityMeasure⟩ hγ'.hasFiniteMoment
  have hγ'W_coe : ((γ'W : ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = γ' := by
    have h1 : (γ'W : ProbabilityMeasure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        ⟨γ', hγ'.isProbabilityMeasure⟩ :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h1]; rfl
  have hγ'W_mem : γ'W ∈ D := ⟨νW, mem_singleton νW, by rwa [hνW_coe, hγ'W_coe]⟩
  have hle := hγ_optW_max hγ'W_mem
  simpa [obj, hγ'W_coe, γ_opt] using hle

/-- **Lemma 4 (`\label{lem:4}`, `\eqref{eq:8}`)**: For every $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, the primal problem `\eqref{eq:4}` and dual problem
`\eqref{eq:6}` have solutions $\gamma \in \Gamma(\nu)$ and $G \in \mathfrak{M}(S)$ with
identical values:
$$\max_{\gamma \in \Gamma(\nu)} \frac{1}{2} \int S(x, y)\,d\gamma =
  \min_{G \in \mathfrak{M}(S)} \int \psi_G(y)\,d\nu.$$ -/
theorem exists_optimal_primal_and_dual
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    ∃ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (G : Set (EuclideanSpace ℝ (Fin d))),
      IsBackwardMartingalePlan ν γ ∧
      IsMaximalSMonotone S G ∧
      (primalValue S γ : EReal) = dualValue S ν G ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ) ∧
      (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G') := by
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_backwardMartingalePlan hS hν
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun y ↦ {x | (x, y) ∈ γ.support}
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun y ↦
    ⨅ (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ B y),
      (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal))
  -- Single-point lower bound from Lemma 3 applied to δ_{(x, y)}
  have h_single : ∀ (y x : EuclideanSpace ℝ (Fin d)), x ∈ B y →
      (1 / 2 : ℝ) * pseudoSq S y ≤ pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x := by
    intro y x hx
    let η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := Measure.dirac (x, y)
    have hη_supp : η.support ⊆ γ.support := fun z hz ↦ by_contra fun hnot ↦ by
      refine Measure.subset_compl_support_of_isOpen γ.isClosed_support.isOpen_compl ?_ hnot hz
      dsimp [η]
      rw [Measure.dirac_apply' _ γ.isClosed_support.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show (x, y) ∈ γ.support from hx))]
    have hfo := first_order_optimality_condition hS hγ hγ_opt
      (TauCeti.hasFiniteMoment_dirac 2 (x, y)) hη_supp
    simpa [η, integral_dirac] using hfo
  have hf_ge_half : ∀ y, (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) ≤ f y := fun y ↦
    le_iInf fun x ↦ le_iInf fun hx ↦ EReal.coe_le_coe_iff.mpr (h_single y x hx)
  have hf_ne_bot : ∀ y, f y ≠ ⊥ := fun y hb ↦ by
    have h1 := hf_ge_half y
    rw [hb, le_bot_iff] at h1
    exact EReal.coe_ne_bot _ h1
  -- Finite-support Jensen inequality \eqref{eq:14}
  have hfin_supp : ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (((1 / 2 : ℝ) * pseudoSq S (∑ i, w i • z i) : ℝ) : EReal) ≤
        ∑ i, (w i : EReal) * f (z i) := by
    intro n _ w z hw hsum_w
    by_cases htop_ex : ∃ i, f (z i) = ⊤
    · obtain ⟨i, hi⟩ := htop_ex
      have hsum_top : ∑ j, (w j : EReal) * f (z j) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
          EReal.coe_mul_top_of_pos (hw i)]
        refine EReal.top_add_of_ne_bot ?_
        clear hi
        generalize hs_er : Finset.univ.erase i = s_er
        clear hs_er
        induction s_er using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine EReal.add_ne_bot_iff.mpr ⟨?_, ih⟩
          rcases eq_or_ne (f (z a)) ⊤ with hta | hta
          · rw [hta, EReal.coe_mul_top_of_pos (hw a)]; exact top_ne_bot
          · rw [← EReal.coe_toReal hta (hf_ne_bot (z a)), ← EReal.coe_mul]
            exact EReal.coe_ne_bot _
      rw [hsum_top]
      exact le_top
    push Not at htop_ex
    have h_eps : ∀ ε : ℝ, 0 < ε →
        (1 / 2 : ℝ) * pseudoSq S (∑ i, w i • z i) ≤
          (∑ i, w i * (f (z i)).toReal) + ε := by
      intro ε hε
      have hex_x : ∀ i : Fin n, ∃ xi ∈ B (z i),
          pseudoInner S xi (z i) - (1 / 2 : ℝ) * pseudoSq S xi < (f (z i)).toReal + ε := by
        intro i
        have hlt : f (z i) < (((f (z i)).toReal + ε : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal (htop_ex i) (hf_ne_bot (z i))]
          rw [EReal.coe_lt_coe_iff]
          linarith
        conv_lhs at hlt => dsimp [f]
        simp only [iInf_lt_iff] at hlt
        simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
        rcases hlt with ⟨xi, hxi, hlt_xi⟩
        exact ⟨xi, hxi, hlt_xi⟩
      choose x hxB hx_lt using hex_x
      let η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)
      have h_apply_sum : ∀ (s : Finset (Fin n))
          (A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
          (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) A =
            ∑ i ∈ s, (ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) A := by
        intro s A
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
      have hη_prob : IsProbabilityMeasure η := by
        refine ⟨?_⟩
        dsimp [η]
        rw [h_apply_sum Finset.univ Set.univ]
        simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw i).le, hsum_w, ENNReal.ofReal_one]
      have hη_mom : TauCeti.HasFiniteMoment 2 η := by
        refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          (by norm_num) (by norm_num)
          (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η).2 ?_
        have hlint_sum : ∀ (s : Finset (Fin n)),
            ∫⁻ p, edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) p ^
              (2 : ℝ≥0∞).toReal
              ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) < ⊤ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, lintegral_add_measure]
            refine ENNReal.add_lt_top.2 ⟨?_, ih⟩
            rw [lintegral_smul_measure, lintegral_dirac]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
        exact ne_of_lt (hlint_sum Finset.univ)
      have hη_supp : η.support ⊆ γ.support := fun p hp ↦ by_contra fun hnot ↦ by
        refine Measure.subset_compl_support_of_isOpen γ.isClosed_support.isOpen_compl ?_ hnot hp
        dsimp [η]
        rw [h_apply_sum Finset.univ γ.supportᶜ]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [smul_apply, Measure.dirac_apply' _ γ.isClosed_support.measurableSet.compl,
          Set.indicator_of_notMem
            (Set.notMem_compl_iff.mpr (show (x i, z i) ∈ γ.support from hxB i)),
          smul_eq_mul, mul_zero]
      have hfo := first_order_optimality_condition hS hγ hγ_opt hη_mom hη_supp
      have h_int_sum : ∀ (g_int : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) (s : Finset (Fin n)),
          ∫ p, g_int p ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) =
            ∑ i ∈ s, w i • g_int (x i, z i) := by
        intro g_int s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          have hint_a : Integrable g_int
              (ENNReal.ofReal (w a) • Measure.dirac (x a, z a)) :=
            (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
          have hint_t : Integrable g_int
              (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) := by
            clear hint_a ih ha a
            induction t using Finset.induction_on with
            | empty => simp [integrable_zero_measure]
            | insert b u hb ihu =>
              rw [Finset.sum_insert hb]
              exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
                ihu
          rw [Finset.sum_insert ha, integral_add_measure hint_a hint_t,
            ih, Finset.sum_insert ha, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (hw a).le]
      have h_int_real_sum : ∀ (g_int : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
          (s : Finset (Fin n)),
          ∫ p, g_int p ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) =
            ∑ i ∈ s, w i * g_int (x i, z i) := by
        intro g_int s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          have hint_a : Integrable g_int
              (ENNReal.ofReal (w a) • Measure.dirac (x a, z a)) :=
            (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
          have hint_t : Integrable g_int
              (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i, z i)) := by
            clear hint_a ih ha a
            induction t using Finset.induction_on with
            | empty => simp [integrable_zero_measure]
            | insert b u hb ihu =>
              rw [Finset.sum_insert hb]
              exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
                ihu
          rw [Finset.sum_insert ha, integral_add_measure hint_a hint_t,
            ih, Finset.sum_insert ha, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (hw a).le, smul_eq_mul]
      have h_mean : ∫ p, p.2 ∂η = ∑ i : Fin n, w i • z i := h_int_sum Prod.snd Finset.univ
      have h_lhs_int :
          ∫ p, (pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) ∂η =
            ∑ i : Fin n, w i * (pseudoInner S (x i) (z i) - (1 / 2 : ℝ) * pseudoSq S (x i)) :=
        h_int_real_sum _ Finset.univ
      rw [h_mean, h_lhs_int] at hfo
      have hsum_lt :
          ∑ i : Fin n, w i * (pseudoInner S (x i) (z i) - (1 / 2 : ℝ) * pseudoSq S (x i)) ≤
            ∑ i : Fin n, w i * ((f (z i)).toReal + ε) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_lt i).le (hw i).le
      have hsum_rhs : ∑ i : Fin n, w i * ((f (z i)).toReal + ε) =
          (∑ i : Fin n, w i * (f (z i)).toReal) + ε := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w, one_mul]
      linarith
    have hreal_le : (1 / 2 : ℝ) * pseudoSq S (∑ i, w i • z i) ≤
        ∑ i, w i * (f (z i)).toReal :=
      le_of_forall_pos_le_add fun ε hε ↦ h_eps ε hε
    have hcast := EReal.coe_le_coe_iff.mpr hreal_le
    refine hcast.trans (le_of_eq ?_)
    have hsum_cast : ∀ (s : Finset (Fin n)),
        (((∑ i ∈ s, w i * (f (z i)).toReal : ℝ) : EReal)) =
          ∑ i ∈ s, (w i : EReal) * f (z i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]
        conv_rhs => rw [← EReal.coe_toReal (htop_ex a) (hf_ne_bot (z a)), ← EReal.coe_mul]
    exact hsum_cast Finset.univ
  -- Apply Theorem 13 to obtain G ∈ M(S) with ψ_G ≤ f
  have h13 : ((∀ x, f x ≠ ⊥) ∧
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (((1 / 2 : ℝ) * pseudoSq S (∑ i, w i • z i) : ℝ) : EReal) ≤
          ∑ i, (w i : EReal) * f (z i)) ↔
      ∃ G : Set (EuclideanSpace ℝ (Fin d)),
        IsMaximalSMonotone S G ∧ ∀ x, fitzpatrickS S G x ≤ f x :=
    (tfae_forall_finSupp_ge_half_pseudoSq hS f).out 1 3
  obtain ⟨G, hG, hψ_le_f⟩ := h13.mp ⟨hf_ne_bot, hfin_supp⟩
  obtain ⟨⟨_, hlsc_ψ, hbot_ψ, hhalf_le_ψ⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  -- On supp(γ), ψ_G(y) ≤ S(x, y) - 1/2 S(x, x)
  have hsupp_bound : ∀ p ∈ γ.support,
      fitzpatrickS S G p.2 ≤
        (((pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal)) := by
    intro p hp
    have hle_iInf : f p.2 ≤
        (((pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal)) :=
      iInf_le_of_le p.1 (iInf_le _ hp)
    exact (hψ_le_f p.2).trans hle_iInf
  have hae_supp : ∀ᵐ p ∂γ, p ∈ γ.support := by
    rw [ae_iff]
    change γ γ.supportᶜ = 0
    exact MeasureTheory.Measure.measure_compl_support (μ := γ)
  have hae_fin_γ : ∀ᵐ p ∂γ, fitzpatrickS S G p.2 ≠ ⊤ := by
    filter_upwards [hae_supp] with p hp htop
    have hle := hsupp_bound p hp
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  have hae_fin_ν : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤ := by
    rw [← hγ.map_snd_eq]
    exact ae_map_iff measurable_snd.aemeasurable
      ((hlsc_ψ.measurable (measurableSet_singleton ⊤)).compl) |>.mpr hae_fin_γ
  -- Bridge dualValue S ν G to Bochner integral ∫ ψ_G dν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toReal
  have hae_g : (fun y ↦
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal) =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (g y) := by
    refine hae_fin_ν.mono fun y hy ↦ ?_
    have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
      (EReal.coe_toReal hy (hbot_ψ y)).symm
    dsimp [g]
    rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub]
    rfl
  have hint_xy := integrable_pseudoInner_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xx := integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_yy_γ := integrable_pseudoSq_snd_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_yy_ν : Integrable (fun y ↦ pseudoSq S y) ν := by
    rw [← hγ.map_snd_eq]
    exact (integrable_map_measure (continuous_pseudoSq S).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hint_yy_γ
  have hψ_meas : Measurable (fun y ↦ (fitzpatrickS S G y).toReal) :=
    hlsc_ψ.measurable.ereal_toReal
  have hint_ψ_γ : Integrable (fun p ↦ (fitzpatrickS S G p.2).toReal) γ := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |(1 / 2 : ℝ) * pseudoSq S p.2| +
          |pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1|) γ :=
      (hint_yy_γ.const_mul (1 / 2 : ℝ)).norm.add
        (hint_xy.sub (hint_xx.const_mul (1 / 2 : ℝ))).norm
    refine hdom.mono' (hψ_meas.comp measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hae_supp] with p hp
    have hlow : (1 / 2 : ℝ) * pseudoSq S p.2 ≤ (fitzpatrickS S G p.2).toReal := by
      have h1 := hhalf_le_ψ p.2
      have htop_p : fitzpatrickS S G p.2 ≠ ⊤ := fun ht ↦ by
        have hle := hsupp_bound p hp; rw [ht] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
      rw [← EReal.coe_toReal htop_p (hbot_ψ p.2), EReal.coe_le_coe_iff] at h1
      exact h1
    have hhigh : (fitzpatrickS S G p.2).toReal ≤
        pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 := by
      have h1 := hsupp_bound p hp
      have htop_p : fitzpatrickS S G p.2 ≠ ⊤ := fun ht ↦ by
        rw [ht] at h1; exact EReal.coe_ne_top _ (top_le_iff.mp h1)
      rw [← EReal.coe_toReal htop_p (hbot_ψ p.2), EReal.coe_le_coe_iff] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -|(1 / 2 : ℝ) * pseudoSq S p.2| ≤ (1 / 2 : ℝ) * pseudoSq S p.2 := neg_abs_le _
      have : 0 ≤ |pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1| := abs_nonneg _
      linarith
    · have : pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 ≤
          |pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1| := le_abs_self _
      have : 0 ≤ |(1 / 2 : ℝ) * pseudoSq S p.2| := abs_nonneg _
      linarith
  have hint_ψ_ν : Integrable (fun y ↦ (fitzpatrickS S G y).toReal) ν := by
    rw [← hγ.map_snd_eq]
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hint_ψ_γ
  have hint_g_ν : Integrable g ν := by
    have hae_eq : g =ᵐ[ν] fun y ↦ (fitzpatrickS S G y).toReal - (1 / 2 : ℝ) * pseudoSq S y := by
      refine hae_fin_ν.mono fun y hy ↦ ?_
      dsimp [g]
      conv_lhs =>
        rw [← EReal.coe_toReal hy (hbot_ψ y), ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
    exact (hint_ψ_ν.sub (hint_yy_ν.const_mul (1 / 2 : ℝ))).congr hae_eq.symm
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    rcases eq_or_ne (fitzpatrickS S G y) ⊤ with hyt | hyt
    · rw [hyt, ← EReal.coe_mul, EReal.top_sub_coe, EReal.toReal_top]
    · have h1 := hhalf_le_ψ y
      rw [← EReal.coe_toReal hyt (hbot_ψ y), EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hyt (hbot_ψ y), ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
      linarith
  have hdual_eq : dualValue S ν G = ((∫ y, (fitzpatrickS S G y).toReal ∂ν : ℝ) : EReal) := by
    rw [dualValue_def, lintegral_congr_ae hae_g,
      ← ofReal_integral_eq_lintegral_ofReal hint_g_ν (Filter.Eventually.of_forall hg_nonneg),
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hg_nonneg), ← EReal.coe_add]
    congr 1
    have hae_eq : g =ᵐ[ν] fun y ↦ (fitzpatrickS S G y).toReal - (1 / 2 : ℝ) * pseudoSq S y := by
      refine hae_fin_ν.mono fun y hy ↦ ?_
      dsimp [g]
      conv_lhs =>
        rw [← EReal.coe_toReal hy (hbot_ψ y), ← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
    rw [integral_congr_ae hae_eq,
      integral_sub hint_ψ_ν (hint_yy_ν.const_mul (1 / 2 : ℝ)), integral_const_mul]
    ring
  have hdual_le_primal : ∫ y, (fitzpatrickS S G y).toReal ∂ν ≤ primalValue S γ := by
    have hmap : ∫ y, (fitzpatrickS S G y).toReal ∂ν = ∫ p, (fitzpatrickS S G p.2).toReal ∂γ := by
      rw [← hγ.map_snd_eq, integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable]
    rw [hmap]
    have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) γ :=
      hint_xy.sub (hint_xx.const_mul (1 / 2 : ℝ))
    have hle_int := integral_mono_ae hint_ψ_γ hint_rhs (by
      filter_upwards [hae_supp] with p hp
      have h1 := hsupp_bound p hp
      have htop_p : fitzpatrickS S G p.2 ≠ ⊤ := fun ht ↦ by
        rw [ht] at h1; exact EReal.coe_ne_top _ (top_le_iff.mp h1)
      rw [← EReal.coe_toReal htop_p (hbot_ψ p.2), EReal.coe_le_coe_iff] at h1
      exact h1)
    rw [integral_sub hint_xy (hint_xx.const_mul (1 / 2 : ℝ)), integral_const_mul] at hle_int
    have hprimal1 := (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1
    simp only [primalValue_def] at hprimal1 ⊢
    linarith
  have hweak := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG
  rw [hdual_eq, EReal.coe_le_coe_iff] at hweak
  have heq_val : (primalValue S γ : EReal) = dualValue S ν G := by
    rw [hdual_eq, EReal.coe_eq_coe_iff]
    exact le_antisymm hweak hdual_le_primal
  refine ⟨γ, G, hγ, hG, heq_val, hγ_opt, fun G' hG' ↦ ?_⟩
  rw [← heq_val]
  exact primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG'

end StrongDualityAttainment

end Papers.arxiv_2209_04664
