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
public import PaperLib.Probability.ConvexOrder.MultidimStrassen

/-!
# Properties of Optimal Plans (Section 3)

This module formalizes Section 3 (`\label{sec:prop-an-optim}`) of Kramkov and Sîrbu
(`arXiv:2209.04664v1`):

- **Minimal support characterization (`sForwardGraph_eq_iUnion_support`)**:
  Theorem 2 (`\label{th:2}`): $\mathrm{graph}(Q_G) = \bigcup_{\gamma \in \Gamma_f(G)}
  \mathrm{supp}(\gamma)$, where $\Gamma_f(G)$ consists of finitely supported probability
  measures $\gamma$ on $\mathbb{R}^{2d}$ for which $\gamma$ and $G$ solve `\eqref{eq:4}` and
  `\eqref{eq:6}` with $\nu(dy) = \gamma(\mathbb{R}^d, dy)$.
- **Convex-order reformulation (`exists_optimal_convexOrder_and_tfae`,
  `unique_optimal_convexOrder_and_coupling_of_unique_plan`)**:
  Theorem 3 (`\label{th:3}`, `\eqref{eq:15}`) and Remark 2 (`\label{rem:2}`): via Strassen's
  theorem, maximizing $\frac{1}{2}\int S(x, x)\,d\mu$ over $\mu \prec_{\mathrm{conv}} \nu$ is
  equivalent to `\eqref{eq:4}`, and uniqueness of the optimal plan implies uniqueness of the
  optimal convex-order marginal and martingale coupling.
- **Unconstrained optimal transport (`optimal_backwardMartingalePlan_is_optimal_coupling`)**:
  Theorem 4 (`\label{th:4}`): an optimal plan $\gamma \in \Gamma(\nu)$ maximizes
  $\int S(x, y)\,d\pi$ over all couplings $\pi \in \Pi(\mu, \nu)$.
- **Dual uniqueness (`unique_dual_solution_on_support`)**:
  Theorem 5 (`\label{th:5}`): if $\mathrm{supp}(\nu)$ is bounded or convex, all optimal
  sets $G$ share the same Fitzpatrick function $\psi_G$ and intersection
  $G \cap \mathrm{supp}(\nu)$ on $\mathrm{supp}(\nu)$; in particular, if
  $\mathrm{supp}(\nu)$ is convex and $G \subseteq \mathrm{supp}(\nu)$, then $G$ is
  the unique optimal set.

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v1`), Section 3
(`\label{sec:prop-an-optim}`): Theorem 2 (`\label{th:2}`), Theorem 3 (`\label{th:3}`,
`\eqref{eq:15}`), Remark 2 (`\label{rem:2}`), Theorem 4 (`\label{th:4}`), and Theorem 5
(`\label{th:5}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### Minimal Support Characterization (Theorem 2, `\label{th:2}`) -/

section MinimalSupport

variable {d : ℕ}

/-- The family $\Gamma_f(G)$ of finitely supported probability measures $\gamma$ on
$\mathbb{R}^d \times \mathbb{R}^d$ such that $\gamma$ and $G$ solve `\eqref{eq:4}` and
`\eqref{eq:6}` for the second marginal $\nu(dy) = \gamma(\mathbb{R}^d, dy)$. -/
def finiteSupportOptimalPlans
    (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  {γ | IsProbabilityMeasure γ ∧ γ.support.Finite ∧
    IsBackwardMartingalePlan (γ.map Prod.snd) γ ∧
    (∀ γ', IsBackwardMartingalePlan (γ.map Prod.snd) γ' →
      primalValue S γ' ≤ primalValue S γ) ∧
    (∀ G', IsMaximalSMonotone S G' →
      dualValue S (γ.map Prod.snd) G ≤ dualValue S (γ.map Prod.snd) G')}

/-- Finite second moment of the pushforward under `Prod.fst` or `Prod.snd` of a measure on
$\mathbb{R}^d \times \mathbb{R}^d$ with finite second moment. -/
private lemma hasFiniteMoment_two_map_fst
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.HasFiniteMoment 2 γ) :
    TauCeti.HasFiniteMoment 2 (γ.map Prod.fst) := by
  have : IsProbabilityMeasure (γ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin d)) (γ.map Prod.fst)).2 ?_
  rw [lintegral_map (by fun_prop) measurable_fst]
  have hγ_lt : ∫⁻ p, edist ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) p ^
      (2 : ℝ≥0∞).toReal ∂γ < ⊤ :=
    lt_top_iff_ne_top.mpr ((TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (by norm_num) (by norm_num)
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) γ).1 hγ)
  refine ne_of_lt ((lintegral_mono fun p ↦ ?_).trans_lt hγ_lt)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Prod.edist_eq]
  exact pow_le_pow_left' (le_max_left _ _) 2

/-- Finite second moment of the second marginal of a measure on $\mathbb{R}^d \times \mathbb{R}^d$
with finite second moment. -/
private lemma hasFiniteMoment_two_map_snd
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.HasFiniteMoment 2 γ) :
    TauCeti.HasFiniteMoment 2 (γ.map Prod.snd) := by
  have : IsProbabilityMeasure (γ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin d)) (γ.map Prod.snd)).2 ?_
  rw [lintegral_map (by fun_prop) measurable_snd]
  have hγ_lt : ∫⁻ p, edist ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) p ^
      (2 : ℝ≥0∞).toReal ∂γ < ⊤ :=
    lt_top_iff_ne_top.mpr ((TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (by norm_num) (by norm_num)
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) γ).1 hγ)
  refine ne_of_lt ((lintegral_mono fun p ↦ ?_).trans_lt hγ_lt)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Prod.edist_eq]
  exact pow_le_pow_left' (le_max_right _ _) 2

/-- **Theorem 2 (`\label{th:2}`)**: Let $S \in \mathcal{S}^d_m$ and $G \in \mathfrak{M}(S)$. Then
$$\mathrm{graph}(Q_G) = \bigcup_{\gamma \in \Gamma_f(G)} \mathrm{supp}(\gamma),$$
where $\Gamma_f(G)$ is the family of finitely supported probability measures $\gamma$ on
$\mathbb{R}^{2d}$ such that $\gamma$ and $G$ solve `\eqref{eq:4}` and `\eqref{eq:6}` for
$\nu(dy) = \gamma(\mathbb{R}^d, dy)$. -/
theorem sForwardGraph_eq_iUnion_support
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    sForwardGraph S G = ⋃ γ ∈ finiteSupportOptimalPlans S G, γ.support := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hxG, huQ⟩
    obtain ⟨v, t, ⟨ht0, ht1⟩, hconv, huP, hvP⟩ :=
      (mem_sForwardSet_iff_exists_openSegment hS.isSymm hG.isSMonotone hxG).mp huQ
    have hvQ : v ∈ sForwardSet S G p.1 :=
      (mem_sForwardSet_iff_exists_openSegment hS.isSymm hG.isSMonotone hxG).mpr
        ⟨p.2, 1 - t, ⟨sub_pos.mpr ht1, sub_lt_self 1 ht0⟩,
         by rw [sub_sub_cancel, add_comm]; exact hconv, hvP, huP⟩
    let w1 : ℝ := t
    let w2 : ℝ := 1 - t
    have hw1 : 0 < w1 := ht0
    have hw2 : 0 < w2 := sub_pos.mpr ht1
    let γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      ENNReal.ofReal w1 • Measure.dirac (p.1, p.2) + ENNReal.ofReal w2 • Measure.dirac (p.1, v)
    have hγ_prob : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      dsimp [γ]
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hw1.le hw2.le]
      have : w1 + w2 = 1 := by dsimp [w1, w2]; ring
      rw [this, ENNReal.ofReal_one]
    have hγ_supp_sub : γ.support ⊆ {(p.1, p.2), (p.1, v)} := by
      intro q hq
      by_contra hnot
      have hopen : IsOpen ({(p.1, p.2), (p.1, v)} :
          Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))ᶜ :=
        (Set.toFinite _).isClosed.isOpen_compl
      have hzero : γ ({(p.1, p.2), (p.1, v)} :
          Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
        dsimp [γ]
        rw [add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ hopen.measurableSet,
          Measure.dirac_apply' _ hopen.measurableSet]
        have h1 : (p.1, p.2) ∉ ({(p.1, p.2), (p.1, v)} :
            Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))ᶜ := by simp
        have h2 : (p.1, v) ∉ ({(p.1, p.2), (p.1, v)} :
            Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))ᶜ := by simp
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_eq_mul, smul_eq_mul,
          mul_zero, mul_zero, add_zero]
      exact Measure.subset_compl_support_of_isOpen hopen hzero hnot hq
    have hγ_fin_supp : γ.support.Finite := (Set.toFinite _).subset hγ_supp_sub
    have hp_mem_supp : p ∈ γ.support := by
      by_contra hnot
      have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal w1 := ENNReal.ofReal_pos.mpr hw1
      have hleU : ENNReal.ofReal w1 ≤ γ γ.supportᶜ := by
        dsimp [γ]
        rw [add_apply, smul_apply,
          Measure.dirac_apply' _ γ.isClosed_support.measurableSet.compl,
          Set.indicator_of_mem hnot, Pi.one_apply, smul_eq_mul, mul_one]
        exact le_self_add
      rw [MeasureTheory.Measure.measure_compl_support (μ := γ)] at hleU
      exact not_lt_of_ge hleU hpos1
    have hγ_mom : TauCeti.HasFiniteMoment 2 γ := by
      refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
        ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) γ).2 ?_
      dsimp [γ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      exact ne_of_lt (ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (edist_ne_top _ _)),
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (edist_ne_top _ _))⟩)
    have hγ_mart : IsMartingaleCoupling Prod.fst Prod.snd γ := by
      have hfst_id : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) γ :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hγ_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_fst.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by simpa using norm_fst_le q)
      have hsnd_id : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) γ :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hγ_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_snd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by simpa using norm_snd_le q)
      refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
        ⟨inferInstance, measurable_fst, hfst_id, hsnd_id, fun s hs ↦ ?_⟩
      have hint_w1 : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal w1 • Measure.dirac (p.1, p.2)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint_w2 : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal w2 • Measure.dirac (p.1, v)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint2_w1 : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal w1 • Measure.dirac (p.1, p.2)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint2_w2 : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal w2 • Measure.dirac (p.1, v)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hpre_eq : (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) ⁻¹' s = {q | q.1 ∈ s} := rfl
      rw [hpre_eq]
      dsimp [γ]
      simp only [Measure.restrict_add, Measure.restrict_smul]
      rw [integral_add_measure
          (by rw [← Measure.restrict_smul]; exact hint_w1.integrableOn)
          (by rw [← Measure.restrict_smul]; exact hint_w2.integrableOn),
        integral_add_measure
          (by rw [← Measure.restrict_smul]; exact hint2_w1.integrableOn)
          (by rw [← Measure.restrict_smul]; exact hint2_w2.integrableOn),
        integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_smul_measure]
      simp only [ENNReal.toReal_ofReal hw1.le, ENNReal.toReal_ofReal hw2.le]
      by_cases hps : p.1 ∈ s
      · have hdir1 : (Measure.dirac (p.1, p.2)).restrict {q | q.1 ∈ s} =
            Measure.dirac (p.1, p.2) :=
          Measure.ext fun A hA ↦ by
            rw [Measure.restrict_apply hA, Measure.dirac_apply, Measure.dirac_apply]
            by_cases hA_mem : (p.1, p.2) ∈ A <;> simp [hA_mem, hps]
        have hdir2 : (Measure.dirac (p.1, v)).restrict {q | q.1 ∈ s} =
            Measure.dirac (p.1, v) :=
          Measure.ext fun A hA ↦ by
            rw [Measure.restrict_apply hA, Measure.dirac_apply, Measure.dirac_apply]
            by_cases hA_mem : (p.1, v) ∈ A <;> simp [hA_mem, hps]
        rw [hdir1, hdir2, integral_dirac, integral_dirac, integral_dirac, integral_dirac]
        have hwsum : w1 + w2 = 1 := by dsimp [w1, w2]; ring
        calc w1 • p.1 + w2 • p.1 = (w1 + w2) • p.1 := (add_smul w1 w2 p.1).symm
          _ = p.1 := by rw [hwsum, one_smul]
          _ = w1 • p.2 + w2 • v := hconv
      · have hdir1 : (Measure.dirac (p.1, p.2)).restrict {q | q.1 ∈ s} = 0 :=
          Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply]; simp [hps])
        have hdir2 : (Measure.dirac (p.1, v)).restrict {q | q.1 ∈ s} = 0 :=
          Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply]; simp [hps])
        rw [hdir1, hdir2, integral_zero_measure, integral_zero_measure, smul_zero, smul_zero,
          add_zero]
    have hγ_plan : IsBackwardMartingalePlan (γ.map Prod.snd) γ :=
      ⟨hγ_prob, hγ_mom, rfl, hγ_mart⟩
    have hae_fwd : ∀ᵐ q ∂γ, q.1 ∈ G ∧ q.2 ∈ sForwardSet S G q.1 := by
      have hae_supp : ∀ᵐ q ∂γ, q ∈ γ.support := by
        rw [ae_iff]
        change γ γ.supportᶜ = 0
        exact MeasureTheory.Measure.measure_compl_support (μ := γ)
      refine hae_supp.mono fun q hq ↦ ?_
      rcases hγ_supp_sub hq with rfl | rfl
      · exact ⟨hxG, huQ⟩
      · exact ⟨hxG, hvQ⟩
    have hν_prob : IsProbabilityMeasure (γ.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hν_mom : TauCeti.HasFiniteMoment 2 (γ.map Prod.snd) := hasFiniteMoment_two_map_snd hγ_mom
    have h31 : (∀ᵐ q ∂γ, q.1 ∈ G ∧ q.2 ∈ sForwardSet S G q.1) ↔
        ((∀ γ', IsBackwardMartingalePlan (γ.map Prod.snd) γ' →
          primalValue S γ' ≤ primalValue S γ) ∧
        (∀ G', IsMaximalSMonotone S G' →
          dualValue S (γ.map Prod.snd) G ≤ dualValue S (γ.map Prod.snd) G')) :=
      (backward_martingale_duality_tfae hS hν_mom hγ_plan hG).out 3 1
    obtain ⟨hγ_opt, hG_opt⟩ := h31.mp hae_fwd
    exact ⟨γ, ⟨hγ_prob, hγ_fin_supp, hγ_plan, hγ_opt, hG_opt⟩, hp_mem_supp⟩
  · rintro ⟨γ, ⟨hγ_prob, hγ_fin_supp, hγ_plan, hγ_opt, hG_opt⟩, hp_supp⟩
    have hν_prob : IsProbabilityMeasure (γ.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hν_mom : TauCeti.HasFiniteMoment 2 (γ.map Prod.snd) :=
      hasFiniteMoment_two_map_snd hγ_plan.hasFiniteMoment
    have h13 : ((∀ γ', IsBackwardMartingalePlan (γ.map Prod.snd) γ' →
          primalValue S γ' ≤ primalValue S γ) ∧
        (∀ G', IsMaximalSMonotone S G' →
          dualValue S (γ.map Prod.snd) G ≤ dualValue S (γ.map Prod.snd) G')) ↔
        ∀ᵐ q ∂γ, q.1 ∈ G ∧ q.2 ∈ sForwardSet S G q.1 :=
      (backward_martingale_duality_tfae hS hν_mom hγ_plan hG).out 1 3
    have hae_fwd := h13.mp ⟨hγ_opt, hG_opt⟩
    by_contra hnot
    let U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (γ.support \ {p})ᶜ
    have hU_open : IsOpen U := (hγ_fin_supp.sdiff.isClosed).isOpen_compl
    have hpU : p ∈ U := by simp [U]
    have hγU_ne : γ U ≠ 0 := fun h0 ↦
      Measure.subset_compl_support_of_isOpen hU_open h0 hpU hp_supp
    have hpos : 0 < γ {p} := by
      by_contra hle0
      have h0 : γ {p} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
      have hsubU : U ⊆ {p} ∪ γ.supportᶜ := by
        intro q hq
        by_cases hqp : q = p
        · exact Or.inl hqp
        · right
          intro hq_supp
          exact hq ⟨hq_supp, hqp⟩
      have hγU_zero : γ U = 0 :=
        measure_mono_null hsubU
          (measure_union_null h0 (MeasureTheory.Measure.measure_compl_support (μ := γ)))
      exact hγU_ne hγU_zero
    have hnull_compl : γ (sForwardGraph S G)ᶜ = 0 := ae_iff.mp hae_fwd
    have hsub_compl : ({p} : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ⊆
        (sForwardGraph S G)ᶜ := by
      intro q hq hmem
      rw [Set.mem_singleton_iff] at hq
      exact hnot (hq ▸ hmem)
    exact (pos_iff_ne_zero.mp hpos) (measure_mono_null hsub_compl hnull_compl)

end MinimalSupport

/-! ### Convex-Order Reformulation and Unconstrained Transport (Theorems 3–4, Remark 2) -/

section ConvexOrderAndTransport

variable {d : ℕ}

/-- First-marginal pushforward identity for a coupling `TauCeti.IsCoupling π μ ν`. -/
private lemma isCoupling_map_fst
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π μ ν) :
    π.map Prod.fst = μ :=
  hπ.1

/-- Second-marginal pushforward identity for a coupling `TauCeti.IsCoupling π μ ν`. -/
private lemma isCoupling_map_snd
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π μ ν) :
    π.map Prod.snd = ν :=
  hπ.2

/-- Any coupling `π` of probability measures `μ` and `ν` with finite second moments has finite
second moment on the product space. -/
private lemma hasFiniteMoment_two_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure π] (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.HasFiniteMoment 2 π := by
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) π).2 ?_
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
        (2 : ℝ≥0∞).toReal ∂π ≤
      ∫⁻ p, (edist (0 : EuclideanSpace ℝ (Fin d)) p.1 ^ (2 : ℝ) +
        edist (0 : EuclideanSpace ℝ (Fin d)) p.2 ^ (2 : ℝ)) ∂π :=
    lintegral_mono hle
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) x ^ (2 : ℝ)) := by fun_prop
  rw [lintegral_add_left hm1, ← lintegral_map hm0 measurable_fst,
    ← lintegral_map hm0 measurable_snd, isCoupling_map_fst hπ, isCoupling_map_snd hπ] at hmono
  have hμ_fin : ∫⁻ x, edist (0 : EuclideanSpace ℝ (Fin d)) x ^ (2 : ℝ) ∂μ < ⊤ :=
    lt_top_iff_ne_top.mpr (by
      simpa using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) 0 μ).1 hμ)
  have hν_fin : ∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ) ∂ν < ⊤ :=
    lt_top_iff_ne_top.mpr (by
      simpa using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) 0 ν).1 hν)
  exact ne_of_lt (hmono.trans_lt (ENNReal.add_lt_top.2 ⟨hμ_fin, hν_fin⟩))

/-- Promote a transport-plan martingale coupling `IsMartingaleCouplingMeasure γ μ ν` between
second-moment probability measures to a backward martingale plan `IsBackwardMartingalePlan ν γ`. -/
private lemma isBackwardMartingalePlan_of_isMartingaleCouplingMeasure
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : ProbabilityTheory.IsMartingaleCouplingMeasure γ μ ν) :
    IsBackwardMartingalePlan ν γ := by
  obtain ⟨hcoupl, hmart⟩ := isMartingaleCouplingMeasure_iff.mp hγ
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    have h1 : (γ.map Prod.snd) Set.univ = 1 := by
      rw [isCoupling_map_snd hcoupl]
      exact measure_univ
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ] at h1⟩
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← isCoupling_map_fst hcoupl]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  exact ⟨hγ_prob, hasFiniteMoment_two_of_isCoupling hμ hν hcoupl,
    isCoupling_map_snd hcoupl, hmart⟩

/-- Express a backward martingale plan as a transport-plan martingale coupling
`ProbabilityTheory.IsMartingaleCouplingMeasure γ (γ.map Prod.fst) ν`. -/
private lemma isMartingaleCouplingMeasure_of_isBackwardMartingalePlan
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    ProbabilityTheory.IsMartingaleCouplingMeasure γ (γ.map Prod.fst) ν :=
  isMartingaleCouplingMeasure_iff.mpr ⟨⟨rfl, hγ.map_snd_eq⟩, hγ.isMartingaleCoupling⟩

/-- Rewrite `primalValue S γ` as `(1 / 2) * ∫ x, pseudoSq S x ∂(γ.map Prod.fst)`. -/
private lemma primalValue_eq_half_integral_pseudoSq_map_fst
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    primalValue S γ = (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂(γ.map Prod.fst) := by
  rw [(primalValue_eq_half_integral_pseudoSq_fst hS hγ).1,
    integral_map measurable_fst.aemeasurable (continuous_pseudoSq S).aestronglyMeasurable]

/-- **Theorem 3 (`\label{th:3}`, `\eqref{eq:15}`)**: Let $S \in \mathcal{S}^d_m$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$. The convex-order optimization problem
$$\text{maximize} \quad \frac{1}{2} \int S(x, x)\,d\mu \quad \text{over} \quad
\mu \prec_{\mathrm{conv}} \nu$$
admits a solution. Moreover, for any $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ with
$\mu \prec_{\mathrm{conv}} \nu$, $G \in \mathfrak{M}(S)$, and $\gamma \in \Gamma(\nu)$ with
$x$-marginal $\mu$:
- `(a)` $\mu$ solves `\eqref{eq:15}` if and only if $\gamma$ is an optimal plan for `\eqref{eq:4}`;
- `(b)` $\mu$ solves `\eqref{eq:15}` and $G$ is an optimal set for `\eqref{eq:6}` if and only if
  $\mathrm{dualValue}(S, \nu, G) = \frac{1}{2}\int S(x, x)\,d\mu$, in which case
  $\mathrm{supp}(\mu) \subseteq G$. -/
theorem exists_optimal_convexOrder_and_tfae
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    (∃ μ₀ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ₀ ∧ TauCeti.HasFiniteMoment 2 μ₀ ∧
      ProbabilityTheory.ConvexOrder μ₀ ν ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ → TauCeti.HasFiniteMoment 2 μ →
        ProbabilityTheory.ConvexOrder μ ν →
        (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ₀) ∧
    (∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ → ProbabilityTheory.ConvexOrder μ ν →
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))), IsMaximalSMonotone S G →
      ∀ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        IsBackwardMartingalePlan ν γ → γ.map Prod.fst = μ →
        ((∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
            IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
            ProbabilityTheory.ConvexOrder μ' ν →
            (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ) ↔
          (∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)) ∧
        (((∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
            IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
            ProbabilityTheory.ConvexOrder μ' ν →
            (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ) ∧
          (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G')) ↔
          dualValue S ν G = (((1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ : ℝ) : EReal)) ∧
        (dualValue S ν G = (((1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ : ℝ) : EReal) →
          μ.support ⊆ G)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ₀, hγ₀, hγ₀_opt⟩ := exists_optimal_backwardMartingalePlan hS hν
    have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
    let μ₀ := γ₀.map Prod.fst
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have hμ₀_mom : TauCeti.HasFiniteMoment 2 μ₀ := hasFiniteMoment_two_map_fst hγ₀.hasFiniteMoment
    have hμ₀_cx : ProbabilityTheory.ConvexOrder μ₀ ν :=
      (isMartingaleCouplingMeasure_of_isBackwardMartingalePlan hγ₀).convexOrder
    refine ⟨μ₀, hμ₀_prob, hμ₀_mom, hμ₀_cx, fun μ _ hμ hcx ↦ ?_⟩
    obtain ⟨γ, hγ_mc⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hcx
    have hγ := isBackwardMartingalePlan_of_isMartingaleCouplingMeasure hν hμ hγ_mc
    have hval := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ
    have hval₀ := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ₀
    rw [isCoupling_map_fst (isMartingaleCouplingMeasure_iff.mp hγ_mc).1] at hval
    rw [← hval, ← hval₀]
    exact hγ₀_opt γ hγ
  · intro μ _ hμ _ G hG γ hγ hγ_fst
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hval_γ : primalValue S γ = (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ := by
      have h1 := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ
      rwa [hγ_fst] at h1
    have h_part_a :
        (∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
          IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
          ProbabilityTheory.ConvexOrder μ' ν →
          (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ) ↔
        (∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ) := by
      refine ⟨fun hμ_opt γ' hγ' ↦ ?_, fun hγ_opt μ' _ hμ' hcx' ↦ ?_⟩
      · have : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure
        let μ' := γ'.map Prod.fst
        have hμ'_prob : IsProbabilityMeasure μ' :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
        have hμ'_mom : TauCeti.HasFiniteMoment 2 μ' :=
          hasFiniteMoment_two_map_fst hγ'.hasFiniteMoment
        have hμ'_cx : ProbabilityTheory.ConvexOrder μ' ν :=
          (isMartingaleCouplingMeasure_of_isBackwardMartingalePlan hγ').convexOrder
        have hval' := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ'
        rw [hval', hval_γ]
        exact hμ_opt μ' hμ'_prob hμ'_mom hμ'_cx
      · obtain ⟨γ', hγ'_mc⟩ :=
          ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hcx'
        have hγ' := isBackwardMartingalePlan_of_isMartingaleCouplingMeasure hν hμ' hγ'_mc
        have hval' := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ'
        rw [isCoupling_map_fst (isMartingaleCouplingMeasure_iff.mp hγ'_mc).1] at hval'
        rw [← hval', ← hval_γ]
        exact hγ_opt γ' hγ'
    have h_part_b :
        ((∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
            IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
            ProbabilityTheory.ConvexOrder μ' ν →
            (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ) ∧
          (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G')) ↔
        dualValue S ν G = (((1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ : ℝ) : EReal) := by
      rw [h_part_a, ← hval_γ]
      refine ⟨fun ⟨hγ_opt, hG_opt⟩ ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨γ₀, G₀, hγ₀, hG₀, heq₀, _, _⟩ := exists_optimal_primal_and_dual hS hν
        have h1 : (primalValue S γ₀ : EReal) ≤ (primalValue S γ : EReal) :=
          EReal.coe_le_coe_iff.mpr (hγ_opt γ₀ hγ₀)
        have h2 : dualValue S ν G ≤ dualValue S ν G₀ := hG_opt G₀ hG₀
        have h3 := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG
        rw [← heq₀] at h2
        exact (le_antisymm h3 (h2.trans h1)).symm
      · refine ⟨fun γ' hγ' ↦ ?_, fun G' hG' ↦ ?_⟩
        · have hle := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ' hG
          rw [heq, EReal.coe_le_coe_iff] at hle
          exact hle
        · have hle := primalValue_le_dualValue_of_isMaximalSMonotone hS hν hγ hG'
          rwa [heq]
    refine ⟨h_part_a, h_part_b, fun heq ↦ ?_⟩
    obtain ⟨hμ_opt, hG_opt⟩ := h_part_b.mpr heq
    have hγ_opt := h_part_a.mp hμ_opt
    have h13 : ((∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ) ∧
        (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G')) ↔
        ∀ᵐ p ∂γ, p.1 ∈ G ∧ p.2 ∈ sForwardSet S G p.1 :=
      (backward_martingale_duality_tfae hS hν hγ hG).out 1 3
    have hae_fwd := h13.mp ⟨hγ_opt, hG_opt⟩
    have hnull_G : μ Gᶜ = 0 := by
      rw [← hγ_fst, Measure.map_apply measurable_fst hG.isClosed.measurableSet.compl]
      exact measure_mono_null
        (show Prod.fst ⁻¹' Gᶜ ⊆ {p | ¬(p.1 ∈ G ∧ p.2 ∈ sForwardSet S G p.1)} from
          fun p hp hmem ↦ hp hmem.1)
        (ae_iff.mp hae_fwd)
    exact fun x hx ↦ by_contra fun hnot ↦
      Measure.subset_compl_support_of_isOpen hG.isClosed.isOpen_compl hnull_G hnot hx

/-- **Remark 2 (`\label{rem:2}`)**: If `\eqref{eq:4}` admits a unique optimal plan
$\gamma \in \Gamma(\nu)$, then its $x$-marginal $\mu(dx) = \gamma(dx, \mathbb{R}^d)$ is the
unique solution to `\eqref{eq:15}` and $\gamma$ is the unique martingale coupling between $\mu$
and $\nu$. -/
theorem unique_optimal_convexOrder_and_coupling_of_unique_plan
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    (hγ_opt : ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)
    (hγ_uniq : ∀ γ', IsBackwardMartingalePlan ν γ' →
      primalValue S γ ≤ primalValue S γ' → γ' = γ) :
    let μ := γ.map Prod.fst
    (∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
      ProbabilityTheory.ConvexOrder μ' ν →
      (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ) ∧
    (∀ μ' : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ' → TauCeti.HasFiniteMoment 2 μ' →
      ProbabilityTheory.ConvexOrder μ' ν →
      (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ ≤ (1 / 2 : ℝ) * ∫ x, pseudoSq S x ∂μ' →
      μ' = μ) ∧
    (∀ ρ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ProbabilityTheory.IsMartingaleCouplingMeasure ρ μ ν → ρ = γ) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μ := γ.map Prod.fst
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_two_map_fst hγ.hasFiniteMoment
  have hμ_cx : ProbabilityTheory.ConvexOrder μ ν :=
    (isMartingaleCouplingMeasure_of_isBackwardMartingalePlan hγ).convexOrder
  obtain ⟨_, G₀, _, hG₀, _, _, _⟩ := exists_optimal_primal_and_dual hS hν
  have hpart_a :=
    ((exists_optimal_convexOrder_and_tfae hS hν).2 μ hμ_mom hμ_cx G₀ hG₀ γ hγ rfl).1
  have hμ_opt := hpart_a.mpr hγ_opt
  refine ⟨hμ_opt, fun μ' hμ'_prob hμ'_mom hcx' hge' ↦ ?_, fun ρ hρ_mc ↦ ?_⟩
  · obtain ⟨ρ, hρ_mc⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hcx'
    have hρ := isBackwardMartingalePlan_of_isMartingaleCouplingMeasure hν hμ'_mom hρ_mc
    have hval_ρ := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hρ
    have hval_γ := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ
    have hρ_fst := isCoupling_map_fst (isMartingaleCouplingMeasure_iff.mp hρ_mc).1
    rw [hρ_fst] at hval_ρ
    have hρ_eq : ρ = γ := hγ_uniq ρ hρ (by linarith)
    rw [← hρ_fst, hρ_eq]
  · have hρ := isBackwardMartingalePlan_of_isMartingaleCouplingMeasure hν hμ_mom hρ_mc
    have hval_ρ := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hρ
    have hval_γ := primalValue_eq_half_integral_pseudoSq_map_fst hS.isSymm hγ
    rw [isCoupling_map_fst (isMartingaleCouplingMeasure_iff.mp hρ_mc).1] at hval_ρ
    exact hγ_uniq ρ hρ (by linarith)

/-- **Theorem 4 (`\label{th:4}`)**: Let $S \in \mathcal{S}^d_m$,
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, $\gamma$ be an optimal plan for `\eqref{eq:4}`, and $\mu$
be the $x$-marginal of $\gamma$. Then $\gamma$ maximizes $\int S(x, y)\,d\pi$ over all
couplings $\pi \in \Pi(\mu, \nu)$. -/
theorem optimal_backwardMartingalePlan_is_optimal_coupling
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    (hγ_opt : ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π (γ.map Prod.fst) ν) :
    ∫ p, pseudoInner S p.1 p.2 ∂π ≤ ∫ p, pseudoInner S p.1 p.2 ∂γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μ := γ.map Prod.fst
  have hπ1 : π.map Prod.fst = γ.map Prod.fst := isCoupling_map_fst hπ
  have hπ2 : π.map Prod.snd = ν := isCoupling_map_snd hπ
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_two_map_fst hγ.hasFiniteMoment
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h1 : (π.map Prod.fst) Set.univ = 1 := by
      rw [hπ1]
      exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ] at h1
  have hπ_mom : TauCeti.HasFiniteMoment 2 π := hasFiniteMoment_two_of_isCoupling hμ_mom hν hπ
  obtain ⟨γ₀, G, hγ₀, hG, _, hγ₀_opt, hG_opt⟩ := exists_optimal_primal_and_dual hS hν
  obtain ⟨⟨_, hlsc_ψ, hbot_ψ, _⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have hψ_meas : Measurable (fun y ↦ (fitzpatrickS S G y).toReal) :=
    hlsc_ψ.measurable.ereal_toReal
  have hsupp : ∀ p ∈ γ.support, p.1 ∈ sProj S G p.2 :=
    (optimal_iff_mem_sProj_support hS hν hγ hG).mp ⟨hγ_opt, hG_opt⟩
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
  have hint_xy_γ := integrable_pseudoInner_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xx_γ := integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xy_π := integrable_pseudoInner_of_hasFiniteMoment S hπ_mom
  have hint_xx_π := integrable_pseudoSq_fst_of_hasFiniteMoment S hπ_mom
  have hint_ψ_γ : Integrable (fun p ↦ (fitzpatrickS S G p.2).toReal) γ := by
    refine (hint_xy_γ.sub (hint_xx_γ.const_mul (1 / 2 : ℝ))).congr ?_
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
  have hint_ψ_π : Integrable (fun p ↦ (fitzpatrickS S G p.2).toReal) π := by
    rw [← hπ2] at hint_ψ_ν
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint_ψ_ν
  have hae_fin_π : ∀ᵐ p ∂π, fitzpatrickS S G p.2 ≠ ⊤ := by
    rw [← hπ2] at hae_fin_ν
    exact (ae_map_iff measurable_snd.aemeasurable
      ((hlsc_ψ.measurable (measurableSet_singleton ⊤)).compl)).mp hae_fin_ν
  have hae_mem_G_μ : ∀ᵐ x ∂(γ.map Prod.fst), x ∈ G := by
    rw [ae_iff]
    change (γ.map Prod.fst) Gᶜ = 0
    rw [Measure.map_apply measurable_fst hG.isClosed.measurableSet.compl]
    exact measure_mono_null
      (show Prod.fst ⁻¹' Gᶜ ⊆ {p | ¬p.1 ∈ sProj S G p.2} from
        fun p hp hmem ↦ hp (mem_sProj_iff.mp hmem).1)
      (ae_iff.mp hae_sproj)
  have hae_mem_G_π : ∀ᵐ p ∂π, p.1 ∈ G := by
    rw [← hπ1] at hae_mem_G_μ
    exact (ae_map_iff measurable_fst.aemeasurable
      hG.isClosed.measurableSet).mp hae_mem_G_μ
  have hae_fy_π : ∀ᵐ p ∂π,
      pseudoInner S p.1 p.2 ≤ (fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1 := by
    filter_upwards [hae_mem_G_π, hae_fin_π] with p hxG hfin2
    have hconj := ((mem_iff_subdifferential_fitzpatrickS hS hG p.1).out 1 5).mp hxG
    have hle : (((pseudoInner S p.1 p.2 : ℝ) : EReal)) - fitzpatrickS S G p.2 ≤
        fenchelConj (fitzpatrickS S G) (S.toEuclideanLin p.1) := by
      rw [fenchelConj_apply]
      refine le_trans ?_ (le_iSup (fun z ↦ (((⟪z, S.toEuclideanLin p.1⟫_ℝ : ℝ) : EReal)) -
        fitzpatrickS S G z) p.2)
      rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm p.2 p.1]
    rw [hconj, ← EReal.coe_toReal hfin2 (hbot_ψ p.2), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    linarith
  have hint_sum_π : ∫ p, ((fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1) ∂π =
      ∫ p, ((fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1) ∂γ := by
    rw [integral_add hint_ψ_π (hint_xx_π.const_mul (1 / 2 : ℝ)),
      integral_add hint_ψ_γ (hint_xx_γ.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
    have h1 : ∫ p, (fitzpatrickS S G p.2).toReal ∂π = ∫ p, (fitzpatrickS S G p.2).toReal ∂γ := by
      rw [← integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hψ_meas.aestronglyMeasurable,
        hπ2, hγ.map_snd_eq]
    have h2 : ∫ p, pseudoSq S p.1 ∂π = ∫ p, pseudoSq S p.1 ∂γ := by
      rw [← integral_map measurable_fst.aemeasurable (continuous_pseudoSq S).aestronglyMeasurable,
        ← integral_map measurable_fst.aemeasurable (continuous_pseudoSq S).aestronglyMeasurable,
        hπ1]
    rw [h1, h2]
  have hint_sum_γ : ∫ p, ((fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1) ∂γ =
      ∫ p, pseudoInner S p.1 p.2 ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_sproj, hae_fin_γ] with p hp hfin
    rw [mem_sProj_iff] at hp
    have h2 := hp.2
    rw [← EReal.coe_toReal hfin (hbot_ψ p.2), EReal.coe_eq_coe_iff,
      pseudoInner_symm hS.isSymm p.2 p.1] at h2
    linarith
  calc ∫ p, pseudoInner S p.1 p.2 ∂π
      ≤ ∫ p, ((fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1) ∂π :=
        integral_mono_ae hint_xy_π (hint_ψ_π.add (hint_xx_π.const_mul _)) hae_fy_π
    _ = ∫ p, ((fitzpatrickS S G p.2).toReal + (1 / 2 : ℝ) * pseudoSq S p.1) ∂γ := hint_sum_π
    _ = ∫ p, pseudoInner S p.1 p.2 ∂γ := hint_sum_γ

end ConvexOrderAndTransport

end Papers.arxiv_2209_04664
