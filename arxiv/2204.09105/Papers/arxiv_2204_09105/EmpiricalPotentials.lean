module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v2), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalSchroedinger
public import PaperLib.Probability.EmpiricalProcess.WeightedSmooth
public import Papers.arxiv_2204_09105.Basic

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences

/-!
# Canonical Empirical Potentials, Weighted Smooth Spaces, and Empirical Process Complexity

Formalization of canonical normalized optimal potential selectors, joint sample-space continuity of
empirical potentials and empirical entropic transportation costs, and the weighted smooth function
space $\mathcal{G}^s$ and empirical process $\mathbb{G}_n$ complexity bounds from Section 3.1
(`\eqref{DefinitionGs}`, , `\|\cdot\|_s`, `\|\cdot\|'_s`,
`sinkhornFINAL.tex:281–297`, `331–359`) of `arXiv:2204.09105v2`.

## Main declarations

- Canonical potential selectors and sample-space continuity:
  `Papers.arxiv_2204_09105.normalizedPotentialLeft`,
  `Papers.arxiv_2204_09105.normalizedPotentialRight`,
  `Papers.arxiv_2204_09105.eq_normalizedPotential_of_isNormalizedOptimalPotentialPair`,
  `Papers.arxiv_2204_09105.normalizedPotentialPair_spec`,
  `Papers.arxiv_2204_09105.normalizedPotential_rescaled_eq`,
  `Papers.arxiv_2204_09105.isEuclideanSubgaussian_empiricalMeasureOfFintype`,
  `Papers.arxiv_2204_09105.continuous_partialDeriv_empiricalPotential_oneSample`,
  `Papers.arxiv_2204_09105.continuous_partialDeriv_empiricalPotential_twoSample`,
  `Papers.arxiv_2204_09105.continuous_entropicCost_empirical_oneSample`,
  `Papers.arxiv_2204_09105.continuous_entropicCost_empirical_twoSample`.
- Weighted smooth class $\mathcal{G}^s(C)$, normed space $\mathcal{G}^s$, and empirical process
  $\mathbb{G}_n$:
  `Papers.arxiv_2204_09105.weightedClassGs`, `Papers.arxiv_2204_09105.weightedSpaceGs`,
  `Papers.arxiv_2204_09105.normGs`, `Papers.arxiv_2204_09105.dualNormGs`,
  `Papers.arxiv_2204_09105.empiricalProcessGn`,
  `Papers.arxiv_2204_09105.donsker_covering_bound`,
  `Papers.arxiv_2204_09105.unitBall_weightedSpaceGs_subset`,
  `Papers.arxiv_2204_09105.abs_empiricalProcessGn_le_dualNormGs_mul`,
  `Papers.arxiv_2204_09105.measurable_dualNormGs_empiricalProcessGn`,
  `Papers.arxiv_2204_09105.integral_dualNormGs_empiricalProcessGn_sq_le`.

## Source correspondence

- Rescaling and canonical potentials (`sinkhornFINAL.tex:205`, `236–238`, `422`):
  `normalizedPotentialLeft`, `normalizedPotentialRight`, `normalizedPotentialPair_spec`,
  `normalizedPotential_rescaled_eq`.
- `\eqref{DefinitionGs}`, , `\mathcal{G}^s`, `\|\cdot\|_s`, `\|\cdot\|'_s`
  (`sinkhornFINAL.tex:281–297`, `331–359`): `weightedClassGs`, `weightedSpaceGs`, `normGs`,
  `dualNormGs`, `empiricalProcessGn`, `donsker_covering_bound`,
  `unitBall_weightedSpaceGs_subset`, `abs_empiricalProcessGn_le_dualNormGs_mul`,
  `integral_dualNormGs_empiricalProcessGn_sq_le`.

## Formalization Notes

- In `\eqref{DefinitionGs}` and  (`sinkhornFINAL.tex:281–292`), the derivative
  clause $|\alpha| \le s$ is intended for $1 \le |\alpha| \le s$ (matching the norm definition on
  line 294), $L$ requires the positive exponent $e^{+\|X_i\|^2/(4 d \sigma^2)}$ rather than
  $e^{-\|X_i\|^2/(4 d \sigma^2)}$, and the covering bound scales in $C / \varepsilon$ with
  $s \ge 1$, $d \ge 1$, and $(1 + \sigma^{\max(3, s + 1)})^{d/s}$ (see `Counterexamples.lean` and
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Canonical Normalized Optimal Potential Selectors and Continuity -/

private def hasSmoothNormalizedPair {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ p : (EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) p.1 ∧ ContDiff ℝ (⊤ : ℕ∞) p.2 ∧
      IsNormalizedOptimalPotentialPair ε P Q p.1 p.2

/-- Canonical left normalized optimal potential $f^*_\varepsilon$ for $(P, Q)$
(`sinkhornFINAL.tex:236–238`), equal to `0` outside the domain where a smooth normalized optimal
pair exists. -/
def normalizedPotentialLeft {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact if h : hasSmoothNormalizedPair ε P Q then h.choose.1 else 0

/-- Canonical right normalized optimal potential $g^*_\varepsilon$ for $(P, Q)$
(`sinkhornFINAL.tex:236–238`), equal to `0` outside the domain where a smooth normalized optimal
pair exists. -/
def normalizedPotentialRight {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact if h : hasSmoothNormalizedPair ε P Q then h.choose.2 else 0

/-- Any pair satisfying `IsNormalizedOptimalPotentialPair` when a smooth normalized pair exists
agrees everywhere with `(normalizedPotentialLeft, normalizedPotentialRight)`. -/
theorem eq_normalizedPotential_of_isNormalizedOptimalPotentialPair {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfg : IsNormalizedOptimalPotentialPair ε P Q f g) :
    f = normalizedPotentialLeft ε P Q ∧ g = normalizedPotentialRight ε P Q := by
  classical
  have hex : hasSmoothNormalizedPair ε P Q := ⟨(f, g), hf, hg, hfg⟩
  have h1 : normalizedPotentialLeft ε P Q = hex.choose.1 := by simp [normalizedPotentialLeft, hex]
  have h2 : normalizedPotentialRight ε P Q = hex.choose.2 := by simp [normalizedPotentialRight, hex]
  rw [h1, h2]
  exact eq_of_isNormalizedSchroedingerPair hε
    ((isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg)
    ((isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hex.choose_spec.2.2)

/-- Smoothness and normalized optimality of `(normalizedPotentialLeft, normalizedPotentialRight)`
for $\sigma^2$-subgaussian marginals (`sinkhornFINAL.tex:228–238`). -/
theorem normalizedPotentialPair_spec {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0) {σ₁ σ₂ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ₁ P) (hQ : IsEuclideanSubgaussian σ₂ Q) :
    ContDiff ℝ (⊤ : ℕ∞) (normalizedPotentialLeft ε P Q) ∧
    ContDiff ℝ (⊤ : ℕ∞) (normalizedPotentialRight ε P Q) ∧
    IsNormalizedOptimalPotentialPair ε P Q
      (normalizedPotentialLeft ε P Q) (normalizedPotentialRight ε P Q) := by
  obtain ⟨f, g, hf, hg, hfg, -⟩ := exists_unique_normalizedOptimalPotentials hε
    (hP.mono (le_max_left σ₁ σ₂)) (hQ.mono (le_max_right σ₁ σ₂))
  obtain ⟨rfl, rfl⟩ := eq_normalizedPotential_of_isNormalizedOptimalPotentialPair hε hf hg hfg
  exact ⟨hf, hg, hfg⟩

/-- Temperature-rescaling relation $(f^*_\varepsilon(x), g^*_\varepsilon(y)) =
(\varepsilon f^*_1(\varepsilon^{-1/2} x), \varepsilon g^*_1(\varepsilon^{-1/2} y))$ for normalized
optimal potentials (`sinkhornFINAL.tex:205`, `422`). -/
theorem normalizedPotential_rescaled_eq {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0) {σ₁ σ₂ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ₁ P) (hQ : IsEuclideanSubgaussian σ₂ Q) :
    let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹;
    normalizedPotentialLeft ε P Q =
      (fun x ↦ (ε : ℝ) *
        normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • x)) ∧
    normalizedPotentialRight ε P Q =
      (fun y ↦ (ε : ℝ) *
        normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y)) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have ha_sq : a ^ 2 = (ε : ℝ)⁻¹ := by
    dsimp only [a]; rw [inv_pow, Real.sq_sqrt hε_pos.le]
  have hP' := isEuclideanSubgaussian_rescaledMeasure hε hP
  have hQ' := isEuclideanSubgaussian_rescaledMeasure hε hQ
  obtain ⟨hf₁, hg₁, hfg₁⟩ := normalizedPotentialPair_spec one_ne_zero hP' hQ'
  rw [isNormalizedOptimalPotentialPair_iff] at hfg₁
  let f_ε : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (ε : ℝ) * normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • x)
  let g_ε : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (ε : ℝ) * normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y)
  have hf_c : ContDiff ℝ (⊤ : ℕ∞) f_ε :=
    contDiff_const.mul (hf₁.comp (contDiff_id.const_smul a))
  have hg_c : ContDiff ℝ (⊤ : ℕ∞) g_ε :=
    contDiff_const.mul (hg₁.comp (contDiff_id.const_smul a))
  have hT_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ a • z) :=
    (continuous_const_smul a).measurable
  have hf_int : Integrable f_ε P := by
    have h1 : Integrable (normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q))
        (P.map (fun z ↦ a • z)) := by
      rw [← rescaledMeasure_def]; exact hfg₁.1.2.2.1
    exact ((integrable_map_measure hfg₁.1.1.aestronglyMeasurable hT_m.aemeasurable).1
      h1).const_mul (ε : ℝ)
  have hg_int : Integrable g_ε Q := by
    have h1 : Integrable (normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q))
        (Q.map (fun z ↦ a • z)) := by
      rw [← rescaledMeasure_def]; exact hfg₁.1.2.2.2.1
    exact ((integrable_map_measure hfg₁.1.2.1.aestronglyMeasurable hT_m.aemeasurable).1
      h1).const_mul (ε : ℝ)
  have hker : ∀ x y : EuclideanSpace ℝ (Fin d),
      (f_ε x + g_ε y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ) =
        normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • x) +
          normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y) -
          ‖a • x - a • y‖ ^ 2 / 2 := fun x y ↦ by
    have hnorm : ‖a • x - a • y‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm, ha_sq]
    dsimp only [f_ε, g_ε]
    field_simp [hε_pos.ne']
  have hpair : IsOptimalPotentialPair ε P Q f_ε g_ε := by
    rw [isOptimalPotentialPair_iff]
    refine ⟨hf_c.continuous.measurable, hg_c.continuous.measurable, hf_int, hg_int,
      fun x ↦ ?_, fun y ↦ ?_⟩
    · have hr := hfg₁.1.2.2.2.2.1 (a • x)
      simp only [NNReal.coe_one, div_one] at hr
      have hm_e : AEStronglyMeasurable
          (fun v ↦ Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
            (a • x) + normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) v -
            ‖a • x - v‖ ^ 2 / 2)) (Q.map (fun z ↦ a • z)) :=
        (((measurable_const.add hg₁.continuous.measurable).sub
          (((measurable_const.sub measurable_id).norm.pow_const 2).div_const
            2)).exp).aestronglyMeasurable
      have hint_q : Integrable
          (fun v ↦ Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
            (a • x) + normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) v -
            ‖a • x - v‖ ^ 2 / 2)) (Q.map (fun z ↦ a • z)) := by
        rw [← rescaledMeasure_def]; exact hr.1
      have hint_e := (integrable_map_measure hm_e hT_m.aemeasurable).1 hint_q
      have hval : ∫ y, Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P)
          (rescaledMeasure ε Q) (a • x) + normalizedPotentialRight 1 (rescaledMeasure ε P)
          (rescaledMeasure ε Q) (a • y) - ‖a • x - a • y‖ ^ 2 / 2) ∂Q = 1 :=
        (integral_map hT_m.aemeasurable hm_e).symm.trans (by rw [← rescaledMeasure_def]; exact hr.2)
      refine ⟨hint_e.congr (ae_of_all _ fun y ↦ by dsimp only [Function.comp_apply]; rw [hker]),
        ?_⟩
      exact (integral_congr_ae (ae_of_all _ fun y ↦ by rw [hker])).trans hval
    · have hc := hfg₁.1.2.2.2.2.2 (a • y)
      simp only [NNReal.coe_one, div_one] at hc
      have hm_e : AEStronglyMeasurable
          (fun u ↦ Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
            u + normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y) -
            ‖u - a • y‖ ^ 2 / 2)) (P.map (fun z ↦ a • z)) :=
        (((hf₁.continuous.measurable.add measurable_const).sub
          (((measurable_id.sub measurable_const).norm.pow_const 2).div_const
            2)).exp).aestronglyMeasurable
      have hint_p : Integrable
          (fun u ↦ Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
            u + normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y) -
            ‖u - a • y‖ ^ 2 / 2)) (P.map (fun z ↦ a • z)) := by
        rw [← rescaledMeasure_def]; exact hc.1
      have hint_e := (integrable_map_measure hm_e hT_m.aemeasurable).1 hint_p
      have hval : ∫ x, Real.exp (normalizedPotentialLeft 1 (rescaledMeasure ε P)
          (rescaledMeasure ε Q) (a • x) + normalizedPotentialRight 1 (rescaledMeasure ε P)
          (rescaledMeasure ε Q) (a • y) - ‖a • x - a • y‖ ^ 2 / 2) ∂P = 1 :=
        (integral_map hT_m.aemeasurable hm_e).symm.trans (by rw [← rescaledMeasure_def]; exact hc.2)
      refine ⟨hint_e.congr (ae_of_all _ fun x ↦ by dsimp only [Function.comp_apply]; rw [hker]),
        ?_⟩
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by rw [hker])).trans hval
  have heq_int : ∫ x, f_ε x ∂P = ∫ y, g_ε y ∂Q := by
    dsimp only [f_ε, g_ε]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have h1 : ∫ x, normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • x)
        ∂P = ∫ u, normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) u
        ∂rescaledMeasure ε P :=
      (integral_map hT_m.aemeasurable hf₁.continuous.aestronglyMeasurable).symm.trans
        (by rw [← rescaledMeasure_def])
    have h2 : ∫ y, normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) (a • y)
        ∂Q = ∫ v, normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q) v
        ∂rescaledMeasure ε Q :=
      (integral_map hT_m.aemeasurable hg₁.continuous.aestronglyMeasurable).symm.trans
        (by rw [← rescaledMeasure_def])
    rw [h1, h2, hfg₁.2.1, hfg₁.2.2]
  have hnorm_ε : IsNormalizedOptimalPotentialPair ε P Q f_ε g_ε :=
    (isNormalizedOptimalPotentialPair_iff_integral_eq hε).2 ⟨hpair, heq_int⟩
  obtain ⟨heq1, heq2⟩ := eq_normalizedPotential_of_isNormalizedOptimalPotentialPair hε
    hf_c hg_c hnorm_ε
  exact ⟨heq1.symm, heq2.symm⟩

private lemma isEuclideanSubgaussian_of_ae_norm_le {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 ≤ R)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hbdd : ∀ᵐ x ∂P, ‖x‖ ≤ R) :
    IsEuclideanSubgaussian ((R + 1) / Real.sqrt (Real.log 2)) P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  refine isEuclideanSubgaussian_of_norm_ae_le (by positivity) hR hbdd ?_
  rw [div_pow, Real.sq_sqrt hlog2.le]
  calc R ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    _ ≤ 2 * (d : ℝ) * (R + 1) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    _ = 2 * (d : ℝ) * ((R + 1) ^ 2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']

/-- Every finite empirical distribution `(empiricalMeasureOfFintype w : Measure _)` is
quadratic-subgaussian with explicit continuous scale parameter
`((∑ i, ‖w i‖) + 1) / √(log 2)`. -/
theorem isEuclideanSubgaussian_empiricalMeasureOfFintype {d : ℕ} [NeZero d]
    {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → EuclideanSpace ℝ (Fin d)) :
    IsEuclideanSubgaussian (((∑ i : κ, ‖w i‖) + 1) / Real.sqrt (Real.log 2))
      (TauCeti.Probability.empiricalMeasureOfFintype w : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine isEuclideanSubgaussian_of_ae_norm_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [ae_iff]
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ¬ ‖x‖ ≤ ∑ i : κ, ‖w i‖} :=
    (measurableSet_le measurable_norm measurable_const).compl
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hm]
  have hsum0 : (∑ i : κ, {x : EuclideanSpace ℝ (Fin d) | ¬ ‖x‖ ≤ ∑ j : κ, ‖w j‖}.indicator
      (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (w i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by
      simp only [Set.mem_ofPred_eq, not_not]
      exact Finset.single_le_sum (f := fun j : κ ↦ ‖w j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)) _
  rw [hsum0, mul_zero]

/-- Dilation pushforward of a finite empirical distribution coincides with the empirical
distribution of the dilated sample. -/
theorem rescaledMeasure_empiricalMeasureOfFintype {d : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] (ε : ℝ≥0) (w : κ → EuclideanSpace ℝ (Fin d)) :
    rescaledMeasure ε
      (TauCeti.Probability.empiricalMeasureOfFintype w : Measure (EuclideanSpace ℝ (Fin d))) =
    (TauCeti.Probability.empiricalMeasureOfFintype
      (fun i ↦ (Real.sqrt (ε : ℝ))⁻¹ • w i) : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [rescaledMeasure_def, ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype (continuous_const_smul _).measurable]
  rfl

private lemma euclideanPartialDeriv_dilate {d : ℕ} (α : Fin d → ℕ) (c a : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (z : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun x ↦ c * u (a • x)) z =
      c * a ^ (∑ i, α i) * Analysis.euclideanPartialDeriv α u (a • z) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hcomp : (fun x ↦ c * u (a • x)) = c • (u ∘ L) := rfl
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def, hcomp,
    iteratedFDeriv_const_smul_apply ((hu.comp L.contDiff).contDiffAt.of_le
      (WithTop.coe_le_coe.2 le_top)),
    L.iteratedFDeriv_comp_right hu z (WithTop.coe_le_coe.2 le_top)]
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Joint continuity of `(w, x) ↦ D^α (f_{w, ε})(x)` and `(w, x) ↦ D^α (g_{w, ε})(x)` on
`(κ → ℝ^d) × ℝ^d` for one-sample empirical normalized optimal potentials. -/
theorem continuous_partialDeriv_empiricalPotential_oneSample {d : ℕ} [NeZero d]
    {κ : Type*} [Fintype κ] [Nonempty κ] {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) (α : Fin d → ℕ) :
    Continuous (fun p : (κ → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) ∧
    Continuous (fun p : (κ → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hunit : ∀ (Q' : Measure E) [IsProbabilityMeasure Q'] {σ' : ℝ},
      IsEuclideanSubgaussian σ' Q' → ∀ β : Fin d → ℕ,
      Continuous (fun p : (κ → E) × E ↦
        Analysis.euclideanPartialDeriv β
          (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q') p.2) ∧
      Continuous (fun p : (κ → E) × E ↦
        Analysis.euclideanPartialDeriv β
          (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q')
            p.2) := by
    intro Q' _ σ' hQ' β
    have hseq : SeqContinuous (fun p : (κ → E) × E ↦
        (Analysis.euclideanPartialDeriv β
          (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q') p.2,
         Analysis.euclideanPartialDeriv β
          (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q')
            p.2)) := by
      intro pseq p₀ hp
      have hw_t : Tendsto (fun n ↦ (pseq n).1) atTop (𝓝 p₀.1) :=
        continuous_fst.continuousAt.tendsto.comp hp
      have hx_t : Tendsto (fun n ↦ (pseq n).2) atTop (𝓝 p₀.2) :=
        continuous_snd.continuousAt.tendsto.comp hp
      let sc : (κ → E) → ℝ := fun w ↦ ((∑ i : κ, ‖w i‖) + 1) / Real.sqrt (Real.log 2)
      have hsc_c : Continuous sc :=
        (((continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).norm).add continuous_const).div_const _)
      have hsum_t : Tendsto (fun n ↦ sc (pseq n).1) atTop (𝓝 (sc p₀.1)) :=
        hsc_c.continuousAt.tendsto.comp hw_t
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_nhds.1 hsum_t 1 zero_lt_one).exists_forall_of_atTop
      let supN : ℝ≥0 := (Finset.range (N₀ + 1)).sup fun n ↦ Real.toNNReal (sc (pseq n).1)
      let τ : ℝ := max σ' (max (sc p₀.1 + 1) (supN : ℝ))
      have hQ_τ : IsEuclideanSubgaussian τ Q' := hQ'.mono (le_max_left _ _)
      have hP0_τ : IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasureOfFintype p₀.1 : Measure E) :=
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p₀.1).mono
          ((by linarith : sc p₀.1 ≤ sc p₀.1 + 1).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hPn_τ : ∀ n, IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1 : Measure E) := fun n ↦ by
        refine (isEuclideanSubgaussian_empiricalMeasureOfFintype (pseq n).1).mono ?_
        by_cases hn : N₀ ≤ n
        · have hd := hN₀ n hn
          rw [Real.dist_eq] at hd
          exact (by linarith [(abs_sub_le_iff.1 hd.le).1] : sc (pseq n).1 ≤ sc p₀.1 + 1).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.2 (by omega)
          have hnn : 0 ≤ sc (pseq n).1 := div_nonneg
            (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one)
            (Real.sqrt_nonneg _)
          have hle_sup := Finset.le_sup (f := fun m ↦ Real.toNNReal (sc (pseq m).1)) hmem
          have hreal_le : sc (pseq n).1 ≤ (supN : ℝ) := by
            simpa [supN, Real.coe_toNNReal _ hnn] using NNReal.coe_le_coe.2 hle_sup
          exact hreal_le.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hweak :=
        TauCeti.Probability.continuous_empiricalMeasureOfFintype.continuousAt.tendsto.comp hw_t
      obtain ⟨hf0_c, hg0_c, hfg0⟩ := normalizedPotentialPair_spec one_ne_zero hP0_τ hQ_τ
      have hfg0' := (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg0
      have hfgn : ∀ n, IsNormalizedSchroedingerPair 1
          (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1 : Measure E) Q'
          (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1) Q')
          (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1)
            Q') := fun n ↦
        (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1
          (normalizedPotentialPair_spec one_ne_zero (hPn_τ n) hQ_τ).2.2
      rw [Prod.tendsto_iff]
      have hf0_β := (Analysis.contDiff_euclideanPartialDeriv (s := 1) β
        (hf0_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have hg0_β := (Analysis.contDiff_euclideanPartialDeriv (s := 1) β
        (hg0_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      refine ⟨Metric.tendsto_nhds.2 fun δ hδ ↦ ?_, Metric.tendsto_nhds.2 fun δ hδ ↦ ?_⟩
      · have h1 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
          (P₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1)
          (Q₀ := ⟨Q', inferInstance⟩) (νseq := fun _ ↦ ⟨Q', inferInstance⟩)
          hweak tendsto_const_nhds hP0_τ hQ_τ hPn_τ (fun _ ↦ hQ_τ) hfg0' hfgn
          (isCompact_closedBall p₀.2 1) β (half_pos hδ)
        have h2 := Metric.tendsto_nhds.1
          (hf0_β.continuousAt.tendsto.comp hx_t) (δ / 2) (half_pos hδ)
        have h3 := Metric.tendsto_nhds.1 hx_t 1 zero_lt_one
        filter_upwards [h1, h2, h3] with n hunif hcont hx_ball
        rw [Real.dist_eq] at hcont ⊢
        dsimp only [Function.comp_apply] at hcont ⊢
        have hmem : (pseq n).2 ∈ Metric.closedBall p₀.2 1 := Metric.mem_closedBall.2 hx_ball.le
        linarith [hunif (pseq n).2 hmem,
          abs_nonneg
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1)
                Q') (pseq n).2 -
             Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                (pseq n).2),
          abs_sub_le
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1)
                Q') (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                p₀.2)]
      · have h1 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
          (P₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1)
          (Q₀ := ⟨Q', inferInstance⟩) (νseq := fun _ ↦ ⟨Q', inferInstance⟩)
          hweak tendsto_const_nhds hP0_τ hQ_τ hPn_τ (fun _ ↦ hQ_τ) hfg0' hfgn
          (isCompact_closedBall p₀.2 1) β (half_pos hδ)
        have h2 := Metric.tendsto_nhds.1
          (hg0_β.continuousAt.tendsto.comp hx_t) (δ / 2) (half_pos hδ)
        have h3 := Metric.tendsto_nhds.1 hx_t 1 zero_lt_one
        filter_upwards [h1, h2, h3] with n hunif hcont hx_ball
        rw [Real.dist_eq] at hcont ⊢
        dsimp only [Function.comp_apply] at hcont ⊢
        have hmem : (pseq n).2 ∈ Metric.closedBall p₀.2 1 := Metric.mem_closedBall.2 hx_ball.le
        linarith [hunif (pseq n).2 hmem,
          abs_nonneg
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1)
                Q') (pseq n).2 -
             Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                (pseq n).2),
          abs_sub_le
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1)
                Q') (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p₀.1) Q')
                p₀.2)]
    exact ⟨continuous_fst.comp hseq.continuous, continuous_snd.comp hseq.continuous⟩
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have hQ_resc := isEuclideanSubgaussian_rescaledMeasure hε hQ
  have hmap_c : Continuous (fun p : (κ → E) × E ↦ ((fun i : κ ↦ a • p.1 i), a • p.2)) :=
    (continuous_pi fun i ↦
      (continuous_const_smul a).comp ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_const_smul a).comp continuous_snd)
  obtain ⟨hc1, hc2⟩ := hunit (rescaledMeasure ε Q) hQ_resc α
  have heq1 : (fun p : (κ → E) × E ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) =
      fun p ↦ (ε : ℝ) * a ^ (∑ i, α i) *
        Analysis.euclideanPartialDeriv α
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ a • p.1 i))
            (rescaledMeasure ε Q)) (a • p.2) := by
    ext p
    obtain ⟨hf_eq, -⟩ := normalizedPotential_rescaled_eq hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ
    rw [rescaledMeasure_empiricalMeasureOfFintype] at hf_eq
    have hu_c := (normalizedPotentialPair_spec one_ne_zero
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i ↦ a • p.1 i)) hQ_resc).1
    rw [hf_eq, euclideanPartialDeriv_dilate α (ε : ℝ) a hu_c p.2]
  have heq2 : (fun p : (κ → E) × E ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialRight ε (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) =
      fun p ↦ (ε : ℝ) * a ^ (∑ i, α i) *
        Analysis.euclideanPartialDeriv α
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ a • p.1 i))
            (rescaledMeasure ε Q)) (a • p.2) := by
    ext p
    obtain ⟨-, hg_eq⟩ := normalizedPotential_rescaled_eq hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ
    rw [rescaledMeasure_empiricalMeasureOfFintype] at hg_eq
    have hv_c := (normalizedPotentialPair_spec one_ne_zero
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i ↦ a • p.1 i)) hQ_resc).2.1
    rw [hg_eq, euclideanPartialDeriv_dilate α (ε : ℝ) a hv_c p.2]
  rw [heq1, heq2]
  exact ⟨continuous_const.mul (hc1.comp hmap_c), continuous_const.mul (hc2.comp hmap_c)⟩

/-- Joint continuity of `((w, v), x) ↦ D^α (f_{w, v, ε})(x)` and `D^α (g_{w, v, ε})(x)` on
`((κ → ℝ^d) × (ι → ℝ^d)) × ℝ^d` for two-sample empirical normalized optimal potentials. -/
theorem continuous_partialDeriv_empiricalPotential_twoSample {d : ℕ} [NeZero d]
    {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι]
    {ε : ℝ≥0} (hε : ε ≠ 0) (α : Fin d → ℕ) :
    Continuous (fun p : ((κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) ×
        EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) ∧
    Continuous (fun p : ((κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) ×
        EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hunit : ∀ β : Fin d → ℕ,
      Continuous (fun p : ((κ → E) × (ι → E)) × E ↦
        Analysis.euclideanPartialDeriv β
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) ∧
      Continuous (fun p : ((κ → E) × (ι → E)) × E ↦
        Analysis.euclideanPartialDeriv β
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) := by
    intro β
    have hseq : SeqContinuous (fun p : ((κ → E) × (ι → E)) × E ↦
        (Analysis.euclideanPartialDeriv β
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2,
         Analysis.euclideanPartialDeriv β
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2)) := by
      intro pseq p₀ hp
      have hw_t : Tendsto (fun n ↦ (pseq n).1.1) atTop (𝓝 p₀.1.1) :=
        (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hp
      have hv_t : Tendsto (fun n ↦ (pseq n).1.2) atTop (𝓝 p₀.1.2) :=
        (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hp
      have hx_t : Tendsto (fun n ↦ (pseq n).2) atTop (𝓝 p₀.2) :=
        continuous_snd.continuousAt.tendsto.comp hp
      let sc : ((κ → E) × (ι → E)) → ℝ := fun uv ↦
        (((∑ i : κ, ‖uv.1 i‖) + (∑ j : ι, ‖uv.2 j‖)) + 1) / Real.sqrt (Real.log 2)
      have hsc_c : Continuous sc :=
        ((((continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).comp continuous_fst).norm).add
          (continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp continuous_snd).norm)).add continuous_const).div_const _)
      have hsc_t : Tendsto (fun n ↦ sc (pseq n).1) atTop (𝓝 (sc p₀.1)) :=
        hsc_c.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hp)
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_nhds.1 hsc_t 1 zero_lt_one).exists_forall_of_atTop
      let supN : ℝ≥0 := (Finset.range (N₀ + 1)).sup fun n ↦ Real.toNNReal (sc (pseq n).1)
      let τ : ℝ := max (sc p₀.1 + 1) (supN : ℝ)
      have hsub_pair : ∀ uv : (κ → E) × (ι → E),
          IsEuclideanSubgaussian (sc uv)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E) ∧
          IsEuclideanSubgaussian (sc uv)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) := fun uv ↦ by
        have hlog2 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
        have hj_nn : 0 ≤ ∑ j : ι, ‖uv.2 j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hi_nn : 0 ≤ ∑ i : κ, ‖uv.1 i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h1 : ((∑ i : κ, ‖uv.1 i‖) + 1) / Real.sqrt (Real.log 2) ≤ sc uv :=
          div_le_div_of_nonneg_right (by linarith) hlog2
        have h2 : ((∑ j : ι, ‖uv.2 j‖) + 1) / Real.sqrt (Real.log 2) ≤ sc uv :=
          div_le_div_of_nonneg_right (by linarith) hlog2
        exact ⟨(isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1).mono h1,
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2).mono h2⟩
      have h0_τ : IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1 : Measure E) ∧
          IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2 : Measure E) :=
        ⟨(hsub_pair p₀.1).1.mono ((by linarith : sc p₀.1 ≤ sc p₀.1 + 1).trans (le_max_left _ _)),
         (hsub_pair p₀.1).2.mono ((by linarith : sc p₀.1 ≤ sc p₀.1 + 1).trans (le_max_left _ _))⟩
      have hn_τ : ∀ n, IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1 : Measure E) ∧
          IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2 : Measure E) := fun n ↦ by
        have hle : sc (pseq n).1 ≤ τ := by
          by_cases hn : N₀ ≤ n
          · have hd := hN₀ n hn
            rw [Real.dist_eq] at hd
            exact (by linarith [(abs_sub_le_iff.1 hd.le).1] : sc (pseq n).1 ≤ sc p₀.1 + 1).trans
              (le_max_left _ _)
          · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.2 (by omega)
            have hnn : 0 ≤ sc (pseq n).1 := div_nonneg
              (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) zero_le_one) (Real.sqrt_nonneg _)
            have hsup := Finset.le_sup (f := fun m ↦ Real.toNNReal (sc (pseq m).1)) hmem
            have hreal : sc (pseq n).1 ≤ (supN : ℝ) := by
              simpa [supN, Real.coe_toNNReal _ hnn] using NNReal.coe_le_coe.2 hsup
            exact hreal.trans (le_max_right _ _)
        exact ⟨(hsub_pair (pseq n).1).1.mono hle, (hsub_pair (pseq n).1).2.mono hle⟩
      have hweak_P :=
        TauCeti.Probability.continuous_empiricalMeasureOfFintype.continuousAt.tendsto.comp hw_t
      have hweak_Q :=
        TauCeti.Probability.continuous_empiricalMeasureOfFintype.continuousAt.tendsto.comp hv_t
      obtain ⟨hf0_c, hg0_c, hfg0⟩ := normalizedPotentialPair_spec one_ne_zero h0_τ.1 h0_τ.2
      have hfg0' := (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg0
      have hfgn : ∀ n, IsNormalizedSchroedingerPair 1
          (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1 : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2 : Measure E)
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2))
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2)) :=
        fun n ↦ (isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1
          (normalizedPotentialPair_spec one_ne_zero (hn_τ n).1 (hn_τ n).2).2.2
      rw [Prod.tendsto_iff]
      have hf0_β := (Analysis.contDiff_euclideanPartialDeriv (s := 1) β
        (hf0_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have hg0_β := (Analysis.contDiff_euclideanPartialDeriv (s := 1) β
        (hg0_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      refine ⟨Metric.tendsto_nhds.2 fun δ hδ ↦ ?_, Metric.tendsto_nhds.2 fun δ hδ ↦ ?_⟩
      · have h1 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
          (P₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
          (Q₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)
          hweak_P hweak_Q h0_τ.1 h0_τ.2 (fun n ↦ (hn_τ n).1) (fun n ↦ (hn_τ n).2) hfg0' hfgn
          (isCompact_closedBall p₀.2 1) β (half_pos hδ)
        have h2 := Metric.tendsto_nhds.1
          (hf0_β.continuousAt.tendsto.comp hx_t) (δ / 2) (half_pos hδ)
        have h3 := Metric.tendsto_nhds.1 hx_t 1 zero_lt_one
        filter_upwards [h1, h2, h3] with n hunif hcont hx_ball
        rw [Real.dist_eq] at hcont ⊢
        dsimp only [Function.comp_apply] at hcont ⊢
        have hmem : (pseq n).2 ∈ Metric.closedBall p₀.2 1 := Metric.mem_closedBall.2 hx_ball.le
        linarith [hunif (pseq n).2 hmem,
          abs_nonneg
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2)) (pseq n).2 -
             Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) (pseq n).2),
          abs_sub_le
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2)) (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) p₀.2)]
      · have h1 := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
          (P₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
          (Q₀ := TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)
          hweak_P hweak_Q h0_τ.1 h0_τ.2 (fun n ↦ (hn_τ n).1) (fun n ↦ (hn_τ n).2) hfg0' hfgn
          (isCompact_closedBall p₀.2 1) β (half_pos hδ)
        have h2 := Metric.tendsto_nhds.1
          (hg0_β.continuousAt.tendsto.comp hx_t) (δ / 2) (half_pos hδ)
        have h3 := Metric.tendsto_nhds.1 hx_t 1 zero_lt_one
        filter_upwards [h1, h2, h3] with n hunif hcont hx_ball
        rw [Real.dist_eq] at hcont ⊢
        dsimp only [Function.comp_apply] at hcont ⊢
        have hmem : (pseq n).2 ∈ Metric.closedBall p₀.2 1 := Metric.mem_closedBall.2 hx_ball.le
        linarith [hunif (pseq n).2 hmem,
          abs_nonneg
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2)) (pseq n).2 -
             Analysis.euclideanPartialDeriv β
              (normalizedPotentialLeft 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) (pseq n).2),
          abs_sub_le
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype (pseq n).1.2)) (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) (pseq n).2)
            (Analysis.euclideanPartialDeriv β
              (normalizedPotentialRight 1
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.1)
                (TauCeti.Probability.empiricalMeasureOfFintype p₀.1.2)) p₀.2)]
    exact ⟨continuous_fst.comp hseq.continuous, continuous_snd.comp hseq.continuous⟩
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have hmap_c : Continuous (fun p : ((κ → E) × (ι → E)) × E ↦
      (((fun i : κ ↦ a • p.1.1 i), (fun j : ι ↦ a • p.1.2 j)), a • p.2)) :=
    ((continuous_pi fun i ↦ (continuous_const_smul a).comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).prodMk
      (continuous_pi fun j ↦ (continuous_const_smul a).comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst)))).prodMk
      ((continuous_const_smul a).comp continuous_snd)
  obtain ⟨hc1, hc2⟩ := hunit α
  have heq1 : (fun p : ((κ → E) × (ι → E)) × E ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) =
      fun p ↦ (ε : ℝ) * a ^ (∑ i, α i) *
        Analysis.euclideanPartialDeriv α
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ a • p.1.1 i))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ a • p.1.2 j))) (a • p.2) := by
    ext p
    obtain ⟨hf_eq, -⟩ := normalizedPotential_rescaled_eq hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)
    rw [rescaledMeasure_empiricalMeasureOfFintype,
      rescaledMeasure_empiricalMeasureOfFintype] at hf_eq
    have hu_c := (normalizedPotentialPair_spec one_ne_zero
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i ↦ a • p.1.1 i))
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j ↦ a • p.1.2 j))).1
    rw [hf_eq, euclideanPartialDeriv_dilate α (ε : ℝ) a hu_c p.2]
  have heq2 : (fun p : ((κ → E) × (ι → E)) × E ↦
      Analysis.euclideanPartialDeriv α
        (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) =
      fun p ↦ (ε : ℝ) * a ^ (∑ i, α i) *
        Analysis.euclideanPartialDeriv α
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ a • p.1.1 i))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ a • p.1.2 j))) (a • p.2) := by
    ext p
    obtain ⟨-, hg_eq⟩ := normalizedPotential_rescaled_eq hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)
    rw [rescaledMeasure_empiricalMeasureOfFintype,
      rescaledMeasure_empiricalMeasureOfFintype] at hg_eq
    have hv_c := (normalizedPotentialPair_spec one_ne_zero
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i ↦ a • p.1.1 i))
      (isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j ↦ a • p.1.2 j))).2.1
    rw [hg_eq, euclideanPartialDeriv_dilate α (ε : ℝ) a hv_c p.2]
  rw [heq1, heq2]
  exact ⟨continuous_const.mul (hc1.comp hmap_c), continuous_const.mul (hc2.comp hmap_c)⟩

/-- Continuity of `w ↦ entropicCost ε (empiricalMeasureOfFintype w) Q` on `κ → ℝ^d`. -/
theorem continuous_entropicCost_empirical_oneSample {d : ℕ} [NeZero d]
    {κ : Type*} [Fintype κ] [Nonempty κ] {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) :
    Continuous (fun w : κ → EuclideanSpace ℝ (Fin d) ↦
      entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_f, -⟩ := continuous_partialDeriv_empiricalPotential_oneSample
    (κ := κ) hε hQ (0 : Fin d → ℕ)
  have heq : (fun w : κ → E ↦
      entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q) =
      fun w ↦ 2 * (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ,
        Analysis.euclideanPartialDeriv 0
          (normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q)
          (w i)) := by
    ext w
    simp only [Analysis.euclideanPartialDeriv_zero]
    obtain ⟨hf_c, -, hfg⟩ := normalizedPotentialPair_spec hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ
    rw [isNormalizedOptimalPotentialPair_iff] at hfg
    have hint := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := w)
      (f := normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q)
      hf_c.continuous.stronglyMeasurable
    rw [smul_eq_mul] at hint
    rw [← hint, hfg.2.1, entropicCost_def]; ring
  rw [heq]
  exact continuous_const.mul (continuous_const.mul
    (continuous_finsetSum Finset.univ fun i _ ↦
      hc_f.comp (continuous_id.prodMk (continuous_apply i))))

/-- Continuity of `(w, v) ↦ entropicCost ε (empiricalMeasureOfFintype w)
(empiricalMeasureOfFintype v)` on `(κ → ℝ^d) × (ι → ℝ^d)`. -/
theorem continuous_entropicCost_empirical_twoSample {d : ℕ} [NeZero d]
    {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    Continuous (fun p : (κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d)) ↦
      entropicCost (d := d) ε
        (TauCeti.Probability.empiricalMeasureOfFintype p.1)
        (TauCeti.Probability.empiricalMeasureOfFintype p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_f, -⟩ := continuous_partialDeriv_empiricalPotential_twoSample
    (κ := κ) (ι := ι) hε (0 : Fin d → ℕ)
  have heq : (fun p : (κ → E) × (ι → E) ↦
      entropicCost (d := d) ε
        (TauCeti.Probability.empiricalMeasureOfFintype p.1)
        (TauCeti.Probability.empiricalMeasureOfFintype p.2)) =
      fun p ↦ 2 * (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ,
        Analysis.euclideanPartialDeriv 0
          (normalizedPotentialLeft ε
            (TauCeti.Probability.empiricalMeasureOfFintype p.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.2)) (p.1 i)) := by
    ext p
    simp only [Analysis.euclideanPartialDeriv_zero]
    obtain ⟨hf_c, -, hfg⟩ := normalizedPotentialPair_spec hε
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1)
      (isEuclideanSubgaussian_empiricalMeasureOfFintype p.2)
    rw [isNormalizedOptimalPotentialPair_iff] at hfg
    have hint := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := p.1)
      (f := normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasureOfFintype p.1)
        (TauCeti.Probability.empiricalMeasureOfFintype p.2))
      hf_c.continuous.stronglyMeasurable
    rw [smul_eq_mul] at hint
    rw [← hint, hfg.2.1, entropicCost_def]; ring
  rw [heq]
  exact continuous_const.mul (continuous_const.mul
    (continuous_finsetSum Finset.univ fun i _ ↦
      hc_f.comp (continuous_id.prodMk ((continuous_apply i).comp continuous_fst))))

/-! ### 2. Weighted Smooth Class $\mathcal{G}^s(C)$, Space $\mathcal{G}^s$, and Empirical Process -/

/-- Polynomially weighted smooth function class $\mathcal{G}^s(C)$ (`\eqref{DefinitionGs}`,
`sinkhornFINAL.tex:281–286`, repaired to $1 \le |\alpha| \le s$). -/
@[expose] def weightedClassGs (d s : ℕ) (C : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  ProbabilityTheory.weightedSmoothClass d s C

theorem weightedClassGs_def (d s : ℕ) (C : ℝ) :
    weightedClassGs d s C = ProbabilityTheory.weightedSmoothClass d s C := rfl

/-- Polynomially weighted smooth space $\mathcal{G}^s = \bigcup_{C \ge 0} \mathcal{G}^s(C)$
(`sinkhornFINAL.tex:293`). -/
@[expose] def weightedSpaceGs (d s : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⋃ (C : ℝ) (_ : 0 ≤ C), weightedClassGs d s C

theorem weightedSpaceGs_def (d s : ℕ) :
    weightedSpaceGs d s = ⋃ (C : ℝ) (_ : 0 ≤ C), weightedClassGs d s C := rfl

/-- Weighted smooth norm $\|f\|_s = \|f / (1 + \|\cdot\|^3)\|_\infty +
\sum_{i=1}^s \sum_{|\alpha|=i} \|D^\alpha f / (1 + \|\cdot\|^{s+1})\|_\infty$
(`sinkhornFINAL.tex:294`). -/
@[expose] def normGs {d : ℕ} (s : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ProbabilityTheory.weightedSmoothNorm s f

theorem normGs_def {d : ℕ} (s : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    normGs s f = ProbabilityTheory.weightedSmoothNorm s f := rfl

/-- Nonnegativity of `normGs` on all functions. -/
theorem normGs_nonneg {d : ℕ} (s : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ normGs s f := by
  have hsup_nn : ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, (∀ z, 0 ≤ G z) → 0 ≤ ⨆ z, G z :=
    fun G hG ↦ by
      by_cases hb : BddAbove (range G)
      · exact le_ciSup_of_le hb 0 (hG 0)
      · rw [Real.iSup_of_not_bddAbove hb]
  rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
  exact add_nonneg (hsup_nn _ fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      hsup_nn _ fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))

/-- Dual norm $\|G\|'_s = \sup_{f \in \mathcal{G}^s, \|f\|_s \le 1} |G(f)|$ on linear functionals
over $\mathcal{G}^s$ (`sinkhornFINAL.tex:296`). -/
@[expose] def dualNormGs {d : ℕ} (s : ℕ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) : ℝ :=
  ⨆ f : {f : EuclideanSpace ℝ (Fin d) → ℝ // f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1}, |G f.1|

theorem dualNormGs_def {d : ℕ} (s : ℕ) (G : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) :
    dualNormGs s G =
      ⨆ f : {f : EuclideanSpace ℝ (Fin d) → ℝ // f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1},
        |G f.1| := rfl

/-- Empirical process $\mathbb{G}_n(f) = \sqrt{n} (P_n(f) - P(f))$ (`sinkhornFINAL.tex:331`). -/
@[expose] def empiricalProcessGn {d : ℕ} {κ : Type*} [Fintype κ]
    (P : Measure (EuclideanSpace ℝ (Fin d))) (w : κ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (Fintype.card κ) *
    (ProbabilityTheory.empiricalExpectation w f - ∫ u, f u ∂P)

theorem empiricalProcessGn_def {d : ℕ} {κ : Type*} [Fintype κ]
    (P : Measure (EuclideanSpace ℝ (Fin d))) (w : κ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalProcessGn P w f =
      Real.sqrt (Fintype.card κ) *
        (ProbabilityTheory.empiricalExpectation w f - ∫ u, f u ∂P) := rfl

/-- **Lemma 3.1** (, `sinkhornFINAL.tex:288–292`): repaired empirical $L_2(P_n)$
covering-number bound for $\mathcal{G}^s(C)$ with $s \ge 1$, $d \ge 1$, positive-exponent empirical
moment $L = \frac{1}{n} \sum_{i=1}^n e^{\|X_i\|^2 / (4 d \sigma^2)}$, scaling
$(C / \varepsilon)^{d/s}$, and $(1 + \sigma^{\max(3, s+1)})^{d/s}$. -/
theorem donsker_covering_bound {d s : ℕ} [NeZero d] (hs : 1 ≤ s) :
    ∃ C_sd : ℝ, 0 < C_sd ∧
      ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → EuclideanSpace ℝ (Fin d))
        {σ C ε : ℝ}, 0 < σ → 0 < C → 0 < ε →
        Metric.coveringNumber (Real.toNNReal ε)
          (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs d s C) ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber (Real.toNNReal ε)
            (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs d s C)).toNat : ℝ) ≤
          C_sd * ProbabilityTheory.empiricalSubgaussianL w σ ^ ((d : ℝ) / (2 * s)) *
            (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ d) *
            (1 + σ ^ max 3 (s + 1)) ^ ((d : ℝ) / s) :=
  ProbabilityTheory.coveringNumber_weightedSmoothClass_empiricalL2_le hs

/-- Every $f \in \mathcal{G}^s$ belongs to $\mathcal{G}^s(\|f\|_s)$. -/
theorem mem_weightedClassGs_normGs {d s : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ weightedSpaceGs d s) :
    f ∈ weightedClassGs d s (normGs s f) := by
  rw [weightedSpaceGs_def] at hf
  rcases mem_iUnion₂.1 hf with ⟨C, _, hfC⟩
  rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hfC ⊢
  have hbdd0 : BddAbove (range fun u : EuclideanSpace ℝ (Fin d) ↦ |f u| / (1 + ‖u‖ ^ 3)) :=
    ⟨C, by rintro _ ⟨u, rfl⟩; exact (div_le_iff₀ (by positivity)).2 (hfC.2.1 u)⟩
  have hbdd_α : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s →
      BddAbove (range fun u : EuclideanSpace ℝ (Fin d) ↦
        |Analysis.euclideanPartialDeriv α f u| / (1 + ‖u‖ ^ (s + 1))) :=
    fun α h1 hs' ↦ ⟨C, by
      rintro _ ⟨u, rfl⟩
      exact (div_le_iff₀ (by positivity)).2 (hfC.2.2 α h1 hs' u)⟩
  let sup0 := ⨆ u : EuclideanSpace ℝ (Fin d), |f u| / (1 + ‖u‖ ^ 3)
  let supα (α : Fin d → ℕ) :=
    ⨆ u : EuclideanSpace ℝ (Fin d), |Analysis.euclideanPartialDeriv α f u| / (1 + ‖u‖ ^ (s + 1))
  have hsup0_nn : 0 ≤ sup0 :=
    le_ciSup_of_le hbdd0 0 (div_nonneg (abs_nonneg _) (by positivity))
  have hsupα_nn : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → 0 ≤ supα α :=
    fun α h1 hs' ↦ le_ciSup_of_le (hbdd_α α h1 hs') 0 (div_nonneg (abs_nonneg _) (by positivity))
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦
      Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), supα α :=
    Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun α hα ↦ by
      have hk_m := Finset.mem_Icc.1 hk
      have hα_eq := (Finset.mem_filter.1 hα).2
      exact hsupα_nn α (by omega) (by omega)
  refine ⟨hfC.1, fun u ↦ ?_, fun α h1 hs' u ↦ ?_⟩
  · have hle : |f u| / (1 + ‖u‖ ^ 3) ≤ normGs s f := by
      rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
      exact (le_ciSup hbdd0 u).trans (le_add_of_nonneg_right hsum_nn)
    exact (div_le_iff₀ (by positivity)).1 hle
  · let S_k (k : ℕ) := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).filter
      (fun β : Fin d → ℕ ↦ ∑ i, β i = k)
    have hk_mem : (∑ i, α i) ∈ Finset.Icc 1 s := Finset.mem_Icc.2 ⟨h1, hs'⟩
    have hα_mem : α ∈ S_k (∑ i, α i) := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, rfl⟩
      have hi : α i ≤ ∑ j, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hterm_le : supα α ≤ normGs s f := by
      rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
      have h1_sum : supα α ≤ ∑ β ∈ S_k (∑ i, α i), supα β :=
        Finset.single_le_sum (fun β hβ ↦ by
          have hβ_eq := (Finset.mem_filter.1 hβ).2
          exact hsupα_nn β (by omega) (by omega)) hα_mem
      have h2_sum : ∑ β ∈ S_k (∑ i, α i), supα β ≤ ∑ k ∈ Finset.Icc 1 s, ∑ β ∈ S_k k, supα β :=
        Finset.single_le_sum (f := fun k ↦ ∑ β ∈ S_k k, supα β) (fun k hk ↦
          Finset.sum_nonneg fun β hβ ↦ by
            have hk_c := Finset.mem_Icc.1 hk
            have hβ_eq := (Finset.mem_filter.1 hβ).2
            exact hsupα_nn β (by omega) (by omega)) hk_mem
      exact (h1_sum.trans h2_sum).trans (le_add_of_nonneg_left hsup0_nn)
    exact (div_le_iff₀ (by positivity)).1 ((le_ciSup (hbdd_α α h1 hs') u).trans hterm_le)

/-- Inclusion of the unit ball $\{f \in \mathcal{G}^s : \|f\|_s \le 1\}$ in $\mathcal{G}^s(1)$
(`sinkhornFINAL.tex:346`). -/
theorem unitBall_weightedSpaceGs_subset (d s : ℕ) :
    {f : EuclideanSpace ℝ (Fin d) → ℝ | f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1} ⊆
      weightedClassGs d s 1 := by
  rintro f ⟨hf, hle1⟩
  have hf_mem := mem_weightedClassGs_normGs hf
  rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hf_mem ⊢
  exact ⟨hf_mem.1,
    fun u ↦ (hf_mem.2.1 u).trans (mul_le_mul_of_nonneg_right hle1 (by positivity)),
    fun α h1 hs' u ↦ (hf_mem.2.2 α h1 hs' u).trans
      (mul_le_mul_of_nonneg_right hle1 (by positivity))⟩

private lemma zero_mem_weightedSpaceGs (d s : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ weightedSpaceGs d s ∧
      normGs s (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ weightedClassGs d s 0 := by
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨contDiff_const, fun u ↦ by simp, fun α _ _ u ↦ ?_⟩
    change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) u| ≤ 0 * _
    simp [Analysis.euclideanPartialDeriv_const]
  refine ⟨mem_iUnion₂.2 ⟨0, le_rfl, h0_mem⟩, ?_⟩
  rw [normGs_def, ProbabilityTheory.weightedSmoothNorm_def]
  have h1 : (⨆ u : EuclideanSpace ℝ (Fin d), |(0 : EuclideanSpace ℝ (Fin d) → ℝ) u| /
      (1 + ‖u‖ ^ 3)) = 0 := by simp [ciSup_const]
  have h2 : ∀ α : Fin d → ℕ, (⨆ u : EuclideanSpace ℝ (Fin d),
      |Analysis.euclideanPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → ℝ) u| /
        (1 + ‖u‖ ^ (s + 1))) = 0 := fun α ↦ by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        |Analysis.euclideanPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → ℝ) u| /
          (1 + ‖u‖ ^ (s + 1))) = fun _ ↦ 0 := by
      ext u
      change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) u| / _ = 0
      simp [Analysis.euclideanPartialDeriv_const]
    rw [heq, ciSup_const]
  simp [h2]

private lemma smul_mem_weightedSpaceGs_and_normGs {d s : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ weightedSpaceGs d s) :
    (c • f) ∈ weightedSpaceGs d s ∧ normGs s (c • f) = |c| * normGs s f := by
  rw [weightedSpaceGs_def] at hf ⊢
  rcases mem_iUnion₂.1 hf with ⟨C, hC, hfC⟩
  rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hfC
  have hder_smul : ∀ (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d)),
      ∑ i, α i ≤ s → Analysis.euclideanPartialDeriv α (c • f) u =
        c * Analysis.euclideanPartialDeriv α f u := fun α u hαs ↦ by
    rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
      iteratedFDeriv_const_smul_apply (hfC.1.contDiffAt.of_le (by exact_mod_cast hαs))]
    rfl
  have hc_mem : (c • f) ∈ weightedClassGs d s (|c| * C) := by
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨hfC.1.const_smul c, fun u ↦ ?_, fun α h1 hs' u ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfC.2.1 u) (abs_nonneg c)
    · rw [hder_smul α u hs', abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfC.2.2 α h1 hs' u) (abs_nonneg c)
  refine ⟨mem_iUnion₂.2 ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, hc_mem⟩, ?_⟩
  rw [normGs_def, normGs_def, ProbabilityTheory.weightedSmoothNorm_def,
    ProbabilityTheory.weightedSmoothNorm_def]
  have h0_eq : (⨆ u : EuclideanSpace ℝ (Fin d), |(c • f) u| / (1 + ‖u‖ ^ 3)) =
      |c| * (⨆ u : EuclideanSpace ℝ (Fin d), |f u| / (1 + ‖u‖ ^ 3)) := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ |(c • f) u| / (1 + ‖u‖ ^ 3)) =
        fun u ↦ |c| * (|f u| / (1 + ‖u‖ ^ 3)) := by
      ext u; simp [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
    rw [hfn, Real.mul_iSup_of_nonneg (abs_nonneg c)]
  rw [h0_eq, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hs' : ∑ i, α i ≤ s := by
    rw [(Finset.mem_filter.1 hα).2]; exact (Finset.mem_Icc.1 hk).2
  have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦
      |Analysis.euclideanPartialDeriv α (c • f) u| / (1 + ‖u‖ ^ (s + 1))) =
      fun u ↦ |c| * (|Analysis.euclideanPartialDeriv α f u| / (1 + ‖u‖ ^ (s + 1))) := by
    ext u; rw [hder_smul α u hs', abs_mul, mul_div_assoc]
  rw [hfn, Real.mul_iSup_of_nonneg (abs_nonneg c)]

private lemma abs_emp_sub_integral_le_of_mem_C1 {d s : ℕ} {κ : Type*} [Fintype κ]
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hint3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖u‖ ^ 3) P)
    (w : κ → EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ weightedClassGs d s 1) :
    |ProbabilityTheory.empiricalExpectation w f - ∫ u, f u ∂P| ≤
      ProbabilityTheory.empiricalExpectation w (fun u ↦ 1 + ‖u‖ ^ 3) +
        ∫ u, (1 + ‖u‖ ^ 3) ∂P := by
  rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hf
  have h1 : |ProbabilityTheory.empiricalExpectation w f| ≤
      ProbabilityTheory.empiricalExpectation w (fun u ↦ 1 + ‖u‖ ^ 3) := by
    rw [ProbabilityTheory.empiricalExpectation_def,
      ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by simpa using hf.2.1 (w i))) (by positivity)
  have h2 : |∫ u, f u ∂P| ≤ ∫ u, (1 + ‖u‖ ^ 3) ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hint3
      (ae_of_all P fun u ↦ by rw [Real.norm_eq_abs]; simpa using hf.2.1 u)
  linarith [abs_sub (ProbabilityTheory.empiricalExpectation w f) (∫ u, f u ∂P)]

/-- Dual-norm Cauchy bound $|\mathbb{G}_n(f)| \le \|\mathbb{G}_n\|'_s \|f\|_s$ for every
$f \in \mathcal{G}^s$ (`sinkhornFINAL.tex:332–341`). -/
theorem abs_empiricalProcessGn_le_dualNormGs_mul {d s : ℕ} [NeZero d] {κ : Type*} [Fintype κ]
    {σ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : IsEuclideanSubgaussian σ P) (w : κ → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ weightedSpaceGs d s) :
    |empiricalProcessGn P w f| ≤ dualNormGs s (empiricalProcessGn P w) * normGs s f := by
  let U := {h : EuclideanSpace ℝ (Fin d) → ℝ // h ∈ weightedSpaceGs d s ∧ normGs s h ≤ 1}
  have hint3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖u‖ ^ 3) P :=
    (integrable_const 1).add (hP.integrable_norm_pow 3)
  have hbdd_U : BddAbove (range fun h : U ↦ |empiricalProcessGn P w h.1|) := by
    refine ⟨Real.sqrt (Fintype.card κ) *
      (ProbabilityTheory.empiricalExpectation w (fun u ↦ 1 + ‖u‖ ^ 3) +
        ∫ u, (1 + ‖u‖ ^ 3) ∂P), ?_⟩
    rintro _ ⟨h, rfl⟩
    dsimp only
    rw [empiricalProcessGn_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (abs_emp_sub_integral_le_of_mem_C1 hint3 w (unitBall_weightedSpaceGs_subset d s h.2))
      (Real.sqrt_nonneg _)
  have hnorm_nn := normGs_nonneg s f
  have hf_mem := mem_weightedClassGs_normGs hf
  rcases eq_or_lt_of_le hnorm_nn with hzero | hpos
  · have hf_eq0 : f = 0 := by
      ext u
      rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hf_mem
      have h := hf_mem.2.1 u
      rw [← hzero, zero_mul] at h
      exact abs_nonpos_iff.1 h
    subst hf_eq0
    rw [← hzero, mul_zero, empiricalProcessGn_def]
    simp [ProbabilityTheory.empiricalExpectation_def]
  · let r := normGs s f
    obtain ⟨h_mem, h_norm⟩ := smul_mem_weightedSpaceGs_and_normGs r⁻¹ hf
    rw [abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'] at h_norm
    let hU : U := ⟨r⁻¹ • f, h_mem, h_norm.le⟩
    have hlin : empiricalProcessGn P w f = r * empiricalProcessGn P w hU.1 := by
      change empiricalProcessGn P w f = r * empiricalProcessGn P w (fun u ↦ r⁻¹ * f u)
      dsimp only [empiricalProcessGn]
      rw [ProbabilityTheory.empiricalExpectation_const_mul w r⁻¹ f, integral_const_mul r⁻¹ f]
      have hr_inv : r * r⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      calc Real.sqrt (Fintype.card κ) * (ProbabilityTheory.empiricalExpectation w f - ∫ u, f u ∂P)
        _ = (r * r⁻¹) * (Real.sqrt (Fintype.card κ) *
              (ProbabilityTheory.empiricalExpectation w f - ∫ u, f u ∂P)) := by
            rw [hr_inv, one_mul]
        _ = r * (Real.sqrt (Fintype.card κ) *
              (r⁻¹ * ProbabilityTheory.empiricalExpectation w f - r⁻¹ * ∫ u, f u ∂P)) := by ring
    rw [hlin, abs_mul, abs_of_pos hpos, mul_comm r]
    exact mul_le_mul_of_nonneg_right (le_ciSup hbdd_U hU) hpos.le

/-- Measurability of `w ↦ dualNormGs s (empiricalProcessGn P w)` on `κ → ℝ^d`. -/
theorem measurable_dualNormGs_empiricalProcessGn {d s : ℕ} [NeZero d] {κ : Type*} [Fintype κ]
    {σ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : IsEuclideanSubgaussian σ P) :
    Measurable (fun w : κ → EuclideanSpace ℝ (Fin d) ↦
      dualNormGs s (empiricalProcessGn P w)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B₁ : Set (E → ℝ) := {f | f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1}
  let S_map : Set C(E, ℝ) := {φ | (φ : E → ℝ) ∈ B₁}
  have h0_B₁ : (0 : E → ℝ) ∈ B₁ := ⟨(zero_mem_weightedSpaceGs d s).1,
    (zero_mem_weightedSpaceGs d s).2.le.trans zero_le_one⟩
  obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_map
  obtain ⟨seqS, hseqS⟩ := hD_count.exists_eq_range
    (hD_dense.nonempty_iff.2 ⟨⟨0, h0_B₁⟩⟩)
  let g_seq : ℕ → E → ℝ := fun n ↦ (seqS n).1
  have hg_B₁ : ∀ n, g_seq n ∈ B₁ := fun n ↦ (seqS n).2
  have hint3 : Integrable (fun u : E ↦ 1 + ‖u‖ ^ 3) P :=
    (integrable_const 1).add (hP.integrable_norm_pow 3)
  have heq : (fun w : κ → E ↦ dualNormGs s (empiricalProcessGn P w)) =
      fun w ↦ ⨆ n : ℕ, |empiricalProcessGn P w (g_seq n)| := by
    ext w
    let M_w := Real.sqrt (Fintype.card κ) *
      (ProbabilityTheory.empiricalExpectation w (fun u ↦ 1 + ‖u‖ ^ 3) + ∫ u, (1 + ‖u‖ ^ 3) ∂P)
    have hbdd_n : BddAbove (range fun n : ℕ ↦ |empiricalProcessGn P w (g_seq n)|) :=
      ⟨M_w, by
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [empiricalProcessGn_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (abs_emp_sub_integral_le_of_mem_C1 hint3 w
            (unitBall_weightedSpaceGs_subset d s (hg_B₁ n)))
          (Real.sqrt_nonneg _)⟩
    have hbdd_B₁ : BddAbove (range fun f : {f // f ∈ B₁} ↦ |empiricalProcessGn P w f.1|) :=
      ⟨M_w, by
        rintro _ ⟨f, rfl⟩
        dsimp only
        rw [empiricalProcessGn_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (abs_emp_sub_integral_le_of_mem_C1 hint3 w (unitBall_weightedSpaceGs_subset d s f.2))
          (Real.sqrt_nonneg _)⟩
    have : Nonempty {f : E → ℝ // f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1} := ⟨⟨0, h0_B₁⟩⟩
    rw [dualNormGs_def]
    refine le_antisymm ?_ (ciSup_le fun n ↦ le_ciSup hbdd_B₁ ⟨g_seq n, hg_B₁ n⟩)
    refine ciSup_le fun f ↦ ?_
    have hf1 := unitBall_weightedSpaceGs_subset d s f.2
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hf1
    obtain ⟨u_seq, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (hD_dense ⟨⟨f.1, hf1.1.continuous⟩, f.2⟩)
    have hpt : ∀ y : E, Tendsto (fun m ↦ ((u_seq m).1 : C(E, ℝ)) y) atTop (𝓝 (f.1 y)) :=
      fun y ↦ tendsto_nhds.2 fun U hU hy ↦
        (ContinuousMap.tendsto_nhds_compactOpen.1
          (continuous_subtype_val.continuousAt.tendsto.comp hu_tend))
          {y} isCompact_singleton U hU (by simp [MapsTo, hy]) |>.mono
          fun _ ha ↦ ha (mem_singleton y)
    have hemp_t : Tendsto (fun m ↦ ProbabilityTheory.empiricalExpectation w ((u_seq m).1 : E → ℝ))
        atTop (𝓝 (ProbabilityTheory.empiricalExpectation w f.1)) := by
      simp only [ProbabilityTheory.empiricalExpectation_def]
      exact ((continuous_finsetSum Finset.univ fun i _ ↦
        continuous_apply i).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 fun i ↦ hpt (w i))).const_mul _
    have hint_t := tendsto_integral_of_dominated_convergence (fun u ↦ 1 + ‖u‖ ^ 3)
      (fun m ↦ (u_seq m).1.continuous.aestronglyMeasurable) hint3
      (fun m ↦ ae_of_all P fun u ↦ by
        have hm1 := unitBall_weightedSpaceGs_subset d s (u_seq m).2
        rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hm1
        rw [Real.norm_eq_abs]; simpa using hm1.2.1 u)
      (ae_of_all P hpt)
    have hG_t : Tendsto (fun m ↦ |empiricalProcessGn P w ((u_seq m).1 : E → ℝ)|)
        atTop (𝓝 |empiricalProcessGn P w f.1|) := by
      simp only [empiricalProcessGn_def]
      exact ((hemp_t.sub hint_t).const_mul _).abs
    refine le_of_tendsto hG_t (Eventually.of_forall fun m ↦ ?_)
    rcases (hseqS ▸ hu_mem m : u_seq m ∈ range seqS) with ⟨n, hn⟩
    have hfn_eq : ((u_seq m).1 : E → ℝ) = g_seq n :=
      congr_arg (fun z : S_map ↦ (z.1 : E → ℝ)) hn.symm
    rw [hfn_eq]
    exact le_ciSup hbdd_n n
  rw [heq]
  have hcont_n : ∀ n : ℕ, Continuous (fun w : κ → E ↦ |empiricalProcessGn P w (g_seq n)|) :=
    fun n ↦ by
      simp only [empiricalProcessGn_def, ProbabilityTheory.empiricalExpectation_def]
      exact (continuous_const.mul ((continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦
          (seqS n).1.continuous.comp (continuous_apply i))).sub continuous_const)).abs
  exact Measurable.iSup fun n ↦ (hcont_n n).measurable

/-- Uniform $n$-independent second-moment bound $\mathbb{E}[\|\mathbb{G}_n\|'_s{}^2] \le
C_{s, d} (1 + \sigma^d)(1 + \sigma^{2 \max(3, s+1)})$ when $d < 2 s$
(`sinkhornFINAL.tex:346–359`). -/
theorem integral_dualNormGs_empiricalProcessGn_sq_le {d s : ℕ} [NeZero d] (hds : d < 2 * s) :
    ∃ C_sd : ℝ, 0 < C_sd ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {σ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
      IsEuclideanSubgaussian σ P →
      ∀ {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      ∀ n : ℕ,
        let w : Ω₀ → Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X i ω;
        Integrable (fun ω ↦ (dualNormGs s (empiricalProcessGn P (w ω))) ^ 2) μ ∧
        ∫ ω, (dualNormGs s (empiricalProcessGn P (w ω))) ^ 2 ∂μ ≤
          C_sd * (1 + σ ^ d) * (1 + σ ^ (2 * max 3 (s + 1))) := by
  obtain ⟨C_sd, hC_pos, hsup⟩ :=
    ProbabilityTheory.integral_empiricalSupDiscrepancy_weightedSmoothClass_sq_le (d := d) hds
  refine ⟨C_sd, hC_pos, fun {Ω₀} _ {μ} _ {σ P} _ hP {X} hX_m hX_ind hX_law n ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let κ := Fin (n + 1)
  let w : Ω₀ → κ → E := fun ω i ↦ X i ω
  have hw_m : Measurable w := Measurable.of_eval fun i ↦ hX_m i
  have hw_law : μ.map w = Measure.pi (fun _ : κ ↦ P) := by
    have hind : iIndepFun (fun i : κ ↦ X i) μ := hX_ind.precomp Fin.val_injective
    have hmap := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i : κ ↦ (hX_m i).aemeasurable)).1 hind
    rw [show w = fun ω (i : κ) ↦ X i ω from rfl, hmap]
    congr 1; funext i; exact (hX_law i).map_eq
  have hint3 : Integrable (fun u : E ↦ 1 + ‖u‖ ^ 3) P :=
    (integrable_const 1).add (hP.integrable_norm_pow 3)
  have : Nonempty {f : E → ℝ // f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1} :=
    ⟨⟨0, (zero_mem_weightedSpaceGs d s).1, (zero_mem_weightedSpaceGs d s).2.le.trans zero_le_one⟩⟩
  have hbdd_C1 : ∀ x : κ → E, BddAbove ((fun f : E → ℝ ↦
      |ProbabilityTheory.empiricalExpectation x f - ∫ u, f u ∂P|) '' weightedClassGs d s 1) :=
    fun x ↦ ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact abs_emp_sub_integral_le_of_mem_C1 hint3 x hf⟩
  have hle_sup : ∀ x : κ → E,
      dualNormGs s (empiricalProcessGn P x) ≤
        Real.sqrt (Fintype.card κ) *
          ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x := fun x ↦ by
    rw [dualNormGs_def]
    refine ciSup_le fun f ↦ ?_
    rw [empiricalProcessGn_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy (hbdd_C1 x)
        (unitBall_weightedSpaceGs_subset d s f.2))
      (Real.sqrt_nonneg _)
  have hpi_bound := hsup (κ := κ) hP.sigma_pos zero_lt_one P hP
  simp only [one_pow, mul_one] at hpi_bound
  have hnn_dual : ∀ x : κ → E, 0 ≤ dualNormGs s (empiricalProcessGn P x) := fun x ↦ by
    by_cases hbdd : BddAbove (range fun f : {f // f ∈ weightedSpaceGs d s ∧ normGs s f ≤ 1} ↦
        |empiricalProcessGn P x f.1|)
    · exact (abs_nonneg _).trans (le_ciSup hbdd ⟨0, (zero_mem_weightedSpaceGs d s).1,
        (zero_mem_weightedSpaceGs d s).2.le.trans zero_le_one⟩)
    · rw [dualNormGs_def, Real.iSup_of_not_bddAbove hbdd]
  have hdom_pi : ∀ x : κ → E, (dualNormGs s (empiricalProcessGn P x)) ^ 2 ≤
      (Fintype.card κ : ℝ) *
        (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
          ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2 := fun x ↦ by
    have hupper : dualNormGs s (empiricalProcessGn P x) ≤
        Real.sqrt (Fintype.card κ) *
          (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
            ∫ u, (1 + ‖u‖ ^ 3) ∂P) := by
      rw [dualNormGs_def]
      refine ciSup_le fun f ↦ ?_
      rw [empiricalProcessGn_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (abs_emp_sub_integral_le_of_mem_C1 hint3 x (unitBall_weightedSpaceGs_subset d s f.2))
        (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ (hnn_dual x) hupper 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hint_dom_ω : Integrable (fun ω ↦ (Fintype.card κ : ℝ) *
      (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3) +
        ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) μ := by
    have hpt_le : ∀ ω, (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3) +
        ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2 ≤
        2 * ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) +
          2 * (∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2 := fun ω ↦ by
      have hcs : (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3)) ^ 2 ≤
          ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) := by
        rw [ProbabilityTheory.empiricalExpectation_def,
          ProbabilityTheory.empiricalExpectation_def, mul_pow]
        have hsq_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
          (fun _ ↦ (1 : ℝ)) (fun i ↦ 1 + ‖w ω i‖ ^ 3)
        simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          one_mul] at hsq_sum
        calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (∑ i : κ, (1 + ‖w ω i‖ ^ 3)) ^ 2
          _ ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
                ((Fintype.card κ : ℝ) * ∑ i : κ, (1 + ‖w ω i‖ ^ 3) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_sum (by positivity)
          _ = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (1 + ‖w ω i‖ ^ 3) ^ 2 := by
              field_simp [hcard_pos.ne']
      nlinarith [sq_nonneg (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3) -
        ∫ u, (1 + ‖u‖ ^ 3) ∂P)]
    have hint_u6 : Integrable (fun u : E ↦ (1 + ‖u‖ ^ 3) ^ 2) P := by
      have heq : (fun u : E ↦ (1 + ‖u‖ ^ 3) ^ 2) = fun u ↦ 1 + 2 * ‖u‖ ^ 3 + ‖u‖ ^ 6 := by
        ext u; ring
      rw [heq]
      exact ((integrable_const 1).add ((hP.integrable_norm_pow 3).const_mul 2)).add
        (hP.integrable_norm_pow 6)
    have hint_emp6 : Integrable (fun ω ↦
        ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2)) μ :=
      ProbabilityTheory.integrable_empiricalExpectation (fun i : κ ↦ hX_m i)
        (fun i : κ ↦ (hX_law i).map_eq) hint_u6
    have hm_d_base : Measurable (fun x : κ → E ↦
        (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
          ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) := by
      simp only [ProbabilityTheory.empiricalExpectation_def]
      exact (((measurable_const.mul
        (Finset.measurable_sum Finset.univ fun (i : κ) _ ↦
          measurable_const.add ((measurable_pi_apply i).norm.pow_const 3))).add
          measurable_const).pow_const 2)
    have hm_lhs : Measurable (fun ω ↦ (Fintype.card κ : ℝ) *
        (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3) +
          ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) :=
      measurable_const.mul (hm_d_base.comp hw_m)
    exact (((hint_emp6.const_mul 2).add (integrable_const _)).const_mul
      (Fintype.card κ : ℝ)).mono' hm_lhs.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hpt_le ω) (Nat.cast_nonneg _))
  have hm_dual : Measurable (fun x : κ → E ↦ (dualNormGs s (empiricalProcessGn P x)) ^ 2) :=
    (measurable_dualNormGs_empiricalProcessGn hP).pow_const 2
  have hint_dual : Integrable (fun ω ↦ (dualNormGs s (empiricalProcessGn P (w ω))) ^ 2) μ :=
    hint_dom_ω.mono' (hm_dual.comp hw_m).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom_pi (w ω))
  refine ⟨hint_dual, ?_⟩
  have hmap_int : ∫ ω, (dualNormGs s (empiricalProcessGn P (w ω))) ^ 2 ∂μ =
      ∫ x, (dualNormGs s (empiricalProcessGn P x)) ^ 2 ∂Measure.pi (fun _ : κ ↦ P) := by
    rw [← hw_law, integral_map hw_m.aemeasurable hm_dual.aestronglyMeasurable]
  rw [hmap_int]
  have hpt_sq : ∀ x : κ → E, (dualNormGs s (empiricalProcessGn P x)) ^ 2 ≤
      (Fintype.card κ : ℝ) *
        (ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x) ^ 2 :=
    fun x ↦ (pow_le_pow_left₀ (hnn_dual x) (hle_sup x) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
  have h0_C1 : (0 : E → ℝ) ∈ weightedClassGs d s 1 :=
    unitBall_weightedSpaceGs_subset d s ⟨(zero_mem_weightedSpaceGs d s).1,
      (zero_mem_weightedSpaceGs d s).2.le.trans zero_le_one⟩
  let S₁ : Set C(E, ℝ) := {φ | (φ : E → ℝ) ∈ weightedClassGs d s 1}
  obtain ⟨D₁, hD₁_cnt, hD₁_dense⟩ := TopologicalSpace.exists_countable_dense S₁
  obtain ⟨seq₁, hseq₁⟩ := hD₁_cnt.exists_eq_range (hD₁_dense.nonempty_iff.2 ⟨⟨0, h0_C1⟩⟩)
  let g₁ : ℕ → E → ℝ := fun k ↦ (seq₁ k).1
  have hg₁_mem : ∀ k, g₁ k ∈ weightedClassGs d s 1 := fun k ↦ (seq₁ k).2
  have hsup_eq_g₁ : ∀ x : κ → E,
      ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x =
        ProbabilityTheory.empiricalSupDiscrepancy P (range g₁) x := fun x ↦ by
    have hbdd_g₁ : BddAbove ((fun f : E → ℝ ↦
        |ProbabilityTheory.empiricalExpectation x f - ∫ u, f u ∂P|) '' range g₁) :=
      (hbdd_C1 x).mono (Set.image_mono (range_subset_iff.2 hg₁_mem))
    refine le_antisymm ?_
      (ProbabilityTheory.empiricalSupDiscrepancy_mono (range_subset_iff.2 hg₁_mem) (hbdd_C1 x))
    refine (ProbabilityTheory.empiricalSupDiscrepancy_le_iff
      (ProbabilityTheory.empiricalSupDiscrepancy_nonneg P (range g₁) x) (hbdd_C1 x)).2
      fun f hf ↦ ?_
    have hf' := hf
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hf'
    obtain ⟨u_seq, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (hD₁_dense ⟨⟨f, hf'.1.continuous⟩, hf⟩)
    have hpt : ∀ y : E, Tendsto (fun m ↦ ((u_seq m).1 : C(E, ℝ)) y) atTop (𝓝 (f y)) :=
      fun y ↦ tendsto_nhds.2 fun U hU hy ↦
        (ContinuousMap.tendsto_nhds_compactOpen.1
          (continuous_subtype_val.continuousAt.tendsto.comp hu_tend))
          {y} isCompact_singleton U hU (by simp [MapsTo, hy]) |>.mono
          fun _ ha ↦ ha (mem_singleton y)
    have hemp_t : Tendsto (fun m ↦ ProbabilityTheory.empiricalExpectation x ((u_seq m).1 : E → ℝ))
        atTop (𝓝 (ProbabilityTheory.empiricalExpectation x f)) := by
      simp only [ProbabilityTheory.empiricalExpectation_def]
      exact ((continuous_finsetSum Finset.univ fun i _ ↦
        continuous_apply i).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 fun i ↦ hpt (x i))).const_mul _
    have hint_t := tendsto_integral_of_dominated_convergence (fun u ↦ 1 + ‖u‖ ^ 3)
      (fun m ↦ (u_seq m).1.continuous.aestronglyMeasurable) hint3
      (fun m ↦ ae_of_all P fun u ↦ by
        have hm1 : ((u_seq m).1 : E → ℝ) ∈ weightedClassGs d s 1 := (u_seq m).2
        rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hm1
        rw [Real.norm_eq_abs]; simpa using hm1.2.1 u)
      (ae_of_all P hpt)
    refine le_of_tendsto (hemp_t.sub hint_t).abs (Eventually.of_forall fun m ↦ ?_)
    rcases (hseq₁ ▸ hu_mem m : u_seq m ∈ range seq₁) with ⟨k, hk⟩
    have hfk : ((u_seq m).1 : E → ℝ) = g₁ k :=
      congr_arg (fun z : S₁ ↦ (z.1 : E → ℝ)) hk.symm
    rw [hfk]
    exact ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd_g₁ ⟨k, rfl⟩
  have hm_sup : Measurable (fun x : κ → E ↦
      ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x) := by
    simp_rw [hsup_eq_g₁]
    exact ProbabilityTheory.measurable_empiricalSupDiscrepancy P (countable_range g₁)
      fun _ ⟨k, hEq⟩ ↦ hEq ▸ (seq₁ k).1.continuous.measurable
  have hint_sup_pi : Integrable (fun x : κ → E ↦
      (ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x) ^ 2)
      (Measure.pi fun _ : κ ↦ P) := by
    have hint_dom_pi : Integrable (fun x : κ → E ↦
        (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
          ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) (Measure.pi fun _ : κ ↦ P) := by
      have hm_d : Measurable (fun x : κ → E ↦
          (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
            ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) := by
        simp only [ProbabilityTheory.empiricalExpectation_def]
        exact (((measurable_const.mul
          (Finset.measurable_sum Finset.univ fun (i : κ) _ ↦
            measurable_const.add ((measurable_pi_apply i).norm.pow_const 3))).add
            measurable_const).pow_const 2)
      have hint_w := hint_dom_ω.const_mul (Fintype.card κ : ℝ)⁻¹
      have heq_w : (fun ω ↦ (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) *
          (ProbabilityTheory.empiricalExpectation (w ω) (fun u ↦ 1 + ‖u‖ ^ 3) +
            ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2)) =
          (fun x : κ → E ↦ (ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
            ∫ u, (1 + ‖u‖ ^ 3) ∂P) ^ 2) ∘ w := by
        ext ω; dsimp only [Function.comp_apply]; field_simp [hcard_pos.ne']
      rw [heq_w, ← integrable_map_measure hm_d.aestronglyMeasurable hw_m.aemeasurable, hw_law]
        at hint_w
      exact hint_w
    refine hint_dom_pi.mono' (hm_sup.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (ProbabilityTheory.empiricalSupDiscrepancy_nonneg P _ x) ?_ 2
    have hdom_nn : 0 ≤ ProbabilityTheory.empiricalExpectation x (fun u ↦ 1 + ‖u‖ ^ 3) +
        ∫ u, (1 + ‖u‖ ^ 3) ∂P :=
      add_nonneg (by
        rw [ProbabilityTheory.empiricalExpectation_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (integral_nonneg fun _ ↦ by positivity)
    exact (ProbabilityTheory.empiricalSupDiscrepancy_le_iff hdom_nn (hbdd_C1 x)).2
      fun f hf ↦ abs_emp_sub_integral_le_of_mem_C1 hint3 x hf
  have hint_dual_pi : Integrable (fun x : κ → E ↦ (dualNormGs s (empiricalProcessGn P x)) ^ 2)
      (Measure.pi fun _ : κ ↦ P) := by
    rwa [← hw_law, integrable_map_measure hm_dual.aestronglyMeasurable hw_m.aemeasurable]
  calc ∫ x, (dualNormGs s (empiricalProcessGn P x)) ^ 2 ∂Measure.pi (fun _ : κ ↦ P)
    _ ≤ ∫ x, (Fintype.card κ : ℝ) *
          (ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x) ^ 2
          ∂Measure.pi (fun _ : κ ↦ P) :=
        integral_mono hint_dual_pi (hint_sup_pi.const_mul _) hpt_sq
    _ = (Fintype.card κ : ℝ) *
          ∫ x, (ProbabilityTheory.empiricalSupDiscrepancy P (weightedClassGs d s 1) x) ^ 2
          ∂Measure.pi (fun _ : κ ↦ P) := integral_const_mul _ _
    _ ≤ (Fintype.card κ : ℝ) *
          (C_sd * (1 + σ ^ d) * (1 + σ ^ (2 * max 3 (s + 1))) / (Fintype.card κ : ℝ)) :=
        mul_le_mul_of_nonneg_left hpi_bound (Nat.cast_nonneg _)
    _ = C_sd * (1 + σ ^ d) * (1 + σ ^ (2 * max 3 (s + 1))) := by
        field_simp [hcard_pos.ne']

end Papers.arxiv_2204_09105
