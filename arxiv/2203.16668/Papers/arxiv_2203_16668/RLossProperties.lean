module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v1), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.RLossDefs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.L2Space

/-!
# $R$-Loss Properties: Pythagorean Decomposition, Nuisance Invariance, and Misspecification

This module formalizes the core theoretical properties of the multi-treatment $R$-loss:
the Pythagorean risk decomposition, characterization of $R$-loss risk minimizers, nuisance
invariance and excess risk identity (`Proposition 1`, Appendix A.1), two-action propensity-weighted
excess risk identity (Section 3.4), domination of $R$-loss misspecification error by squared-error
misspecification (`Proposition 2`, Appendix A.2), and localized rate absorption (Appendix A.3) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.rLossRisk_eq_add`, `Papers.arxiv_2203_16668.rLossMinRisk_eq`,
  `Papers.arxiv_2203_16668.mem_argmin_rLossRisk_iff`,
  `Papers.arxiv_2203_16668.isTreatmentEffectDecomp_minimizes_rLossRisk`,
  `Papers.arxiv_2203_16668.exists_hStar_ae_of_minimizer_pos`: Pythagorean risk decomposition
  and characterization of $R$-loss risk minimizers as treatment effect models.
- `Papers.arxiv_2203_16668.rLossExcessRisk_eq_canonical`,
  `Papers.arxiv_2203_16668.rLossExcessRisk_eq_expectation_sq` (`Proposition 1`): nuisance
  invariance of $R$-loss excess risk and quadratic excess risk identity.
- `Papers.arxiv_2203_16668.rLossExcessRiskCanonical_eq_two_action`: exact two-action
  propensity-weighted formula $\mathbb{E}_x[p(a_0|x)p(a_1|x)(\tau_g(x)-\tau^*(x))^2]$.
- `Papers.arxiv_2203_16668.rLossExcessRiskCanonical_eq_sqLoss_sub`,
  `Papers.arxiv_2203_16668.rLossExcessRiskCanonical_le_sqLoss`,
  `Papers.arxiv_2203_16668.rLossMisspecification_le_sqLoss` (`Proposition 2`): variance-bias
  decomposition and $B \le B_{\mathrm{sq}}$.
- `Papers.arxiv_2203_16668.sup_sqrt_mul_le_three_halves_add`: Appendix A.3 rate absorption
  inequality $\max(r^*, \sqrt{B r^*}) \le \frac{3}{2}(r^* + B)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Section 3.2 & Appendix A.1:
  `rLossRisk_eq_add`, `rLossMinRisk_eq`, `mem_argmin_rLossRisk_iff`,
  `exists_hStar_ae_of_minimizer_pos`, `rLossExcessRisk_eq_expectation_sq`.
- Section 3.2 & Appendix A.2: `rLossExcessRiskCanonical_eq_sqLoss_sub`,
  `rLossExcessRiskCanonical_le_sqLoss`, `rLossMisspecification_le_sqLoss`.
- Section 3.4: `rLossExcessRiskCanonical_eq_two_action`.
- Appendix A.3 (Eq. (12)): `sup_sqrt_mul_le_three_halves_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2203_16668

section Helpers

private lemma integrable_of_bound_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma memLp_two_of_bound_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_bound_of_measurable μ (hf.pow_const 2) (C ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (f ω), hC ω]) (hC ω)

private lemma integrable_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g μ) : Integrable (fun ω ↦ f ω * g ω) μ := by
  refine (hg.norm.const_mul C).mono' (hf.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg (g ω))

private lemma measurable_eval_action {X : Type*} [MeasurableSpace X]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {h : X → A → ℝ} (hh : ∀ a, Measurable (fun x ↦ h x a)) :
    Measurable (fun z : X × A × unitInterval ↦ h z.1 z.2.1) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [show (fun z : X × A × unitInterval ↦ h z.1 z.2.1) =
      fun z ↦ ∑ a : A, if z.2.1 = a then h z.1 a else 0 from funext fun z ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
      ((hh a).comp measurable_fst) measurable_const

private lemma measurable_reward_sub_condMeanReward {X : Type*} [MeasurableSpace X]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    Measurable (fun z : X × A × unitInterval ↦ (z.2.2 : ℝ) - condMeanReward D z.1 z.2.1) :=
  (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub
    (measurable_eval_action (measurable_condMeanReward D))

private lemma integrable_reward_sub_condMeanReward_mul {X : Type*} [MeasurableSpace X]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) {ψ : X × A × unitInterval → ℝ}
    (hψ : Integrable ψ (inducedDataDist D p)) :
    Integrable (fun z : X × A × unitInterval ↦
      ((z.2.2 : ℝ) - condMeanReward D z.1 z.2.1) * ψ z) (inducedDataDist D p) := by
  refine integrable_mul_of_bound
    (measurable_reward_sub_condMeanReward D).aestronglyMeasurable 1 (fun z ↦ ?_) hψ
  rw [abs_le]
  constructor <;> linarith [unitInterval.nonneg z.2.2, unitInterval.le_one z.2.2,
    condMeanReward_nonneg D z.1 z.2.1, condMeanReward_le_one D z.1 z.2.1]

end Helpers

/-! ### 1. Pythagorean Decomposition and Excess Risk Identity -/

section ExcessRiskIdentity

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

private lemma integrable_centeredModel
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h) :
    Integrable (fun z : X × A × unitInterval ↦ centeredModel p h z.1 z.2.1)
      (inducedDataDist D p) :=
  integrable_of_bound_of_measurable (inducedDataDist D p)
    (IsBoundedMeasurableModel.measurable_centeredModel hh p) (2 * hh.exists_bound.choose)
    fun z ↦ abs_centeredModel_le p h z.1 z.2.1 (hh.exists_bound.choose_spec z.1)

private lemma integrable_centeredModel_sq
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h) :
    Integrable (fun z : X × A × unitInterval ↦ (centeredModel p h z.1 z.2.1) ^ 2)
      (inducedDataDist D p) :=
  (memLp_two_of_bound_of_measurable (inducedDataDist D p)
    (IsBoundedMeasurableModel.measurable_centeredModel hh p) (2 * hh.exists_bound.choose)
    fun z ↦ abs_centeredModel_le p h z.1 z.2.1 (hh.exists_bound.choose_spec z.1)).integrable_sq

private lemma integrable_centeredModel_mul
    (D : Measure (X × (A → unitInterval)))
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h)
    {ψ : X × A × unitInterval → ℝ} (hψ : Integrable ψ (inducedDataDist D p)) :
    Integrable (fun z : X × A × unitInterval ↦ centeredModel p h z.1 z.2.1 * ψ z)
      (inducedDataDist D p) :=
  integrable_mul_of_bound
    (IsBoundedMeasurableModel.measurable_centeredModel hh p).aestronglyMeasurable
    (2 * hh.exists_bound.choose)
    (fun z ↦ abs_centeredModel_le p h z.1 z.2.1 (hh.exists_bound.choose_spec z.1)) hψ

private lemma integral_sq_add_sub_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable (fun z ↦ u z ^ 2) P) (hv : Integrable (fun z ↦ v z ^ 2) P)
    (huv : Integrable (fun z ↦ u z * v z) P) :
    ∫ z, (u z ^ 2 + v z ^ 2 - 2 * (u z * v z)) ∂P =
      (∫ z, u z ^ 2 ∂P) + (∫ z, v z ^ 2 ∂P) - 2 * ∫ z, u z * v z ∂P := by
  have h12 : Integrable (fun z ↦ u z ^ 2 + v z ^ 2) P := hu.add hv
  rw [integral_sub h12 (huv.const_mul 2), integral_add hu hv, integral_const_mul]

/-- Pythagorean decomposition of multi-treatment $R$-loss risk: for any $L^2(D_{\mathcal{X}})$
nuisance estimate $\hat{\mu}$ and bounded measurable model $g$,
$\mathcal{R}_p(g) = \mathcal{R}_p(f^*) +
\mathbb{E}_{D(p)}\big[\langle e_a - p(x), g(x, \cdot) - f^*(x, \cdot) \rangle^2\big]$. -/
theorem rLossRisk_eq_add
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossRisk D p μhat g =
      rLossRisk D p μhat (condMeanReward D) + rLossExcessRiskCanonical D p g := by
  let P := inducedDataDist D p
  let fStar := condMeanReward D
  let μ := condRealizedReward D p
  let Afun : X × A × unitInterval → ℝ :=
    fun z ↦ (z.2.2 : ℝ) - μhat z.1 - centeredModel p fStar z.1 z.2.1
  let Bfun : X × A × unitInterval → ℝ :=
    fun z ↦ centeredModel p (g - fStar) z.1 z.2.1
  have hA_eq : ∀ z, Afun z = ((z.2.2 : ℝ) - fStar z.1 z.2.1) + (μ z.1 - μhat z.1) := by
    intro z; simp only [Afun, centeredModel_apply, μ, condRealizedReward_apply, fStar]; ring
  have h_sq_eq : ∀ z,
      ((z.2.2 : ℝ) - μhat z.1 - centeredModel p g z.1 z.2.1) ^ 2 =
        Afun z ^ 2 + Bfun z ^ 2 - 2 * (Afun z * Bfun z) := by
    intro z
    have hsub : (z.2.2 : ℝ) - μhat z.1 - centeredModel p g z.1 z.2.1 = Afun z - Bfun z := by
      simp only [Afun, Bfun, centeredModel_sub]; ring
    rw [hsub]; ring
  have hgf_bm : IsBoundedMeasurableModel (g - fStar) :=
    hg.sub (isBoundedMeasurableModel_condMeanReward D)
  have hB_sq_int : Integrable (fun z ↦ Bfun z ^ 2) P := integrable_centeredModel_sq D p hgf_bm
  have hμhat_P : MemLp (fun z : X × A × unitInterval ↦ μhat z.1) 2 P :=
    hμhat.comp_measurePreserving (measurePreserving_fst_inducedDataDist D p)
  have hA_memLp : MemLp Afun 2 P := by
    have hbdd_meas : Measurable (fun z : X × A × unitInterval ↦
        (z.2.2 : ℝ) - fStar z.1 z.2.1 + μ z.1) :=
      (measurable_reward_sub_condMeanReward D).add
        ((measurable_condRealizedReward D p).comp measurable_fst)
    have hbdd_memLp := memLp_two_of_bound_of_measurable P hbdd_meas 3 fun z ↦ by
      rw [abs_le]
      have hμb := abs_le.mp (abs_condRealizedReward_le_one D p z.1)
      constructor <;> linarith [unitInterval.nonneg z.2.2, unitInterval.le_one z.2.2,
        condMeanReward_nonneg D z.1 z.2.1, condMeanReward_le_one D z.1 z.2.1]
    have hA_eq' : Afun = (fun z : X × A × unitInterval ↦
        (z.2.2 : ℝ) - fStar z.1 z.2.1 + μ z.1) - (fun z ↦ μhat z.1) := by
      ext z; simp only [Pi.sub_apply, hA_eq z]; ring
    rw [hA_eq']; exact hbdd_memLp.sub hμhat_P
  have hAB_int : Integrable (fun z ↦ Afun z * Bfun z) P := by
    rw [show (fun z ↦ Afun z * Bfun z) = fun z ↦ Bfun z * Afun z from funext fun _ ↦ mul_comm _ _]
    exact integrable_centeredModel_mul D p hgf_bm (hA_memLp.integrable one_le_two)
  have hcross : ∫ z, Afun z * Bfun z ∂P = 0 := by
    have hsplit : ∀ z, Afun z * Bfun z =
        ((z.2.2 : ℝ) - fStar z.1 z.2.1) * Bfun z + (μ z.1 - μhat z.1) * Bfun z := fun z ↦ by
      rw [hA_eq z]; ring
    have hB_int : Integrable Bfun P := integrable_centeredModel D p hgf_bm
    have h2 : Integrable (fun z : X × A × unitInterval ↦ (μ z.1 - μhat z.1) * Bfun z) P := by
      have hμ_int : Integrable (fun z : X × A × unitInterval ↦ μ z.1) P :=
        integrable_of_bound_of_measurable P
          ((measurable_condRealizedReward D p).comp measurable_fst) 1
          fun z ↦ abs_condRealizedReward_le_one D p z.1
      rw [show (fun z : X × A × unitInterval ↦ (μ z.1 - μhat z.1) * Bfun z) =
          fun z ↦ Bfun z * (μ z.1 - μhat z.1) from funext fun _ ↦ mul_comm _ _]
      exact integrable_centeredModel_mul D p hgf_bm (hμ_int.sub (hμhat_P.integrable one_le_two))
    simp_rw [hsplit]
    rw [integral_add (integrable_reward_sub_condMeanReward_mul D p hB_int) h2,
      integral_inducedDataDist_sub_condMeanReward_mul D p hB_int, zero_add,
      integral_inducedDataDist_fst_snd D p
        (g := fun x a ↦ (μ x - μhat x) * centeredModel p (g - fStar) x a) h2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfact : ∀ a : A, (p x).real {a} * ((μ x - μhat x) * centeredModel p (g - fStar) x a) =
        (μ x - μhat x) * ((p x).real {a} * centeredModel p (g - fStar) x a) := fun a ↦ by ring
    dsimp only; simp_rw [hfact, ← Finset.mul_sum, sum_mul_centeredModel p (g - fStar) x,
      mul_zero, Pi.zero_apply]
  rw [rLossRisk_def]
  change ∫ z, ((z.2.2 : ℝ) - μhat z.1 - centeredModel p g z.1 z.2.1) ^ 2 ∂P =
    rLossRisk D p μhat fStar + rLossExcessRiskCanonical D p g
  simp_rw [h_sq_eq]
  rw [integral_sq_add_sub_two_mul hA_memLp.integrable_sq hB_sq_int hAB_int,
    hcross, mul_zero, sub_zero, rLossRisk_def, rLossExcessRiskCanonical_def]

/-- For any $L^2(D_{\mathcal{X}})$ nuisance estimate $\hat{\mu}$, the minimum $R$-loss risk
$\inf_{g'} \mathcal{R}_p(g')$ over bounded measurable models is attained at $f^*$. -/
theorem rLossMinRisk_eq
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) :
    rLossMinRisk D p μhat = rLossRisk D p μhat (condMeanReward D) := by
  have : Nonempty {g' : X → A → ℝ // IsBoundedMeasurableModel g'} :=
    ⟨⟨0, isBoundedMeasurableModel_zero⟩⟩
  rw [rLossMinRisk_def]
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun g' : {g' : X → A → ℝ // IsBoundedMeasurableModel g'} ↦
        rLossRisk D p μhat g'.1) :=
      ⟨0, by rintro _ ⟨g', rfl⟩; exact rLossRisk_nonneg D p μhat g'.1⟩
    exact ciInf_le hbdd ⟨condMeanReward D, isBoundedMeasurableModel_condMeanReward D⟩
  · refine le_ciInf fun ⟨g', hg'⟩ ↦ ?_
    rw [rLossRisk_eq_add D p hμhat hg']
    exact le_add_of_nonneg_right (rLossExcessRiskCanonical_nonneg D p g')

/-- Characterization of $R$-loss risk minimizers among bounded measurable models:
$g^* \in \arg\min_{g'} \mathcal{R}_p(g')$ if and only if
$\langle e_a - p(x), f^*(x, \cdot) - g^*(x, \cdot) \rangle = 0$ almost everywhere under $D(p)$. -/
theorem mem_argmin_rLossRisk_iff
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar) :
    (∀ g', IsBoundedMeasurableModel g' → rLossRisk D p μhat gStar ≤ rLossRisk D p μhat g') ↔
      ∀ᵐ z ∂(inducedDataDist D p), centeredModel p (condMeanReward D - gStar) z.1 z.2.1 = 0 := by
  have hsq_eq : (fun z : X × A × unitInterval ↦
      (centeredModel p (gStar - condMeanReward D) z.1 z.2.1) ^ 2) =
      fun z ↦ (centeredModel p (condMeanReward D - gStar) z.1 z.2.1) ^ 2 := funext fun z ↦ by
    rw [show gStar - condMeanReward D = -(condMeanReward D - gStar) from funext fun x ↦ by
      ext a; simp, centeredModel_neg, neg_sq]
  have hint_sq : Integrable (fun z : X × A × unitInterval ↦
      (centeredModel p (condMeanReward D - gStar) z.1 z.2.1) ^ 2) (inducedDataDist D p) :=
    integrable_centeredModel_sq D p ((isBoundedMeasurableModel_condMeanReward D).sub hgStar)
  constructor
  · intro hmin
    have hle := hmin (condMeanReward D) (isBoundedMeasurableModel_condMeanReward D)
    rw [rLossRisk_eq_add D p hμhat hgStar] at hle
    have hcan0 : rLossExcessRiskCanonical D p gStar = 0 :=
      le_antisymm (by linarith) (rLossExcessRiskCanonical_nonneg D p gStar)
    rw [rLossExcessRiskCanonical_def, hsq_eq] at hcan0
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hcan0]
      with z hz
    exact sq_eq_zero_iff.mp hz
  · intro hae g' hg'
    have hcan0 : rLossExcessRiskCanonical D p gStar = 0 := by
      rw [rLossExcessRiskCanonical_def, hsq_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      rw [Pi.zero_apply, hz]; norm_num
    rw [rLossRisk_eq_add D p hμhat hgStar, hcan0, add_zero, rLossRisk_eq_add D p hμhat hg']
    exact le_add_of_nonneg_right (rLossExcessRiskCanonical_nonneg D p g')

/-- Every bounded measurable treatment effect model $g^*$ in a reward decomposition minimizes
`rLossRisk D p μhat`. -/
theorem isTreatmentEffectDecomp_minimizes_rLossRisk
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    ∀ g', IsBoundedMeasurableModel g' → rLossRisk D p μhat gStar ≤ rLossRisk D p μhat g' := by
  rw [isTreatmentEffectDecomp_iff] at hDecomp
  rw [mem_argmin_rLossRisk_iff D p hμhat hgStar]
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [show condMeanReward D - gStar = fun x _ ↦ hStar x from funext fun x ↦ by
    ext a; simp [hDecomp x a], centeredModel_const]

/-- Whenever $p(a \mid x) > 0$ everywhere and $g^*$ minimizes `rLossRisk D p μhat`, then for
$D_{\mathcal{X}}$-almost every context $x$, $g^*(x, a) + h^*(x) = f^*(x, a)$ holds for all
actions $a \in \mathcal{A}$ with $h^*(x) = \sum_{a'} p(a' \mid x)(f^*(x, a') - g^*(x, a'))$. -/
theorem exists_hStar_ae_of_minimizer_pos
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    (hp_pos : ∀ x a, 0 < (p x).real {a})
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    (hMin : ∀ g', IsBoundedMeasurableModel g' → rLossRisk D p μhat gStar ≤ rLossRisk D p μhat g') :
    ∀ᵐ x ∂(contextMarginal D), ∀ a : A,
      gStar x a + (∑ a' : A, (p x).real {a'} * (condMeanReward D x a' - gStar x a')) =
        condMeanReward D x a := by
  have hae : ∀ᵐ z ∂(inducedDataDist D p),
      centeredModel p (condMeanReward D - gStar) z.1 z.2.1 = 0 :=
    (mem_argmin_rLossRisk_iff D p hμhat hgStar).mp hMin
  have hdiff_bm := (isBoundedMeasurableModel_condMeanReward D).sub hgStar
  have hint_sq : Integrable (fun z : X × A × unitInterval ↦
      (centeredModel p (condMeanReward D - gStar) z.1 z.2.1) ^ 2) (inducedDataDist D p) :=
    integrable_centeredModel_sq D p hdiff_bm
  have hint0 : ∫ z, (centeredModel p (condMeanReward D - gStar) z.1 z.2.1) ^ 2
      ∂(inducedDataDist D p) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    rw [Pi.zero_apply, hz]; norm_num
  rw [integral_inducedDataDist_fst_snd D p
    (g := fun x a ↦ (centeredModel p (condMeanReward D - gStar) x a) ^ 2) hint_sq] at hint0
  have hint_x : Integrable (fun x ↦ ∑ a : A, (p x).real {a} *
      (centeredModel p (condMeanReward D - gStar) x a) ^ 2) (contextMarginal D) := by
    refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hmeas : Measurable (fun x ↦ (p x).real {a} *
        (centeredModel p (condMeanReward D - gStar) x a) ^ 2) :=
      ((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
        ((hdiff_bm.measurable_centeredModel_apply p a).pow_const 2)
    obtain ⟨M, hb⟩ := hdiff_bm.exists_bound
    refine integrable_of_bound_of_measurable (contextMarginal D) hmeas ((2 * M) ^ 2) fun x ↦ ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg _)]
    have habs : (centeredModel p (condMeanReward D - gStar) x a) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      have hca := abs_centeredModel_le p (condMeanReward D - gStar) x a (hb x)
      exact sq_le_sq'
        (by linarith [abs_nonneg (centeredModel p (condMeanReward D - gStar) x a), hca]) hca
    exact (mul_le_mul (by simp : (p x).real {a} ≤ 1) habs (sq_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hae_x := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    hint_x).mp hint0
  filter_upwards [hae_x] with x hx
  intro a
  rw [Pi.zero_apply] at hx
  have hterm0 : (p x).real {a} * (centeredModel p (condMeanReward D - gStar) x a) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun a' : A ↦
      (p x).real {a'} * (centeredModel p (condMeanReward D - gStar) x a') ^ 2)
      (fun a' _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ a)
    have hnn : 0 ≤ (p x).real {a} * (centeredModel p (condMeanReward D - gStar) x a) ^ 2 :=
      mul_nonneg measureReal_nonneg (sq_nonneg _)
    linarith [hx]
  have hcm0 : centeredModel p (condMeanReward D - gStar) x a = 0 := by
    rcases mul_eq_zero.mp hterm0 with h | h
    · exact absurd h (hp_pos x a).ne'
    · exact sq_eq_zero_iff.mp h
  rw [centeredModel_apply] at hcm0
  change (condMeanReward D x a - gStar x a) -
      ∑ a' : A, (p x).real {a'} * (condMeanReward D x a' - gStar x a') = 0 at hcm0
  linarith

/-- For any $L^2(D_{\mathcal{X}})$ nuisance estimate $\hat{\mu}$ and bounded measurable model $g$,
the $R$-loss excess risk $\mathcal{E}_p(g)$ equals the canonical excess risk
`rLossExcessRiskCanonical D p g` and is therefore independent of $\hat{\mu}$. -/
theorem rLossExcessRisk_eq_canonical
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossExcessRisk D p μhat g = rLossExcessRiskCanonical D p g := by
  rw [rLossExcessRisk_def, rLossRisk_eq_add D p hμhat hg, rLossMinRisk_eq D p hμhat]; ring

/-- Excess Risk Identity (`Proposition 1`): for any fixed $L^2(D_{\mathcal{X}})$ nuisance
estimate $\hat{\mu}$, any minimizer $g^* \in \arg\min_{g'} \mathcal{R}_p(g')$, and any bounded
measurable model $g$,
$\mathcal{E}_p(g) = \mathbb{E}_{D(p)}\big[\langle e_a - p(x), g(x, \cdot) - g^*(x, \cdot)
\rangle^2\big]$. -/
theorem rLossExcessRisk_eq_expectation_sq
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    (hMin : ∀ g', IsBoundedMeasurableModel g' → rLossRisk D p μhat gStar ≤ rLossRisk D p μhat g')
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossExcessRisk D p μhat g =
      ∫ z, (centeredModel p (g - gStar) z.1 z.2.1) ^ 2 ∂(inducedDataDist D p) := by
  rw [rLossExcessRisk_eq_canonical D p hμhat hg, rLossExcessRiskCanonical_def]
  symm; refine integral_congr_ae ?_
  filter_upwards [(mem_argmin_rLossRisk_iff D p hμhat hgStar).mp hMin] with z hz
  rw [show g - gStar = (g - condMeanReward D) + (condMeanReward D - gStar) from
    funext fun x ↦ by ext a; simp, centeredModel_add, hz, add_zero]

/-- Two-action propensity-weighted formula for canonical $R$-loss excess risk: when
$\mathcal{A} = \{a_0, a_1\}$ with $a_0 \neq a_1$,
$\mathcal{E}_p(g) = \mathbb{E}_{x \sim D_{\mathcal{X}}}\big[p(a_0 \mid x)\, p(a_1 \mid x)\,
(\tau_g(x) - \tau^*(x))^2\big]$, where $\tau_g(x) = g(x, a_1) - g(x, a_0)$. -/
theorem rLossExcessRiskCanonical_eq_two_action
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    (a₀ a₁ : A) (hne : a₀ ≠ a₁) (huniv : ∀ a : A, a = a₀ ∨ a = a₁)
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossExcessRiskCanonical D p g =
      ∫ x, (p x).real {a₀} * (p x).real {a₁} *
        ((g x a₁ - g x a₀) - (condMeanReward D x a₁ - condMeanReward D x a₀)) ^ 2
        ∂(contextMarginal D) := by
  classical
  have hint : Integrable (fun z : X × A × unitInterval ↦
      (centeredModel p (g - condMeanReward D) z.1 z.2.1) ^ 2) (inducedDataDist D p) :=
    integrable_centeredModel_sq D p (hg.sub (isBoundedMeasurableModel_condMeanReward D))
  rw [rLossExcessRiskCanonical_def, integral_inducedDataDist_fst_snd D p
    (g := fun x a ↦ (centeredModel p (g - condMeanReward D) x a) ^ 2) hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have huniv_eq : (Finset.univ : Finset A) = {a₀, a₁} := by ext a; simp [huniv a]
  have hp_sum : (p x).real {a₀} + (p x).real {a₁} = 1 := by
    have h := sum_measureReal_singleton p x; rwa [huniv_eq, Finset.sum_pair hne] at h
  let d₀ : ℝ := g x a₀ - condMeanReward D x a₀
  let d₁ : ℝ := g x a₁ - condMeanReward D x a₁
  have hsum_d : ∑ a' : A, (p x).real {a'} * (g - condMeanReward D) x a' =
      (p x).real {a₀} * d₀ + (p x).real {a₁} * d₁ := by
    rw [huniv_eq, Finset.sum_pair hne]; rfl
  have hc₀ : centeredModel p (g - condMeanReward D) x a₀ = (p x).real {a₁} * (d₀ - d₁) := by
    rw [centeredModel_apply, hsum_d]
    change d₀ - ((p x).real {a₀} * d₀ + (p x).real {a₁} * d₁) = (p x).real {a₁} * (d₀ - d₁)
    rw [show (p x).real {a₀} = 1 - (p x).real {a₁} by linarith]; ring
  have hc₁ : centeredModel p (g - condMeanReward D) x a₁ = (p x).real {a₀} * (d₁ - d₀) := by
    rw [centeredModel_apply, hsum_d]
    change d₁ - ((p x).real {a₀} * d₀ + (p x).real {a₁} * d₁) = (p x).real {a₀} * (d₁ - d₀)
    rw [show (p x).real {a₁} = 1 - (p x).real {a₀} by linarith]; ring
  dsimp only; rw [huniv_eq, Finset.sum_pair hne, hc₀, hc₁]
  rw [show (g x a₁ - g x a₀) - (condMeanReward D x a₁ - condMeanReward D x a₀) = d₁ - d₀ by
    simp only [d₀, d₁]; ring]
  have hfactor : (p x).real {a₀} * ((p x).real {a₁} * (d₀ - d₁)) ^ 2 +
      (p x).real {a₁} * ((p x).real {a₀} * (d₁ - d₀)) ^ 2 =
      (p x).real {a₀} * (p x).real {a₁} * ((p x).real {a₁} + (p x).real {a₀}) *
        (d₁ - d₀) ^ 2 := by ring
  rw [hfactor, add_comm ((p x).real {a₁}), hp_sum, mul_one]

end ExcessRiskIdentity

/-! ### 2. Misspecification Error Bound (Proposition 2) -/

section MisspecificationBound

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Variance-bias identity for canonical $R$-loss excess risk: for any bounded measurable model $g$,
$\mathcal{E}_p(g) = \mathbb{E}_{D(p)}\big[(g(x, a) - f^*(x, a))^2\big] -
\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\big(\sum_{a \in \mathcal{A}} p(a \mid x)
(g(x, a) - f^*(x, a))\big)^2\big]$. -/
theorem rLossExcessRiskCanonical_eq_sqLoss_sub
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossExcessRiskCanonical D p g =
      ∫ z, (g z.1 z.2.1 - condMeanReward D z.1 z.2.1) ^ 2 ∂(inducedDataDist D p) -
        ∫ x, (∑ a : A, (p x).real {a} * (g x a - condMeanReward D x a)) ^ 2
          ∂(contextMarginal D) := by
  let P := inducedDataDist D p
  let Δ : X → A → ℝ := fun x a ↦ g x a - condMeanReward D x a
  let mΔ : X → ℝ := fun x ↦ ∑ a : A, (p x).real {a} * Δ x a
  let hΔ_meas := (hg.sub (isBoundedMeasurableModel_condMeanReward D)).measurable
  obtain ⟨M, hΔ_bdd⟩ := (hg.sub (isBoundedMeasurableModel_condMeanReward D)).exists_bound
  have hmΔ_meas : Measurable mΔ := Finset.measurable_sum Finset.univ fun a _ ↦
    ((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul (hΔ_meas a)
  have hmΔ_bdd : ∀ x, |mΔ x| ≤ M := fun x ↦ calc
    |mΔ x| ≤ ∑ a : A, |(p x).real {a} * Δ x a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, (p x).real {a} * |Δ x a| :=
      Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    _ ≤ ∑ a : A, (p x).real {a} * M :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hΔ_bdd x a) measureReal_nonneg
    _ = M := by rw [← Finset.sum_mul, sum_measureReal_singleton p x, one_mul]
  have hΔ_sq_int : Integrable (fun z : X × A × unitInterval ↦ Δ z.1 z.2.1 ^ 2) P :=
    (memLp_two_of_bound_of_measurable P (measurable_eval_action hΔ_meas) M
      fun z ↦ hΔ_bdd z.1 z.2.1).integrable_sq
  have hmΔ_sq_int : Integrable (fun z : X × A × unitInterval ↦ mΔ z.1 ^ 2) P :=
    (memLp_two_of_bound_of_measurable P (hmΔ_meas.comp measurable_fst) M
      fun z ↦ hmΔ_bdd z.1).integrable_sq
  have hcross_int : Integrable (fun z : X × A × unitInterval ↦ Δ z.1 z.2.1 * mΔ z.1) P :=
    integrable_mul_of_bound (measurable_eval_action hΔ_meas).aestronglyMeasurable M
      (fun z ↦ hΔ_bdd z.1 z.2.1)
      (integrable_of_bound_of_measurable P (hmΔ_meas.comp measurable_fst) M fun z ↦ hmΔ_bdd z.1)
  have hmΔ_eq : ∫ z, mΔ z.1 ^ 2 ∂P = ∫ x, mΔ x ^ 2 ∂(contextMarginal D) := by
    rw [integral_inducedDataDist_fst_snd D p (g := fun x _ ↦ mΔ x ^ 2) hmΔ_sq_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Finset.sum_mul, sum_measureReal_singleton p x, one_mul])
  have hcross_eq : ∫ z, Δ z.1 z.2.1 * mΔ z.1 ∂P = ∫ x, mΔ x ^ 2 ∂(contextMarginal D) := by
    rw [integral_inducedDataDist_fst_snd D p (g := fun x a ↦ Δ x a * mΔ x) hcross_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfact : ∀ a : A, (p x).real {a} * (Δ x a * mΔ x) = ((p x).real {a} * Δ x a) * mΔ x :=
      fun a ↦ by ring
    dsimp only; simp_rw [hfact, ← Finset.sum_mul]; change mΔ x * mΔ x = mΔ x ^ 2; ring
  have hpoint : ∀ z : X × A × unitInterval,
      (centeredModel p (g - condMeanReward D) z.1 z.2.1) ^ 2 =
        Δ z.1 z.2.1 ^ 2 + mΔ z.1 ^ 2 - 2 * (Δ z.1 z.2.1 * mΔ z.1) := fun z ↦ by
    rw [centeredModel_apply]; change (Δ z.1 z.2.1 - mΔ z.1) ^ 2 = _; ring
  rw [rLossExcessRiskCanonical_def]
  change ∫ z, (centeredModel p (g - condMeanReward D) z.1 z.2.1) ^ 2 ∂P =
    ∫ z, Δ z.1 z.2.1 ^ 2 ∂P - ∫ x, mΔ x ^ 2 ∂(contextMarginal D)
  simp_rw [hpoint]
  rw [integral_sq_add_sub_two_mul hΔ_sq_int hmΔ_sq_int hcross_int, hmΔ_eq, hcross_eq]
  ring

/-- Canonical $R$-loss excess risk is bounded above by the squared-error risk:
$\mathcal{E}_p(g) \le \mathbb{E}_{D(p)}\big[(g(x, a) - f^*(x, a))^2\big]$. -/
theorem rLossExcessRiskCanonical_le_sqLoss
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    rLossExcessRiskCanonical D p g ≤
      ∫ z, (g z.1 z.2.1 - condMeanReward D z.1 z.2.1) ^ 2 ∂(inducedDataDist D p) := by
  rw [rLossExcessRiskCanonical_eq_sqLoss_sub D p hg]
  exact sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Misspecification Error Bound (`Proposition 2`): for any nonempty class $\mathcal{G}$ of unit
models, the $R$-loss average misspecification error $B$ is no greater than the squared-error
average misspecification error $B_{\mathrm{sq}}$. -/
theorem rLossMisspecification_le_sqLoss
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] [Nonempty A]
    {𝒢 : Set (X → A → ℝ)} (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_sub : 𝒢 ⊆ {g | IsUnitModel g}) :
    rLossMisspecification D 𝒢 ≤ sqLossMisspecification D 𝒢 := by
  have : Nonempty 𝒢 := h𝒢_ne.to_subtype
  have : Nonempty {p : Kernel X A // IsMarkovKernel p} :=
    ⟨⟨Kernel.const X (Measure.dirac (Classical.arbitrary A)), inferInstance⟩⟩
  obtain ⟨g₀, hg₀⟩ := h𝒢_ne
  have hg₀_unit : IsUnitModel g₀ := h𝒢_sub hg₀
  have hbdd_above : BddAbove (Set.range fun p : {p : Kernel X A // IsMarkovKernel p} ↦
      ⨅ f : 𝒢, sqLossRisk D p.1 f.1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨p, rfl⟩; have := p.2
    refine (ciInf_le ⟨0, by rintro _ ⟨f, rfl⟩; exact sqLossRisk_nonneg D p.1 f.1⟩
      ⟨g₀, hg₀⟩).trans ?_
    rw [sqLossRisk_def]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const 1) (Filter.Eventually.of_forall fun z ↦ ?_)).trans (by simp)
    let d := g₀ z.1 z.2.1 - condMeanReward D z.1 z.2.1
    have habs : |d| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hg₀_unit.mem_Icc z.1 z.2.1).1, condMeanReward_le_one D z.1 z.2.1],
       by linarith [(hg₀_unit.mem_Icc z.1 z.2.1).2, condMeanReward_nonneg D z.1 z.2.1]⟩
    change d ^ 2 ≤ 1; rw [← sq_abs]
    simpa using sq_le_sq' (by linarith [abs_nonneg d, habs]) habs
  rw [rLossMisspecification_def, sqLossMisspecification_def]
  refine ciSup_mono hbdd_above fun p ↦ ?_; have := p.2
  refine ciInf_mono ⟨0, by rintro _ ⟨g, rfl⟩; exact rLossExcessRiskCanonical_nonneg D p.1 g.1⟩
    fun g ↦ by
      rw [sqLossRisk_def]
      exact rLossExcessRiskCanonical_le_sqLoss D p.1 (h𝒢_sub g.2).isBoundedMeasurableModel

end MisspecificationBound

section EstimationRateAbsorption

/-- Localized Rademacher rate simplification (`Appendix A.3`, Eq. (12)):
for any $r^*, B \ge 0$, $\max(r^*, \sqrt{B r^*}) \le \frac{3}{2}(r^* + B)$. -/
theorem sup_sqrt_mul_le_three_halves_add {rStar B : ℝ} (hr : 0 ≤ rStar) (hB : 0 ≤ B) :
    max rStar (Real.sqrt (B * rStar)) ≤ (3 / 2 : ℝ) * (rStar + B) := by
  have hsq : Real.sqrt (B * rStar) ≤ (1 / 2 : ℝ) * (rStar + B) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (rStar + B))]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (rStar - B)])
  exact max_le (by linarith) (by linarith)

end EstimationRateAbsorption

end Papers.arxiv_2203_16668
