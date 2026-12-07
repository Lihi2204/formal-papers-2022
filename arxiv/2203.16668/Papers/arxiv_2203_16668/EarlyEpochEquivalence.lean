module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.PerEpochBounds
public import Papers.arxiv_2203_16668.Schedules

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2203_16668.RLossProperties

/-!
# Early-Epoch Inductive Regret Equivalence and Evaluation Error Bounds

This module formalizes the early-epoch inductive treatment-effect evaluation error bound
(`Lemma 5`), mutual multiplicative policy regret equivalence with $C_1 = 5.15$ (`Lemma 6`),
and per-epoch true expected regret bound (`Lemma 7`) under standard Lean axioms. (The
corresponding source-errata counterexamples live in
`Papers.arxiv_2203_16668.EarlyEpochCounterexamples`.)

## Main declarations

- `Papers.arxiv_2203_16668.abs_instTreatmentEffect_sub_le_of_excessRisk`,
  `Papers.arxiv_2203_16668.abs_instTreatmentEffect_sub_le` (`Lemma 5`): treatment effect
  evaluation error bound
  $\big|\Phi_{p_m}^{\hat{g}_{m+1}}(\pi) - \Phi_{p_m}^{g^*}(\pi)\big| \le
  \frac{\sqrt{V(p_m, \pi)}\,\sqrt{K}}{2\gamma_{m+1}}$.
- `Papers.arxiv_2203_16668.policy_instRegret_equiv` (`Lemma 6`): early-epoch policy regret
  equivalence $\mathrm{Reg}(\pi) \le 2\,\mathrm{Reg}_{\hat{g}_m}(\pi) + \frac{5.15 K}{\gamma_m}$
  and $\mathrm{Reg}_{\hat{g}_m}(\pi) \le 2\,\mathrm{Reg}(\pi) + \frac{5.15 K}{\gamma_m}$.
- `Papers.arxiv_2203_16668.hteigwKernel_trueRegret_le`,
  `Papers.arxiv_2203_16668.sum_policyProductProb_trueInstRegret_le` (`Lemma 7`): per-epoch
  true expected instantaneous regret bound $\le \frac{(2 + 5.15) K}{\gamma_m}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Appendix B.7: `abs_instTreatmentEffect_sub_le_of_excessRisk`,
  `abs_instTreatmentEffect_sub_le`.
- Appendix B.8: `policy_instRegret_equiv`.
- Appendix B.8: `hteigwKernel_trueRegret_le`,
  `sum_policyProductProb_trueInstRegret_le`.

## Formalization Notes

- Appendix B.7 states the bound for
  $m \le \min\{m^*, \hat{m}\} + 1$, whereas `eventReg` controls $\mathcal{E}_{p_m}(\hat{g}_{m+1})$
  only for $m \le \min\{m^*, \hat{m}\}$; the inductive step of `Lemma 6` uses `Lemma 5` only at
  epochs $m \le \min\{m^*, \hat{m}\}$. The counterexample theorem
  `erratum_lemma5_boundary_counterexample` lives in
  `Papers.arxiv_2203_16668.EarlyEpochCounterexamples`.
- Appendix B.8 omits the learning-rate
  growth condition $\gamma_m \le 2\gamma_{m+1}$ ($m \ge 2$) inherited from the epoch-doubling
  schedule while Section 4 permits arbitrary valid schedules $\tau_m$. The counterexample theorem
  `erratum_lemma6_gamma_ratio_counterexample` (showing both inequalities of `Lemma 6` and
  `Lemma 7` can fail at $m = 3$ when $\gamma_2 > 2\gamma_3$) lives in
  `Papers.arxiv_2203_16668.EarlyEpochCounterexamples`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

section EarlyEpochEquivalence

/-- Rate form of the treatment effect evaluation error bound: for any IGW kernel $p_m$,
any true treatment effect decomposition $f^* = g^* + h^*$, any bounded measurable model
$g_{\mathrm{next}}$ with $\mathcal{E}_{p_m}(g_{\mathrm{next}}) \le \varepsilon$, and any
measurable policy $\pi$,
$\big|\Phi_{p_m}^{g_{\mathrm{next}}}(\pi) - \Phi_{p_m}^{g^*}(\pi)\big| \le
\sqrt{V(p_m, \pi)}\,\sqrt{\varepsilon}$. -/
theorem abs_instTreatmentEffect_sub_le_of_excessRisk
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gCurr : X → A → ℝ} (hgCurr : IsBoundedMeasurableModel gCurr)
    {γCurr : ℝ} (hγCurr : 0 ≤ γCurr)
    {gNext : X → A → ℝ} (hgNext : IsBoundedMeasurableModel gNext)
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar)
    {ε : ℝ}
    (hε : rLossExcessRiskCanonical D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gNext ≤ ε)
    {π : X → A} (hπ : Measurable π) :
    |instTreatmentEffect D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gNext π -
        instTreatmentEffect D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gStar π| ≤
      √(decisionalDivergence D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) π) * √ε := by
  let pm := hteigwKernel gCurr hgCurr.measurable γCurr hγCurr
  let fStar := condMeanReward D
  have hfStar_bm := isBoundedMeasurableModel_condMeanReward D
  have hdiff_bm : IsBoundedMeasurableModel (gNext - fStar) := hgNext.sub hfStar_bm
  rw [isTreatmentEffectDecomp_iff] at hDecomp
  have hcm_eq : ∀ x a,
      centeredModel pm gNext x a - centeredModel pm gStar x a =
        centeredModel pm (gNext - fStar) x a := by
    intro x a
    have hgStar_eq : gStar = fun x' a' ↦ fStar x' a' + (-hStar x') := by
      ext x' a'; linarith [hDecomp x' a']
    rw [hgStar_eq, centeredModel_add_const, centeredModel_sub]
  let F : X → ℝ := fun x ↦ √(1 / (pm x).real {π x})
  let G : X → ℝ := fun x ↦ √(∑ a : A, (pm x).real {a} * (centeredModel pm (gNext - fStar) x a) ^ 2)
  have hF2 : Integrable (fun x ↦ F x ^ 2) (contextMarginal D) := by
    have hsq : (fun x ↦ F x ^ 2) = fun x ↦ 1 / (pm x).real {π x} := by
      ext x; exact Real.sq_sqrt (one_div_nonneg.mpr measureReal_nonneg)
    rw [hsq]
    exact integrable_inv_hteigwKernel D hgCurr hγCurr hπ
  have hG2_eq : (fun x ↦ G x ^ 2) =
      fun x ↦ ∑ a : A, (pm x).real {a} * (centeredModel pm (gNext - fStar) x a) ^ 2 := by
    ext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hG_int_sq : Integrable
      (fun z : X × A × unitInterval ↦ (centeredModel pm (gNext - fStar) z.1 z.2.1) ^ 2)
      (inducedDataDist D pm) := by
    have hmeas : Measurable
        (fun z : X × A × unitInterval ↦ (centeredModel pm (gNext - fStar) z.1 z.2.1) ^ 2) :=
      (hdiff_bm.measurable_centeredModel pm).pow_const 2
    obtain ⟨M, hb⟩ := hdiff_bm.exists_bound
    refine Integrable.mono' (integrable_const ((2 * M) ^ 2)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs := abs_centeredModel_le pm (gNext - fStar) z.1 z.2.1 (hb z.1)
    exact sq_le_sq'
      (by linarith [abs_nonneg (centeredModel pm (gNext - fStar) z.1 z.2.1), habs]) habs
  have hG2 : Integrable (fun x ↦ G x ^ 2) (contextMarginal D) := by
    rw [hG2_eq]
    refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hmeas : Measurable
        (fun x ↦ (pm x).real {a} * (centeredModel pm (gNext - fStar) x a) ^ 2) :=
      ((pm.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
        ((hdiff_bm.measurable_centeredModel_apply pm a).pow_const 2)
    obtain ⟨M, hb⟩ := hdiff_bm.exists_bound
    refine Integrable.mono' (integrable_const ((2 * M) ^ 2)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg _)]
    have hp1 : (pm x).real {a} ≤ 1 := by simp
    have habs : (centeredModel pm (gNext - fStar) x a) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      have ha := abs_centeredModel_le pm (gNext - fStar) x a (hb x)
      exact sq_le_sq' (by linarith [abs_nonneg (centeredModel pm (gNext - fStar) x a), ha]) ha
    calc
      (pm x).real {a} * (centeredModel pm (gNext - fStar) x a) ^ 2
        ≤ 1 * (2 * M) ^ 2 := mul_le_mul hp1 habs (sq_nonneg _) zero_le_one
      _ = (2 * M) ^ 2 := one_mul _
  have hF_meas : Measurable F := by
    classical
    have heq : F =
        fun x ↦ ∑ a : A, if π x = a then √(1 / hteigwWeight gCurr γCurr x a) else 0 := by
      ext x
      dsimp only [F]
      rw [hteigwKernel_real_singleton]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ (measurableSet_singleton a))
        (measurable_const.div (measurable_hteigwWeight gCurr hgCurr.measurable γCurr a)).sqrt
        measurable_const
  have hG_meas : Measurable G :=
    (Finset.measurable_sum Finset.univ fun a _ ↦
      ((pm.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
        ((hdiff_bm.measurable_centeredModel_apply pm a).pow_const 2)).sqrt
  have hFG : Integrable (fun x ↦ F x * G x) (contextMarginal D) := by
    refine Integrable.mono' ((hF2.add hG2).const_mul (1 / 2))
      (hF_meas.mul hG_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    change F x * G x ≤ (1 / 2) * (F x ^ 2 + G x ^ 2)
    nlinarith [sq_nonneg (F x - G x)]
  have hpoint : ∀ x : X, |centeredModel pm (gNext - fStar) x (π x)| ≤ F x * G x := by
    intro x
    have hw_pos : 0 < (pm x).real {π x} := by
      rw [hteigwKernel_real_singleton]
      exact hteigwWeight_pos gCurr hγCurr x (π x)
    have hle_sum : (pm x).real {π x} * (centeredModel pm (gNext - fStar) x (π x)) ^ 2 ≤
        ∑ a : A, (pm x).real {a} * (centeredModel pm (gNext - fStar) x a) ^ 2 :=
      Finset.single_le_sum (fun a _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (Finset.mem_univ (π x))
    calc
      |centeredModel pm (gNext - fStar) x (π x)|
        = √((1 / (pm x).real {π x}) *
            ((pm x).real {π x} * (centeredModel pm (gNext - fStar) x (π x)) ^ 2)) := by
            rw [← mul_assoc, one_div_mul_cancel hw_pos.ne', one_mul, Real.sqrt_sq_eq_abs]
      _ = F x * √((pm x).real {π x} * (centeredModel pm (gNext - fStar) x (π x)) ^ 2) :=
            Real.sqrt_mul (one_div_nonneg.mpr hw_pos.le) _
      _ ≤ F x * G x :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_sum) (Real.sqrt_nonneg _)
  have h_inst_int : Integrable (fun x ↦ centeredModel pm (gNext - fStar) x (π x))
      (contextMarginal D) :=
    integrable_centeredModel_policy pm hdiff_bm hπ (contextMarginal D)
  have h_int_F2 : ∫ x, F x ^ 2 ∂(contextMarginal D) = decisionalDivergence D pm π := by
    rw [decisionalDivergence_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Real.sq_sqrt (one_div_nonneg.mpr measureReal_nonneg)
  have h_int_G2 : ∫ x, G x ^ 2 ∂(contextMarginal D) = rLossExcessRiskCanonical D pm gNext := by
    rw [rLossExcessRiskCanonical_def,
      integral_inducedDataDist_fst_snd D pm
        (g := fun x a ↦ (centeredModel pm (gNext - fStar) x a) ^ 2) hG_int_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
  calc
    |instTreatmentEffect D pm gNext π - instTreatmentEffect D pm gStar π|
      = |∫ x, centeredModel pm (gNext - fStar) x (π x) ∂(contextMarginal D)| := by
          rw [instTreatmentEffect_def, instTreatmentEffect_def,
            ← integral_sub (integrable_centeredModel_policy pm hgNext hπ (contextMarginal D))
              (integrable_centeredModel_policy pm hgStar hπ (contextMarginal D))]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hcm_eq x (π x))
    _ ≤ ∫ x, |centeredModel pm (gNext - fStar) x (π x)| ∂(contextMarginal D) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x, F x * G x ∂(contextMarginal D) :=
          integral_mono h_inst_int.abs hFG hpoint
    _ ≤ |∫ x, F x * G x ∂(contextMarginal D)| := le_abs_self _
    _ ≤ √(∫ x, F x ^ 2 ∂(contextMarginal D)) * √(∫ x, G x ^ 2 ∂(contextMarginal D)) :=
          abs_integral_mul_le_sqrt hF2 hG2 hFG
    _ = √(decisionalDivergence D pm π) * √(rLossExcessRiskCanonical D pm gNext) := by
          rw [h_int_F2, h_int_G2]
    _ ≤ √(decisionalDivergence D pm π) * √ε :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε) (Real.sqrt_nonneg _)

/-- Treatment effect evaluation error bound (`Lemma 5`, `lem:reg-est-accuracy`) in terms of
$\gamma_{m+1}$ under event $\mathcal{E}_{\mathrm{Reg}}$:
$\big|\Phi_{p_m}^{\hat{g}_{m+1}}(\pi) - \Phi_{p_m}^{g^*}(\pi)\big| \le
\frac{\sqrt{V(p_m, \pi)}\,\sqrt{K}}{2\gamma_{m+1}}$. -/
theorem abs_instTreatmentEffect_sub_le
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ)
    {m : ℕ} (hm : 1 ≤ m)
    (hξ : 0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    {gCurr : X → A → ℝ} (hgCurr : IsBoundedMeasurableModel gCurr)
    {γCurr : ℝ} (hγCurr : 0 ≤ γCurr)
    {gNext : X → A → ℝ} (hgNext : IsBoundedMeasurableModel gNext)
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar)
    (hReg : rLossExcessRiskCanonical D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gNext ≤
      2 * ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    {π : X → A} (hπ : Measurable π) :
    |instTreatmentEffect D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gNext π -
        instTreatmentEffect D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) gStar π| ≤
      (√(decisionalDivergence D (hteigwKernel gCurr hgCurr.measurable γCurr hγCurr) π) *
        √(Fintype.card A : ℝ)) / (2 * igwLearningRate (Fintype.card A) ξ δ τ (m + 1)) := by
  have h1 :=
    abs_instTreatmentEffect_sub_le_of_excessRisk D hgCurr hγCurr hgNext hgStar hDecomp hReg hπ
  have hcal :=
    sqrt_card_div_two_mul_igwLearningRate_succ (Fintype.card_pos (α := A)) ξ δ τ hm hξ
  rw [← hcal] at h1
  rwa [← mul_div_assoc']

private lemma sqrt_linear_bound {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hba : b ≤ a) :
    √(a ^ 2 + 2 * b * u) ≤ u + a := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ u + a)]
  refine Real.sqrt_le_sqrt ?_
  have huv : 2 * b * u ≤ 2 * a * u := mul_le_mul_of_nonneg_right (by linarith) hu
  nlinarith [sq_nonneg u]

private lemma inductive_regret_step_arith {K γm γm1 Rtrue Rest C₁ : ℝ}
    (hK : 0 ≤ K) (hγm : 0 ≤ γm) (hγm1 : 0 < γm1) (hC₁ : C₁ = 5.15)
    (hratio : γm ≤ 2 * γm1)
    (hRtrue_nn : 0 ≤ Rtrue) (hRest_nn : 0 ≤ Rest)
    (hstep1 : Rtrue - Rest ≤
      (√((1 + C₁) * K) * √K) / (2 * γm1) +
        (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1))
    (hstep2 : Rest - Rtrue ≤
      (√((1 + C₁ + 2 * (γm / γm1) * C₁) * K) * √K) / (2 * γm1) +
        (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1)) :
    Rtrue ≤ 2 * Rest + C₁ * K / γm1 ∧ Rest ≤ 2 * Rtrue + C₁ * K / γm1 := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [mul_zero, Real.sqrt_zero, zero_div, add_zero] at hstep1 hstep2 ⊢
    constructor <;> linarith
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hsK : 0 < √K := Real.sqrt_pos.mpr hKpos
    have h1C1_pos : 0 < 1 + C₁ := by linarith
    have hquad1 : √((1 + C₁) * K + 2 * γm * Rtrue) ≤ γm1 * Rtrue / √K + √((1 + C₁) * K) := by
      have hsq : √((1 + C₁) * K) ^ 2 = (1 + C₁) * K := Real.sq_sqrt (by positivity)
      have hheq : (1 + C₁) * K + 2 * γm * Rtrue =
          √((1 + C₁) * K) ^ 2 + 2 * ((γm / γm1) * √K) * (γm1 * Rtrue / √K) := by
        rw [hsq]; field_simp
      rw [hheq]
      refine sqrt_linear_bound (div_nonneg (mul_nonneg hγm1.le hRtrue_nn) hsK.le)
        (Real.sqrt_pos.mpr (mul_pos h1C1_pos hKpos)) ?_
      have hle2 : 2 ≤ √(1 + C₁) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hrat2 : γm / γm1 ≤ 2 := (div_le_iff₀ hγm1).mpr (by linarith)
      rw [Real.sqrt_mul h1C1_pos.le]
      exact mul_le_mul_of_nonneg_right (hrat2.trans hle2) hsK.le
    have hsqrt_prod : √((1 + C₁) * K) * √K = √(1 + C₁) * K := by
      rw [Real.sqrt_mul h1C1_pos.le, mul_assoc, Real.mul_self_sqrt hK]
    have hquad_prod : √((1 + C₁) * K + 2 * γm * Rtrue) * √K ≤
        γm1 * Rtrue + √(1 + C₁) * K := by
      have h1' := mul_le_mul_of_nonneg_right hquad1 hsK.le
      have h2' : (γm1 * Rtrue / √K + √((1 + C₁) * K)) * √K =
          γm1 * Rtrue + √(1 + C₁) * K := by
        rw [add_mul, hsqrt_prod]
        field_simp
      linarith
    have hfirst : Rtrue ≤ 2 * Rest + C₁ * K / γm1 := by
      have hmul : (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1) ≤
          (1 / 2) * Rtrue + (√(1 + C₁) * K) / (2 * γm1) := by
        calc
          (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1)
            ≤ (γm1 * Rtrue + √(1 + C₁) * K) / (2 * γm1) :=
              div_le_div_of_nonneg_right hquad_prod (by positivity)
          _ = (1 / 2) * Rtrue + (√(1 + C₁) * K) / (2 * γm1) := by field_simp
      have hconst : 2 * √(1 + C₁) ≤ C₁ := by
        have hs : √(1 + C₁) ≤ 2.5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      rw [hsqrt_prod] at hstep1
      have hhalf : (√(1 + C₁) * K) / (2 * γm1) + (√(1 + C₁) * K) / (2 * γm1) =
          (√(1 + C₁) * K) / γm1 := by ring
      have hcomb : (1 / 2) * Rtrue ≤ Rest + (√(1 + C₁) * K) / γm1 := by linarith
      have hconstK : 2 * ((√(1 + C₁) * K) / γm1) ≤ C₁ * K / γm1 := by
        rw [show 2 * ((√(1 + C₁) * K) / γm1) = (2 * √(1 + C₁)) * K / γm1 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hK) hγm1.le
      linarith
    refine ⟨hfirst, ?_⟩
    have hterm1 : (√((1 + C₁ + 2 * (γm / γm1) * C₁) * K) * √K) / (2 * γm1) ≤
        (√(1 + 5 * C₁) / 2) * (K / γm1) := by
      have hrat2 : γm / γm1 ≤ 2 := (div_le_iff₀ hγm1).mpr (by linarith)
      have hrat0 : 0 ≤ γm / γm1 := div_nonneg hγm hγm1.le
      have hle : 1 + C₁ + 2 * (γm / γm1) * C₁ ≤ 1 + 5 * C₁ := by nlinarith
      have hfac0 : 0 ≤ 1 + C₁ + 2 * (γm / γm1) * C₁ := by nlinarith
      have hsqrt : √((1 + C₁ + 2 * (γm / γm1) * C₁) * K) * √K ≤ √(1 + 5 * C₁) * K := by
        rw [Real.sqrt_mul hfac0, mul_assoc, Real.mul_self_sqrt hK]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hK
      calc
        (√((1 + C₁ + 2 * (γm / γm1) * C₁) * K) * √K) / (2 * γm1)
          ≤ (√(1 + 5 * C₁) * K) / (2 * γm1) :=
            div_le_div_of_nonneg_right hsqrt (by positivity)
        _ = (√(1 + 5 * C₁) / 2) * (K / γm1) := by ring
    have hterm2 : (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1) ≤
        Rtrue + (√(1 + C₁) / 2) * (K / γm1) := by
      calc
        (√((1 + C₁) * K + 2 * γm * Rtrue) * √K) / (2 * γm1)
          ≤ (γm1 * Rtrue + √(1 + C₁) * K) / (2 * γm1) :=
            div_le_div_of_nonneg_right hquad_prod (by positivity)
        _ = (1 / 2) * Rtrue + (√(1 + C₁) / 2) * (K / γm1) := by field_simp
        _ ≤ Rtrue + (√(1 + C₁) / 2) * (K / γm1) := by linarith [hRtrue_nn]
    have hconst2 : √(1 + 5 * C₁) / 2 + √(1 + C₁) / 2 ≤ C₁ := by
      have hs1 : √(1 + 5 * C₁) ≤ 5.2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hs2 : √(1 + C₁) ≤ 2.5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hconstK : (√(1 + 5 * C₁) / 2 + √(1 + C₁) / 2) * (K / γm1) ≤ C₁ * K / γm1 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst2 hK) hγm1.le
    linarith

/-- Early-epoch policy regret equivalence (`Lemma 6`, `lem:policy-reg-bound`): under event
$\mathcal{E}_{\mathrm{Reg}}$ and learning rate ratio $\gamma_m \le 2\gamma_{m+1}$ for $m \ge 2$,
for every epoch $1 \le m \le M$ (taking $M = \min(m^*, \hat{m}) + 1$) and measurable policy $\pi$,
$\mathrm{Reg}(\pi) \le 2\,\mathrm{Reg}_{\hat{g}_m}(\pi) + \frac{5.15\, K}{\gamma_m}$ and
$\mathrm{Reg}_{\hat{g}_m}(\pi) \le 2\,\mathrm{Reg}(\pi) + \frac{5.15\, K}{\gamma_m}$. -/
theorem policy_instRegret_equiv
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ)
    {M : ℕ}
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δ τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δ τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δ τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M)
    {π : X → A} (hπ : Measurable π) :
    trueInstRegret D π ≤
        2 * instRegret D (gHat m) π +
          5.15 * (Fintype.card A : ℝ) / igwLearningRate (Fintype.card A) ξ δ τ m ∧
      instRegret D (gHat m) π ≤
        2 * trueInstRegret D π +
          5.15 * (Fintype.card A : ℝ) / igwLearningRate (Fintype.card A) ξ δ τ m := by
  induction m generalizing π with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, igwLearningRate_one, div_one]
      have hRest : instRegret D (gHat 1) π = 0 := by
        simp [instRegret_def, hgHat1]
      have hRtrue_le : trueInstRegret D π ≤ 1 := by
        rw [trueInstRegret_eq_integral D hπ]
        calc
          ∫ x, (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x))
              ∂(contextMarginal D)
            ≤ ∫ _x : X, (1 : ℝ) ∂(contextMarginal D) := by
              refine integral_mono ?_ (integrable_const 1) fun x ↦ ?_
              · exact (integrable_eval_policy (isBoundedMeasurableModel_condMeanReward D)
                  (measurable_optimalPolicy D) (contextMarginal D)).sub
                  (integrable_eval_policy (isBoundedMeasurableModel_condMeanReward D)
                    hπ (contextMarginal D))
              · linarith [condMeanReward_nonneg D x (π x),
                  condMeanReward_le_one D x (optimalPolicy D x)]
          _ = 1 := by simp
      have hK1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
      have hRtrue_nn := trueInstRegret_nonneg D hπ
      rw [hRest]
      constructor <;> linarith
    · have hk1 : 1 ≤ k := by omega
      have hkM : k ≤ M := by omega
      have hklt : k < M := by omega
      let gStar := condMeanReward D
      have hgStar := isBoundedMeasurableModel_condMeanReward D
      have hDecomp := isTreatmentEffectDecomp_self_zero D
      let K : ℝ := Fintype.card A
      let γ : ℕ → ℝ := igwLearningRate (Fintype.card A) ξ δ τ
      let hgk := hgHat k hk1 hkM
      let hgk1 := hgHat (k + 1) hm1 hmM
      let pk := hteigwKernel (gHat k) hgk.measurable (γ k) (igwLearningRate_nonneg _ _ _ _ k)
      have hγk_nn := igwLearningRate_nonneg (Fintype.card A) ξ δ τ k
      have hγk1_pos : 0 < γ (k + 1) := by
        refine igwLearningRate_pos Fintype.card_pos ξ δ τ (k + 1) fun _ ↦ ?_
        simpa using hξ_pos k hk1 hklt
      have hK0 : 0 ≤ K := Nat.cast_nonneg _
      have hPhi_opt_le : instTreatmentEffect D pk (gHat (k + 1)) (optimalPolicy D) ≤
          instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) := by
        rw [instTreatmentEffect_def, instTreatmentEffect_def]
        refine integral_mono
          (integrable_centeredModel_policy pk hgk1 (measurable_optimalPolicy D) (contextMarginal D))
          (integrable_centeredModel_policy pk hgk1 (measurable_greedyPolicy hgk1.measurable)
            (contextMarginal D))
          fun x ↦ ?_
        simp only [centeredModel_apply]
        linarith [le_greedyPolicy (gHat (k + 1)) x (optimalPolicy D x)]
      have hPhi_greedy_le : instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1))) ≤
          instTreatmentEffect D pk gStar (optimalPolicy D) := by
        rw [instTreatmentEffect_def, instTreatmentEffect_def]
        have hcm_bm : IsBoundedMeasurableModel (centeredModel pk gStar) := hgStar.centeredModel pk
        refine integral_mono
          (integrable_eval_policy hcm_bm (measurable_greedyPolicy hgk1.measurable)
            (contextMarginal D))
          (integrable_eval_policy hcm_bm (measurable_optimalPolicy D) (contextMarginal D))
          fun x ↦ ?_
        simp only [centeredModel_apply]
        have hopt := le_condMeanReward_optimalPolicy D x (greedyPolicy (gHat (k + 1)) x)
        change gStar x (greedyPolicy (gHat (k + 1)) x) ≤ gStar x (optimalPolicy D x) at hopt
        linarith
      have hRtrue_eq : trueInstRegret D π =
          instTreatmentEffect D pk gStar (optimalPolicy D) - instTreatmentEffect D pk gStar π :=
        trueInstRegret_eq_sub_instTreatmentEffect D pk hgStar hDecomp hπ
      have hRest_eq : instRegret D (gHat (k + 1)) π =
          instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
            instTreatmentEffect D pk (gHat (k + 1)) π :=
        instRegret_eq_sub_instTreatmentEffect D pk hgk1 hπ
      by_cases hk1_eq : k = 1
      · have hV1 : ∀ (π' : X → A), Measurable π' → decisionalDivergence D pk π' ≤ K := by
          intro π' hπ'
          have hV := decisionalDivergence_hteigwKernel_le D hgk hγk_nn hπ'
          have h0 : instRegret D (gHat k) π' = 0 := by simp [instRegret_def, hk1_eq, hgHat1]
          rwa [h0, mul_zero, add_zero] at hV
        have herr1 : ∀ (π' : X → A), Measurable π' →
            |instTreatmentEffect D pk (gHat (k + 1)) π' - instTreatmentEffect D pk gStar π'| ≤
              K / (2 * γ (k + 1)) := by
          intro π' hπ'
          have h1 := abs_instTreatmentEffect_sub_le D τ ξ δ hk1 (hξ_pos k hk1 hklt) hgk hγk_nn
            hgk1 hgStar hDecomp (hReg k hk1 hklt) hπ'
          have hsq : √(decisionalDivergence D pk π') * √K ≤ K := by
            calc
              √(decisionalDivergence D pk π') * √K
                ≤ √K * √K := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hV1 π' hπ'))
                  (Real.sqrt_nonneg _)
              _ = K := Real.mul_self_sqrt hK0
          exact h1.trans (div_le_div_of_nonneg_right hsq (by positivity))
        have herr_opt := herr1 (optimalPolicy D) (measurable_optimalPolicy D)
        have herr_pi := herr1 π hπ
        have herr_gr := herr1 (greedyPolicy (gHat (k + 1)))
          (measurable_greedyPolicy hgk1.measurable)
        have h1 : trueInstRegret D π - instRegret D (gHat (k + 1)) π ≤ K / γ (k + 1) := by
          have hsub : trueInstRegret D π - instRegret D (gHat (k + 1)) π ≤
              (instTreatmentEffect D pk gStar (optimalPolicy D) -
                instTreatmentEffect D pk (gHat (k + 1)) (optimalPolicy D)) +
              (instTreatmentEffect D pk (gHat (k + 1)) π -
                instTreatmentEffect D pk gStar π) := by
            rw [hRtrue_eq, hRest_eq]
            linarith
          have hsum := add_le_add (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans herr_opt)
            ((le_abs_self _).trans herr_pi)
          have hhalf : K / (2 * γ (k + 1)) + K / (2 * γ (k + 1)) = K / γ (k + 1) := by ring
          linarith
        have h2 : instRegret D (gHat (k + 1)) π - trueInstRegret D π ≤ K / γ (k + 1) := by
          have hsub : instRegret D (gHat (k + 1)) π - trueInstRegret D π ≤
              (instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
                instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1)))) +
              (instTreatmentEffect D pk gStar π -
                instTreatmentEffect D pk (gHat (k + 1)) π) := by
            rw [hRest_eq, hRtrue_eq]
            linarith
          have hsum := add_le_add ((le_abs_self _).trans herr_gr)
            (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans herr_pi)
          have hhalf : K / (2 * γ (k + 1)) + K / (2 * γ (k + 1)) = K / γ (k + 1) := by ring
          linarith
        have hK515 : K / γ (k + 1) ≤ 5.15 * K / γ (k + 1) := by
          rw [show 5.15 * K / γ (k + 1) = 5.15 * (K / γ (k + 1)) by ring]
          linarith [div_nonneg hK0 hγk1_pos.le]
        have hRtrue_nn := trueInstRegret_nonneg D hπ
        have hRest_nn := instRegret_nonneg D (gHat (k + 1)) π
        constructor <;> linarith
      · have hk2 : 2 ≤ k := by omega
        have hV_bound : ∀ (π' : X → A), Measurable π' →
            decisionalDivergence D pk π' ≤
              (1 + 5.15) * K + 2 * γ k * trueInstRegret D π' := by
          intro π' hπ'
          have hV := decisionalDivergence_hteigwKernel_le D hgk hγk_nn hπ'
          have hih := (ih hk1 hkM hπ').2
          have h1 : decisionalDivergence D pk π' ≤
              K + γ k * (2 * trueInstRegret D π' + 5.15 * K / γ k) :=
            hV.trans (add_le_add_right (mul_le_mul_of_nonneg_left hih hγk_nn) K)
          by_cases hγk0 : γ k = 0
          · rw [hγk0, zero_mul, add_zero] at h1
            have h515 : 0 ≤ 5.15 * K := by positivity
            rw [hγk0]
            simp only [mul_zero, zero_mul, add_zero]
            linarith
          · have hmul : γ k * (2 * trueInstRegret D π' + 5.15 * K / γ k) =
                2 * γ k * trueInstRegret D π' + 5.15 * K := by field_simp
            linarith
        have hV_opt : decisionalDivergence D pk (optimalPolicy D) ≤ (1 + 5.15) * K := by
          have hV := hV_bound (optimalPolicy D) (measurable_optimalPolicy D)
          rwa [trueInstRegret_optimalPolicy, mul_zero, add_zero] at hV
        have hV_pi : decisionalDivergence D pk π ≤ (1 + 5.15) * K + 2 * γ k * trueInstRegret D π :=
          hV_bound π hπ
        have herr_opt : |instTreatmentEffect D pk (gHat (k + 1)) (optimalPolicy D) -
            instTreatmentEffect D pk gStar (optimalPolicy D)| ≤
            (√((1 + 5.15) * K) * √K) / (2 * γ (k + 1)) := by
          have h1 := abs_instTreatmentEffect_sub_le D τ ξ δ hk1 (hξ_pos k hk1 hklt) hgk hγk_nn hgk1
            hgStar hDecomp (hReg k hk1 hklt) (measurable_optimalPolicy D)
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV_opt) (Real.sqrt_nonneg _)
        have herr_pi : |instTreatmentEffect D pk (gHat (k + 1)) π -
            instTreatmentEffect D pk gStar π| ≤
            (√((1 + 5.15) * K + 2 * γ k * trueInstRegret D π) * √K) / (2 * γ (k + 1)) := by
          have h1 := abs_instTreatmentEffect_sub_le D τ ξ δ hk1 (hξ_pos k hk1 hklt) hgk hγk_nn hgk1
            hgStar hDecomp (hReg k hk1 hklt) hπ
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV_pi) (Real.sqrt_nonneg _)
        have hstep1 : trueInstRegret D π - instRegret D (gHat (k + 1)) π ≤
            (√((1 + 5.15) * K) * √K) / (2 * γ (k + 1)) +
              (√((1 + 5.15) * K + 2 * γ k * trueInstRegret D π) * √K) / (2 * γ (k + 1)) := by
          have hsub : trueInstRegret D π - instRegret D (gHat (k + 1)) π ≤
              (instTreatmentEffect D pk gStar (optimalPolicy D) -
                instTreatmentEffect D pk (gHat (k + 1)) (optimalPolicy D)) +
              (instTreatmentEffect D pk (gHat (k + 1)) π -
                instTreatmentEffect D pk gStar π) := by
            rw [hRtrue_eq, hRest_eq]
            linarith
          exact hsub.trans (add_le_add
            (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans herr_opt)
            ((le_abs_self _).trans herr_pi))
        have hRtrue_greedy : trueInstRegret D (greedyPolicy (gHat (k + 1))) ≤
            5.15 * K / γ (k + 1) := by
          have h1 := inductive_regret_step_arith hK0 hγk_nn hγk1_pos rfl
            (hγ_ratio k hk2 hklt)
            (trueInstRegret_nonneg D (measurable_greedyPolicy hgk1.measurable))
            (instRegret_nonneg D (gHat (k + 1)) (greedyPolicy (gHat (k + 1)))) ?_ ?_
          · rw [instRegret_greedyPolicy, mul_zero, zero_add] at h1
            exact h1.1
          · have hsub : trueInstRegret D (greedyPolicy (gHat (k + 1))) -
                instRegret D (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) ≤
                (instTreatmentEffect D pk gStar (optimalPolicy D) -
                  instTreatmentEffect D pk (gHat (k + 1)) (optimalPolicy D)) +
                (instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
                  instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1)))) := by
              rw [trueInstRegret_eq_sub_instTreatmentEffect D pk hgStar hDecomp
                (measurable_greedyPolicy hgk1.measurable), instRegret_greedyPolicy]
              linarith
            have herr_gr :
                |instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
                  instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1)))| ≤
                (√((1 + 5.15) * K + 2 * γ k * trueInstRegret D (greedyPolicy (gHat (k + 1)))) *
                  √K) / (2 * γ (k + 1)) := by
              have h1' := abs_instTreatmentEffect_sub_le D τ ξ δ hk1 (hξ_pos k hk1 hklt) hgk
                hγk_nn hgk1 hgStar hDecomp (hReg k hk1 hklt)
                (measurable_greedyPolicy hgk1.measurable)
              refine h1'.trans (div_le_div_of_nonneg_right ?_ (by positivity))
              exact mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (hV_bound _ (measurable_greedyPolicy hgk1.measurable)))
                (Real.sqrt_nonneg _)
            exact hsub.trans (add_le_add
              (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans herr_opt)
              ((le_abs_self _).trans herr_gr))
          · rw [instRegret_greedyPolicy, zero_sub]
            have hnn1 : 0 ≤ trueInstRegret D (greedyPolicy (gHat (k + 1))) :=
              trueInstRegret_nonneg D (measurable_greedyPolicy hgk1.measurable)
            have hnn2 : 0 ≤
                (√((1 + 5.15 + 2 * (γ k / γ (k + 1)) * 5.15) * K) * √K) / (2 * γ (k + 1)) +
                (√((1 + 5.15) * K + 2 * γ k * trueInstRegret D (greedyPolicy (gHat (k + 1)))) *
                  √K) / (2 * γ (k + 1)) := by
              positivity
            linarith
        have hV_greedy : decisionalDivergence D pk (greedyPolicy (gHat (k + 1))) ≤
            (1 + 5.15 + 2 * (γ k / γ (k + 1)) * 5.15) * K := by
          have hV := hV_bound (greedyPolicy (gHat (k + 1)))
            (measurable_greedyPolicy hgk1.measurable)
          have h1 : 2 * γ k * trueInstRegret D (greedyPolicy (gHat (k + 1))) ≤
              2 * (γ k / γ (k + 1)) * 5.15 * K := by
            calc
              2 * γ k * trueInstRegret D (greedyPolicy (gHat (k + 1)))
                ≤ 2 * γ k * (5.15 * K / γ (k + 1)) :=
                  mul_le_mul_of_nonneg_left hRtrue_greedy (by positivity)
              _ = 2 * (γ k / γ (k + 1)) * 5.15 * K := by ring
          linarith
        have herr_greedy :
            |instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
              instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1)))| ≤
            (√((1 + 5.15 + 2 * (γ k / γ (k + 1)) * 5.15) * K) * √K) / (2 * γ (k + 1)) := by
          have h1 := abs_instTreatmentEffect_sub_le D τ ξ δ hk1 (hξ_pos k hk1 hklt) hgk hγk_nn hgk1
            hgStar hDecomp (hReg k hk1 hklt) (measurable_greedyPolicy hgk1.measurable)
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV_greedy) (Real.sqrt_nonneg _)
        have hstep2 : instRegret D (gHat (k + 1)) π - trueInstRegret D π ≤
            (√((1 + 5.15 + 2 * (γ k / γ (k + 1)) * 5.15) * K) * √K) / (2 * γ (k + 1)) +
              (√((1 + 5.15) * K + 2 * γ k * trueInstRegret D π) * √K) / (2 * γ (k + 1)) := by
          have hsub : instRegret D (gHat (k + 1)) π - trueInstRegret D π ≤
              (instTreatmentEffect D pk (gHat (k + 1)) (greedyPolicy (gHat (k + 1))) -
                instTreatmentEffect D pk gStar (greedyPolicy (gHat (k + 1)))) +
              (instTreatmentEffect D pk gStar π -
                instTreatmentEffect D pk (gHat (k + 1)) π) := by
            rw [hRest_eq, hRtrue_eq]
            linarith
          exact hsub.trans (add_le_add
            ((le_abs_self _).trans herr_greedy)
            (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans herr_pi))
        exact inductive_regret_step_arith hK0 hγk_nn hγk1_pos rfl
          (hγ_ratio k hk2 hklt) (trueInstRegret_nonneg D hπ) (instRegret_nonneg D _ π)
          hstep1 hstep2

/-- True expected instantaneous regret bound (`Lemma 7`, `lem:QmRegTrue`) for an IGW kernel in
early epochs on arbitrary measurable context spaces:
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p_m(a \mid x)
(f^*(x, \pi^*(x)) - f^*(x, a))\big] \le \frac{(2 + 5.15)\, K}{\gamma_m}$. -/
theorem hteigwKernel_trueRegret_le
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ)
    {M : ℕ}
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δ τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δ τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δ τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    ∫ x, ∑ a : A,
        (hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
          (igwLearningRate (Fintype.card A) ξ δ τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m) x).real {a} *
        (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
      ∂(contextMarginal D) ≤
      (2 + 5.15) * (Fintype.card A : ℝ) / igwLearningRate (Fintype.card A) ξ δ τ m := by
  let γm := igwLearningRate (Fintype.card A) ξ δ τ m
  let pm := hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable γm
    (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m)
  have hγm_pos : 0 < γm := by
    refine igwLearningRate_pos Fintype.card_pos ξ δ τ m fun hm2 ↦ ?_
    have hk1 : 1 ≤ m - 1 := by omega
    have hklt : m - 1 < M := by omega
    have h := hξ_pos (m - 1) hk1 hklt
    rwa [show m - 1 + 1 = m by omega] at h
  rw [condExpectedRegret_eq_integral_invCdfPolicy D pm]
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  have hint_true : Integrable (fun u : ℝ ↦ trueInstRegret D (invCdfPolicy pm u)) ν := by
    have heq : (fun u : ℝ ↦ trueInstRegret D (invCdfPolicy pm u)) =
        fun u ↦ ∫ x, (condMeanReward D x (optimalPolicy D x) -
          condMeanReward D x (invCdfPolicy pm u x)) ∂(contextMarginal D) :=
      funext fun u ↦ trueInstRegret_eq_integral D (measurable_invCdfPolicy pm u)
    rw [heq]
    exact integrable_integral_invCdfPolicy (contextMarginal D) pm
      (isBoundedMeasurableModel_optimalGap D)
  have hint_est : Integrable (fun u : ℝ ↦ instRegret D (gHat m) (invCdfPolicy pm u)) ν := by
    rw [show (fun u : ℝ ↦ instRegret D (gHat m) (invCdfPolicy pm u)) =
        fun u ↦ ∫ x, (gHat m x (greedyPolicy (gHat m) x) - gHat m x (invCdfPolicy pm u x))
          ∂(contextMarginal D) from funext fun u ↦ instRegret_def D (gHat m) (invCdfPolicy pm u)]
    exact integrable_integral_invCdfPolicy (contextMarginal D) pm
      (isBoundedMeasurableModel_greedyGap (hgHat m hm1 hmM))
  have hmono : ∫ u, trueInstRegret D (invCdfPolicy pm u) ∂ν ≤
      ∫ u, (2 * instRegret D (gHat m) (invCdfPolicy pm u) +
        5.15 * (Fintype.card A : ℝ) / γm) ∂ν :=
    integral_mono hint_true ((hint_est.const_mul 2).add (integrable_const _)) fun u ↦
      (policy_instRegret_equiv D τ ξ δ hgHat1 hgHat hξ_pos hγ_ratio hReg
        hm1 hmM (measurable_invCdfPolicy pm u)).1
  have hrhs_eq : ∫ u, (2 * instRegret D (gHat m) (invCdfPolicy pm u) +
        5.15 * (Fintype.card A : ℝ) / γm) ∂ν =
      2 * (∫ u, instRegret D (gHat m) (invCdfPolicy pm u) ∂ν) +
        5.15 * (Fintype.card A : ℝ) / γm := by
    rw [integral_add (hint_est.const_mul 2) (integrable_const _), integral_const_mul]
    simp
  have hest_le : ∫ u, instRegret D (gHat m) (invCdfPolicy pm u) ∂ν ≤
      (Fintype.card A : ℝ) / γm :=
    integral_invCdfPolicy_instRegret_le D (hgHat m hm1 hmM) hγm_pos
  calc
    ∫ u, trueInstRegret D (invCdfPolicy pm u) ∂ν
      ≤ 2 * (∫ u, instRegret D (gHat m) (invCdfPolicy pm u) ∂ν) +
          5.15 * (Fintype.card A : ℝ) / γm := hmono.trans_eq hrhs_eq
    _ ≤ 2 * ((Fintype.card A : ℝ) / γm) + 5.15 * (Fintype.card A : ℝ) / γm := by
        linarith
    _ = (2 + 5.15) * (Fintype.card A : ℝ) / γm := by ring

/-- Finite-context randomized-policy version of `hteigwKernel_trueRegret_le` (`Lemma 7`,
`lem:QmRegTrue`):
$\sum_{\pi \in \Psi} Q_m(\pi)\,\mathrm{Reg}(\pi) \le \frac{(2 + 5.15)\, K}{\gamma_m}$. -/
theorem sum_policyProductProb_trueInstRegret_le
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ)
    {M : ℕ}
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δ τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δ τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δ τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    ∑ π : X → A, policyProductProb
        (hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
          (igwLearningRate (Fintype.card A) ξ δ τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δ τ m)) π *
        trueInstRegret D π ≤
      (2 + 5.15) * (Fintype.card A : ℝ) / igwLearningRate (Fintype.card A) ξ δ τ m := by
  rw [← condExpectedRegret_eq_sum_policyProductProb D _]
  exact hteigwKernel_trueRegret_le D τ ξ δ hgHat1 hgHat hξ_pos hγ_ratio hReg hm1 hmM

end EarlyEpochEquivalence

end Papers.arxiv_2203_16668
