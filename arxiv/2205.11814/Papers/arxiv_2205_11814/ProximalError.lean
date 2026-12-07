module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linrui Zhang, Li Shen, Long Yang, Shixiang
   Chen, Bo Yuan, Xueqian Wang, Dacheng Tao, "Penalized Proximal Policy Optimization for Safe
   Reinforcement Learning", arXiv:2205.11814 (v2), https://arxiv.org/abs/2205.11814. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11814.PolicyImprovement
public import Papers.arxiv_2205_11814.ExactPenalty
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proximal Surrogate Error Bound (Theorem 3), Clipped P3O Objective, and Multi-Agent P3O

Formalization of Lemma 4, Theorem 3, the clipped P3O surrogate loss properties (`\eqref{cppo5}`,
`\eqref{L_R_CLIP}`, `\eqref{L_C_CLIP}`), and the Multi-Agent P3O (`MAP3O`) extension to
`DecPOCMDP` (Appendix Section 4, `content/7_appendix.tex:229-320`) in `arXiv:2205.11814v2`.

## Main declarations

- `Papers.arxiv_2205_11814.CMDP.surrogateLowerBound`,
  `Papers.arxiv_2205_11814.CMDP.surrogateUpperBound`,
  `Papers.arxiv_2205_11814.CMDP.lemma4_policyReturn_sub_bounds`: Lemma 4 establishing
  $D_{\pi, f}^-(\pi') \le J_f(\pi') - J_f(\pi) \le D_{\pi, f}^+(\pi')$.
- `Papers.arxiv_2205_11814.CMDP.abs_stateDistParamRewardLoss_sub_le`,
  `Papers.arxiv_2205_11814.CMDP.abs_stateDistParamCostConstraint_sub_le`,
  `Papers.arxiv_2205_11814.CMDP.theorem3_proximal_error_bound`: Theorem 3 bounding
  $|\mathcal{L}^\pi(\pi) - \mathcal{L}^{\pi_k}(\pi)| \le (1 + \kappa m)\,\frac{\gamma
  \|\varepsilon^\pi\|_\infty \sqrt{2\delta}}{1 - \gamma}$.
- `Papers.arxiv_2205_11814.CMDP.clippedRewardLoss_self`,
  `Papers.arxiv_2205_11814.CMDP.clippedCostLoss_self`,
  `Papers.arxiv_2205_11814.CMDP.p3oLoss_self_eq_zero_iff_isFeasiblePolicy`,
  `Papers.arxiv_2205_11814.CMDP.samplePenalizedObj_le_p3oLoss`: anchor identities, feasibility
  vanishing, and conservative upper-bound property of the clipped P3O surrogate `\eqref{cppo5}`.
- `Papers.arxiv_2205_11814.DecPOCMDP.policyImprovement`,
  `Papers.arxiv_2205_11814.DecPOCMDP.exactPenalty`,
  `Papers.arxiv_2205_11814.DecPOCMDP.proximalError`: Multi-Agent P3O (`MAP3O`) policy
  improvement, exact penalty equivalence, and proximal approximation error bounds on `DecPOCMDP`.

## Source correspondence

Corresponds to `arXiv:2205.11814v2`:
- Section 4 (`content/4_methdology.tex:57-68, 128-156`, Equations `\eqref{cppo4}`–`\eqref{L_C_CLIP}`
  and Theorem `\ref{proximal-error}`): `CMDP.theorem3_proximal_error_bound`,
  `CMDP.clippedRewardLoss_self`, `CMDP.clippedCostLoss_self`,
  `CMDP.p3oLoss_self_eq_zero_iff_isFeasiblePolicy`, `CMDP.samplePenalizedObj_le_p3oLoss`.
- Appendix Section 3 (`content/7_appendix.tex:172-226`, Problems `\eqref{M}`–`\eqref{N}`, Lemma
  `\ref{approxiamte_error1}`, and Theorem `\ref{th:appendix3}`): `CMDP.surrogateLowerBound`,
  `CMDP.surrogateUpperBound`, `CMDP.lemma4_policyReturn_sub_bounds`,
  `CMDP.abs_stateDistParamRewardLoss_sub_le`, `CMDP.abs_stateDistParamCostConstraint_sub_le`,
  `CMDP.theorem3_proximal_error_bound`.
- Appendix Section 4 (`content/7_appendix.tex:229-320`, Multi-Agent P3O):
  `DecPOCMDP.policyImprovement`, `DecPOCMDP.exactPenalty`, `DecPOCMDP.proximalError`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 2 (`\ref{exact-penalty}`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_11814

namespace CMDP

section Lemma4AndTheorem3
variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {m : ℕ} (M : CMDP S A m)

/-- Expected policy-divergence parameter
$\delta(\pi' \parallel \pi) = \mathbb{E}_{s \sim d^\pi}[D_{\mathrm{KL}}(\pi'(\cdot \mid s)
\parallel \pi(\cdot \mid s))]$. -/
def expectedPolicyKL (π π' : S → PMF A) : ℝ :=
  ∑ s : S, M.futureStateDist π s *
    (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal

omit [MeasurableSingletonClass A] in
/-- Definitional unfolding of `CMDP.expectedPolicyKL`. -/
lemma expectedPolicyKL_def (π π' : S → PMF A) :
    M.expectedPolicyKL π π' =
      ∑ s : S, M.futureStateDist π s *
        (InformationTheory.klDiv (π' s).toMeasure (π s).toMeasure).toReal := (rfl)

/-- Lower surrogate bound $D_{\pi, f}^-(\pi')$ in Lemma 4 (`\label{approxiamte_error1}`,
`content/7_appendix.tex:197`). -/
def surrogateLowerBound (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) : ℝ :=
  (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
    ∑ a : A, (π s a).toReal *
      (importanceRatio π' π s a * M.advantageFn f π s a -
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ))

omit [MeasurableSingletonClass A] in
/-- Definitional unfolding of `CMDP.surrogateLowerBound`. -/
lemma surrogateLowerBound_def (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) :
    M.surrogateLowerBound f ε π π' =
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
        ∑ a : A, (π s a).toReal *
          (importanceRatio π' π s a * M.advantageFn f π s a -
            M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ)) := (rfl)

/-- Upper surrogate bound $D_{\pi, f}^+(\pi')$ in Lemma 4 (`\label{approxiamte_error1}`,
`content/7_appendix.tex:197`). -/
def surrogateUpperBound (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) : ℝ :=
  (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
    ∑ a : A, (π s a).toReal *
      (importanceRatio π' π s a * M.advantageFn f π s a +
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ))

omit [MeasurableSingletonClass A] in
/-- Definitional unfolding of `CMDP.surrogateUpperBound`. -/
lemma surrogateUpperBound_def (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) :
    M.surrogateUpperBound f ε π π' =
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
        ∑ a : A, (π s a).toReal *
          (importanceRatio π' π s a * M.advantageFn f π s a +
            M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ)) := (rfl)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma futureStateDist_sum_eq_one (π : S → PMF A) :
    ∑ s : S, M.futureStateDist π s = 1 := by
  rw [futureStateDist_def,
    ProbabilityTheory.sum_discountedStateDist_eq M.P M.hγ₀ M.hγ₁ (fun s ↦ (M.μ s).toReal) π,
    PMF.sum_toReal_eq_one]

omit [MeasurableSingletonClass A] in
private lemma surrogateUpperBound_eq_add (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) :
    M.surrogateUpperBound f ε π π' =
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
        ∑ a : A, (π s a).toReal *
          (importanceRatio π' π s a * M.advantageFn f π s a) +
      M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ) ^ 2 := by
  have hne : 1 - M.γ ≠ 0 := sub_ne_zero.mpr M.hγ₁.ne'
  rw [surrogateUpperBound_def]
  have hinner : ∀ s : S, ∑ a : A, (π s a).toReal *
      (importanceRatio π' π s a * M.advantageFn f π s a +
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ)) =
      (∑ a : A, (π s a).toReal * (importanceRatio π' π s a * M.advantageFn f π s a)) +
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ) := fun s ↦ by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    M.futureStateDist_sum_eq_one π, one_mul, mul_add]
  congr 1
  field_simp [hne]

omit [MeasurableSingletonClass A] in
private lemma surrogateLowerBound_eq_sub (f : S → A → S → ℝ) (ε : ℝ) (π π' : S → PMF A) :
    M.surrogateLowerBound f ε π π' =
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
        ∑ a : A, (π s a).toReal *
          (importanceRatio π' π s a * M.advantageFn f π s a) -
      M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ) ^ 2 := by
  have hne : 1 - M.γ ≠ 0 := sub_ne_zero.mpr M.hγ₁.ne'
  rw [surrogateLowerBound_def]
  have hinner : ∀ s : S, ∑ a : A, (π s a).toReal *
      (importanceRatio π' π s a * M.advantageFn f π s a -
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ)) =
      (∑ a : A, (π s a).toReal * (importanceRatio π' π s a * M.advantageFn f π s a)) -
        M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ) := fun s ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    M.futureStateDist_sum_eq_one π, one_mul, mul_sub]
  congr 1
  field_simp [hne]

/-- Core bound between $J_f(\pi') - J_f(\pi)$ and its importance-sampled surrogate under $\pi$. -/
theorem abs_expectedReturn_sub_importance_surrogate_le (f : S → A → S → ℝ) {π π' : S → PMF A}
    (hac : ∀ s a, 0 < M.futureStateDist π s → π s a = 0 → π' s a = 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ s : S, |∑ a : A, (π' s a).toReal * M.advantageFn f π s a| ≤ ε) :
    |M.expectedReturn f π' - M.expectedReturn f π -
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
          ∑ a : A, (π s a).toReal *
            (importanceRatio π' π s a * M.advantageFn f π s a)| ≤
      M.γ * ε * Real.sqrt (2 * M.expectedPolicyKL π π') / (1 - M.γ) ^ 2 := by
  have h := ProbabilityTheory.abs_policyReturn_sub_importance_surrogate_le M.P
    (M.expectedStepReward f) M.hγ₀ M.hγ₁ (μ := fun s ↦ (M.μ s).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one M.μ)
    (fun s a hds hpa ↦ hac s a (by rwa [futureStateDist_def]) hpa) hε₀
    (by simpa only [advantageFn_def] using hε)
  simpa only [expectedReturn_def, valueFn_def, advantageFn_def, futureStateDist_def,
    expectedPolicyKL_def, importanceRatio_apply, ← Finset.sum_sub_distrib, ← mul_sub,
    mul_assoc] using h

/-- **Lemma 4 (`\label{approxiamte_error1}`, `content/7_appendix.tex:192-206`)**:
for any transition-dependent function $f : S \times A \times S \to \mathbb{R}$, policies
$\pi, \pi'$, and advantage bound $\varepsilon_f^{\pi'} = \max_s |\mathbb{E}_{a \sim \pi'}
A_f^\pi(s, a)| \le \varepsilon$,
$$D_{\pi, f}^-(\pi') \le J_f(\pi') - J_f(\pi) \le D_{\pi, f}^+(\pi').$$ -/
theorem lemma4_policyReturn_sub_bounds (f : S → A → S → ℝ) {π π' : S → PMF A}
    (hac : ∀ s a, 0 < M.futureStateDist π s → π s a = 0 → π' s a = 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ s : S, |∑ a : A, (π' s a).toReal * M.advantageFn f π s a| ≤ ε) :
    M.surrogateLowerBound f ε π π' ≤ M.expectedReturn f π' - M.expectedReturn f π ∧
      M.expectedReturn f π' - M.expectedReturn f π ≤ M.surrogateUpperBound f ε π π' := by
  have habs := abs_le.mp (M.abs_expectedReturn_sub_importance_surrogate_le f hac hε₀ hε)
  rw [M.surrogateLowerBound_eq_sub, M.surrogateUpperBound_eq_add]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Reward surrogate approximation error between `\eqref{M}` and `\eqref{N}`:
$$|\mathcal{L}_R^\pi(\pi) - \mathcal{L}_R^{\pi_k}(\pi)|
  \le \frac{\gamma \varepsilon_R^\pi \sqrt{2\delta}}{1 - \gamma}$$
(`content/7_appendix.tex:222`). -/
theorem abs_stateDistParamRewardLoss_sub_le {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0)
    {εR : ℝ} (hε₀ : 0 ≤ εR)
    (hε : ∀ s : S, |∑ a : A, (π s a).toReal * M.advantageFn M.R πk s a| ≤ εR) :
    |M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π| ≤
      M.γ * εR * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) := by
  have hpos : 0 < 1 - M.γ := sub_pos.mpr M.hγ₁
  have hne : 1 - M.γ ≠ 0 := hpos.ne'
  have h1 : M.stateDistParamRewardLoss π πk π =
      -(1 - M.γ) * (M.expectedReturn M.R π - M.expectedReturn M.R πk) := by
    rw [← M.paramRewardLoss_def, M.paramRewardLoss_eq_neg_surrogateAdvantageObj hac,
      M.expectedReturn_sub_eq_surrogateAdvantage M.R πk π, surrogateAdvantageObj_def]
    field_simp [hne]
  have h2 : M.stateDistParamRewardLoss πk πk π =
      -(∑ s : S, M.futureStateDist πk s *
        ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)) := by
    rw [stateDistParamRewardLoss_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_neg]
    congr 1
    have hneg : ∀ a : A, (πk s a).toReal * (-importanceRatio π πk s a * M.advantageFn M.R πk s a) =
        -((πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)) :=
      fun a ↦ by ring
    simp_rw [hneg]
    rw [Finset.sum_neg_distrib]
  rw [h1, h2]
  have habs := M.abs_expectedReturn_sub_importance_surrogate_le M.R
    (fun s a _ hpa ↦ hac s a hpa) hε₀ hε
  have hscale : |-(1 - M.γ) * (M.expectedReturn M.R π - M.expectedReturn M.R πk) -
      -(∑ s : S, M.futureStateDist πk s *
        ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a))| =
      (1 - M.γ) * |M.expectedReturn M.R π - M.expectedReturn M.R πk -
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)| := by
    have heq : -(1 - M.γ) * (M.expectedReturn M.R π - M.expectedReturn M.R πk) -
        -(∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)) =
        -(1 - M.γ) * (M.expectedReturn M.R π - M.expectedReturn M.R πk -
          (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
            ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)) := by
      field_simp [hne]
      ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hpos.le]
  rw [hscale]
  calc
    (1 - M.γ) * |M.expectedReturn M.R π - M.expectedReturn M.R πk -
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)|
      ≤ (1 - M.γ) * (M.γ * εR * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) ^ 2) :=
          mul_le_mul_of_nonneg_left habs hpos.le
    _ = M.γ * εR * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) := by
          field_simp [hne]

/-- Cost surrogate approximation error between `\eqref{M}` and `\eqref{N}` for each $i$:
$$|\mathcal{L}_{C_i}^\pi(\pi) - \mathcal{L}_{C_i}^{\pi_k}(\pi)|
  \le \frac{\gamma \varepsilon_{C_i}^\pi \sqrt{2\delta}}{1 - \gamma}$$
(`content/7_appendix.tex:222`). -/
theorem abs_stateDistParamCostConstraint_sub_le {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0) (i : Fin m)
    {εC : ℝ} (hε₀ : 0 ≤ εC)
    (hε : ∀ s : S, |∑ a : A, (π s a).toReal * M.advantageFn (M.C i) πk s a| ≤ εC) :
    |M.stateDistParamCostConstraint π πk π i - M.stateDistParamCostConstraint πk πk π i| ≤
      M.γ * εC * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) := by
  have hpos : 0 < 1 - M.γ := sub_pos.mpr M.hγ₁
  have hne : 1 - M.γ ≠ 0 := hpos.ne'
  have h1 : M.stateDistParamCostConstraint π πk π i =
      (1 - M.γ) * (M.expectedReturn (M.C i) π - M.d i) := by
    rw [← M.paramCostConstraint_def, M.paramCostConstraint_eq_mul_surrogateCostConstraint_sub hac i,
      M.expectedReturn_C_eq_surrogateCostConstraint πk π i]
  rw [h1, stateDistParamCostConstraint_def]
  have habs := M.abs_expectedReturn_sub_importance_surrogate_le (M.C i)
    (fun s a _ hpa ↦ hac s a hpa) hε₀ hε
  have hscale : |(1 - M.γ) * (M.expectedReturn (M.C i) π - M.d i) -
      ((∑ s : S, M.futureStateDist πk s *
        ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)) +
        (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i))| =
      (1 - M.γ) * |M.expectedReturn (M.C i) π - M.expectedReturn (M.C i) πk -
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal *
            (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)| := by
    have heq : (1 - M.γ) * (M.expectedReturn (M.C i) π - M.d i) -
        ((∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)) +
          (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i)) =
        (1 - M.γ) * (M.expectedReturn (M.C i) π - M.expectedReturn (M.C i) πk -
          (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
            ∑ a : A, (πk s a).toReal *
              (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)) := by
      field_simp [hne]
      ring
    rw [heq, abs_mul, abs_of_nonneg hpos.le]
  rw [hscale]
  calc
    (1 - M.γ) * |M.expectedReturn (M.C i) π - M.expectedReturn (M.C i) πk -
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist πk s *
          ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)|
      ≤ (1 - M.γ) * (M.γ * εC * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) ^ 2) :=
          mul_le_mul_of_nonneg_left habs hpos.le
    _ = M.γ * εC * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ) := by
          field_simp [hne]

/-- **Theorem 3 (`\label{proximal-error}` / `\label{th:appendix3}`,
`content/4_methdology.tex:128-131`, `content/7_appendix.tex:210-226`)**:
for any policy $\pi$ with $\pi_k(a \mid s) = 0 \implies \pi(a \mid s) = 0$, penalty factor
$\kappa \ge 0$, KL divergence $\delta = \mathbb{E}_{s \sim d^{\pi_k}}[D_{\mathrm{KL}}(\pi
\parallel \pi_k)[s]]$, and uniform advantage bound $\varepsilon_{\max} \ge 0$ dominating
$\max_s |\mathbb{E}_{a \sim \pi} A_f^{\pi_k}(s, a)|$ for $f \in \{R, C_1, \dots, C_m\}$,
$$\bigl|\mathcal{L}^\pi(\pi) - \mathcal{L}^{\pi_k}(\pi)\bigr|
  \le (1 + \kappa m)\,\frac{\gamma\,\varepsilon_{\max}\sqrt{2\delta}}{1 - \gamma}.$$ -/
theorem theorem3_proximal_error_bound {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0)
    {κ εMax : ℝ} (hκ₀ : 0 ≤ κ) (hε₀ : 0 ≤ εMax)
    (hεR : ∀ s : S, |∑ a : A, (π s a).toReal * M.advantageFn M.R πk s a| ≤ εMax)
    (hεC : ∀ (i : Fin m) (s : S),
      |∑ a : A, (π s a).toReal * M.advantageFn (M.C i) πk s a| ≤ εMax) :
    |M.penalizedParamObj κ πk π - M.samplePenalizedObj κ πk π| ≤
      (1 + κ * (m : ℝ)) * (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) := by
  rw [penalizedParamObj_def, samplePenalizedObj_def, stateDistPenalizedObj_def,
    stateDistPenalizedObj_def]
  have hdiff : (M.stateDistParamRewardLoss π πk π +
      κ * ∑ i : Fin m, max 0 (M.stateDistParamCostConstraint π πk π i)) -
      (M.stateDistParamRewardLoss πk πk π +
      κ * ∑ i : Fin m, max 0 (M.stateDistParamCostConstraint πk πk π i)) =
      (M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π) +
      κ * ∑ i : Fin m, (max 0 (M.stateDistParamCostConstraint π πk π i) -
        max 0 (M.stateDistParamCostConstraint πk πk π i)) := by
    rw [add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hrelu : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hR := M.abs_stateDistParamRewardLoss_sub_le hac hε₀ hεR
  have hC_sum : ∑ i : Fin m, |max 0 (M.stateDistParamCostConstraint π πk π i) -
      max 0 (M.stateDistParamCostConstraint πk πk π i)| ≤
      (m : ℝ) * (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) := by
    calc
      ∑ i : Fin m, |max 0 (M.stateDistParamCostConstraint π πk π i) -
          max 0 (M.stateDistParamCostConstraint πk πk π i)|
        ≤ ∑ i : Fin m, |M.stateDistParamCostConstraint π πk π i -
            M.stateDistParamCostConstraint πk πk π i| :=
            Finset.sum_le_sum fun i _ ↦ hrelu _ _
      _ ≤ ∑ _i : Fin m, (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) :=
            Finset.sum_le_sum fun i _ ↦
              M.abs_stateDistParamCostConstraint_sub_le hac i hε₀ (hεC i)
      _ = (m : ℝ) * (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) := by
            simp
  calc
    |(M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π) +
        κ * ∑ i : Fin m, (max 0 (M.stateDistParamCostConstraint π πk π i) -
          max 0 (M.stateDistParamCostConstraint πk πk π i))|
      ≤ |M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π| +
          |κ * ∑ i : Fin m, (max 0 (M.stateDistParamCostConstraint π πk π i) -
            max 0 (M.stateDistParamCostConstraint πk πk π i))| := abs_add_le _ _
    _ = |M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π| +
          κ * |∑ i : Fin m, (max 0 (M.stateDistParamCostConstraint π πk π i) -
            max 0 (M.stateDistParamCostConstraint πk πk π i))| := by
          rw [abs_mul, abs_of_nonneg hκ₀]
    _ ≤ |M.stateDistParamRewardLoss π πk π - M.stateDistParamRewardLoss πk πk π| +
          κ * ∑ i : Fin m, |max 0 (M.stateDistParamCostConstraint π πk π i) -
            max 0 (M.stateDistParamCostConstraint πk πk π i)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) +
          κ * ((m : ℝ) * (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ))) :=
          add_le_add hR (mul_le_mul_of_nonneg_left hC_sum hκ₀)
    _ = (1 + κ * (m : ℝ)) *
          (M.γ * εMax * Real.sqrt (2 * M.expectedPolicyKL πk π) / (1 - M.γ)) := by ring

end Lemma4AndTheorem3

/-! ### Clipped P3O Surrogate Objective Properties (`\eqref{cppo5}`, `\eqref{L_R_CLIP}`,
`\eqref{L_C_CLIP}`) -/

section ClippedSurrogate
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

private lemma min_mul_clipRatio_le (r ε adv : ℝ) :
    min (r * adv) (clipRatio r ε * adv) ≤ r * adv :=
  min_le_left _ _

private lemma mul_le_max_clipRatio (r ε adv : ℝ) :
    r * adv ≤ max (r * adv) (clipRatio r ε * adv) :=
  le_max_left _ _

/-- Conservative upper-bound property of the clipped reward surrogate:
$\mathcal{L}_R^{\pi_k}(\pi) \le \mathcal{L}_R^{\mathrm{CLIP}}(\pi)$ for every policy $\pi$. -/
theorem stateDistParamRewardLoss_le_clippedRewardLoss (ε : ℝ) (πk π : S → PMF A) :
    M.stateDistParamRewardLoss πk πk π ≤ M.clippedRewardLoss ε πk π := by
  rw [stateDistParamRewardLoss_def, clippedRewardLoss_def]
  have hfd : ∀ s : S, 0 ≤ M.futureStateDist πk s := fun s ↦ by
    rw [futureStateDist_def]
    exact ProbabilityTheory.discountedStateDist_nonneg M.P M.hγ₀ M.hγ₁
      (fun _ ↦ ENNReal.toReal_nonneg) πk s
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hfd s)
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [neg_mul]
  exact neg_le_neg (min_mul_clipRatio_le _ _ _)

/-- Conservative upper-bound property of each clipped cost surrogate:
$\mathcal{L}_{C_i}^{\pi_k}(\pi) \le \mathcal{L}_{C_i}^{\mathrm{CLIP}}(\pi)$ for every policy $\pi$.
-/
theorem stateDistParamCostConstraint_le_clippedCostLoss (ε : ℝ) (πk π : S → PMF A) (i : Fin m) :
    M.stateDistParamCostConstraint πk πk π i ≤ M.clippedCostLoss ε πk π i := by
  rw [stateDistParamCostConstraint_def, clippedCostLoss_def]
  have hfd : ∀ s : S, 0 ≤ M.futureStateDist πk s := fun s ↦ by
    rw [futureStateDist_def]
    exact ProbabilityTheory.discountedStateDist_nonneg M.P M.hγ₀ M.hγ₁
      (fun _ ↦ ENNReal.toReal_nonneg) πk s
  refine add_le_add_left (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hfd s)) _
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact mul_le_max_clipRatio _ _ _

/-- **P3O Clipped Surrogate Majorization (`\eqref{cppo4}` vs `\eqref{cppo5}`)**:
for $\kappa \ge 0$, the clipped P3O objective $\mathcal{L}^{\mathrm{P3O}}(\pi)$ majorizes the
unclipped sample-trajectory penalized objective $\mathcal{L}^{\pi_k}(\pi)$ at every policy $\pi$:
$$\mathcal{L}^{\pi_k}(\pi) \le \mathcal{L}^{\mathrm{P3O}}(\pi).$$ -/
theorem samplePenalizedObj_le_p3oLoss {κ : ℝ} (hκ₀ : 0 ≤ κ) (ε : ℝ) (πk π : S → PMF A) :
    M.samplePenalizedObj κ πk π ≤ M.p3oLoss κ ε πk π := by
  rw [samplePenalizedObj_def, stateDistPenalizedObj_def, p3oLoss_def]
  refine add_le_add (M.stateDistParamRewardLoss_le_clippedRewardLoss ε πk π)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hκ₀)
  exact max_le_max le_rfl (M.stateDistParamCostConstraint_le_clippedCostLoss ε πk π i)

/-- At the anchor policy $\pi = \pi_k$ with $0 \le \epsilon$, the clipped reward loss vanishes:
$\mathcal{L}_R^{\mathrm{CLIP}}(\pi_k) = 0$. -/
@[simp] theorem clippedRewardLoss_self {ε : ℝ} (hε₀ : 0 ≤ ε) (πk : S → PMF A) :
    M.clippedRewardLoss ε πk πk = 0 := by
  rw [clippedRewardLoss_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hinner : ∑ a : A, (πk s a).toReal *
      (-min (importanceRatio πk πk s a * M.advantageFn M.R πk s a)
        (clipRatio (importanceRatio πk πk s a) ε * M.advantageFn M.R πk s a)) =
      -(∑ a : A, (πk s a).toReal * M.advantageFn M.R πk s a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hpa : πk s a = 0
    · simp [hpa]
    · have hpa_real : (πk s a).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hpa, (πk s).apply_ne_top a⟩
      have hr : importanceRatio πk πk s a = 1 := by
        rw [importanceRatio_apply]
        exact div_self hpa_real
      have hclip : clipRatio 1 ε = 1 := by
        rw [clipRatio_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hr, hclip, one_mul, min_self]
      ring
  rw [hinner, advantageFn_def, ProbabilityTheory.sum_randPolicyAdvantage_eq_zero,
    neg_zero, mul_zero]

/-- At the anchor policy $\pi = \pi_k$ with $0 \le \epsilon$, each clipped cost loss evaluates to
$(1 - \gamma)(J_{C_i}(\pi_k) - d_i)$. -/
@[simp] theorem clippedCostLoss_self {ε : ℝ} (hε₀ : 0 ≤ ε) (πk : S → PMF A) (i : Fin m) :
    M.clippedCostLoss ε πk πk i = (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i) := by
  rw [clippedCostLoss_def]
  have hzero : ∑ s : S, M.futureStateDist πk s *
      ∑ a : A, (πk s a).toReal *
        max (importanceRatio πk πk s a * M.advantageFn (M.C i) πk s a)
          (clipRatio (importanceRatio πk πk s a) ε * M.advantageFn (M.C i) πk s a) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hinner : ∑ a : A, (πk s a).toReal *
        max (importanceRatio πk πk s a * M.advantageFn (M.C i) πk s a)
          (clipRatio (importanceRatio πk πk s a) ε * M.advantageFn (M.C i) πk s a) =
        ∑ a : A, (πk s a).toReal * M.advantageFn (M.C i) πk s a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hpa : πk s a = 0
      · simp [hpa]
      · have hpa_real : (πk s a).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hpa, (πk s).apply_ne_top a⟩
        have hr : importanceRatio πk πk s a = 1 := by
          rw [importanceRatio_apply]
          exact div_self hpa_real
        have hclip : clipRatio 1 ε = 1 := by
          rw [clipRatio_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hr, hclip, one_mul, max_self]
    rw [hinner, advantageFn_def, ProbabilityTheory.sum_randPolicyAdvantage_eq_zero, mul_zero]
  rw [hzero, zero_add]

/-- At the anchor policy $\pi = \pi_k$ with $0 \le \epsilon$ and $0 < \kappa$, the P3O objective
$\mathcal{L}^{\mathrm{P3O}}(\pi_k)$ vanishes if and only if $\pi_k \in \Pi_C$ is feasible. -/
theorem p3oLoss_self_eq_zero_iff_isFeasiblePolicy {κ ε : ℝ} (hκ₀ : 0 < κ) (hε₀ : 0 ≤ ε)
    (πk : S → PMF A) :
    M.p3oLoss κ ε πk πk = 0 ↔ M.IsFeasiblePolicy πk := by
  have hpos : 0 < 1 - M.γ := sub_pos.mpr M.hγ₁
  rw [p3oLoss_def, M.clippedRewardLoss_self hε₀, zero_add, mul_eq_zero,
    or_iff_right hκ₀.ne', Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _),
    isFeasiblePolicy_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [M.clippedCostLoss_self hε₀] at hi
    have hle : (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i) ≤ 0 :=
      max_eq_left_iff.mp hi
    have hsub : M.expectedReturn (M.C i) πk - M.d i ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
    linarith
  · rw [M.clippedCostLoss_self hε₀]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (h i)))

end ClippedSurrogate

end CMDP

/-! ### Multi-Agent P3O (`MAP3O`) Extension to `DecPOCMDP` (Appendix Section 4) -/

section MultiAgentP3O
variable {S : Type*} {N : ℕ} {A : Fin N → Type*} {Ω : Fin N → Type*} {m : ℕ}
  [Fintype S] [∀ i, Fintype (A i)] (G : DecPOCMDP S N A Ω m)

/-- **MAP3O Policy Improvement & Safety (`content/7_appendix.tex:233-320`)**:
any joint policy update $\boldsymbol{\pi}_{k+1}$ solving the surrogate problem `\eqref{cppo1}` on
the induced joint CMDP `G.toCMDP` from a feasible joint policy $\boldsymbol{\pi}_k$ achieves
monotonic global reward improvement and global safety constraint satisfaction. -/
theorem DecPOCMDP.policyImprovement
    {πk πNext : S → PMF (∀ i : Fin N, A i)}
    (hk : G.toCMDP.IsFeasiblePolicy πk) (hopt : G.toCMDP.IsSurrogateOptimal πk πNext) :
    G.toCMDP.expectedReturn G.toCMDP.R πk ≤ G.toCMDP.expectedReturn G.toCMDP.R πNext ∧
      G.toCMDP.IsFeasiblePolicy πNext :=
  G.toCMDP.proposition1_monotonic_improvement_and_safety hk hopt

/-- **MAP3O Exact Penalty Equivalence**: for any parameterized joint policy family
$\boldsymbol{\pi}(\theta)$ and KKT saddle optimum $(\bar\theta, \bar\lambda)$ of the joint
constrained surrogate problem, whenever $\kappa > \|\bar\lambda\|_\infty$, minimizing the
unconstrained penalized MAP3O objective yields the exact same optimal solution set. -/
theorem DecPOCMDP.exactPenalty {Θ : Type*}
    (π : Θ → S → PMF (∀ i : Fin N, A i)) (πk : S → PMF (∀ i : Fin N, A i))
    {θBar : Θ} {lamBar : Fin m → ℝ}
    (hkkt : IsKKTSaddlePoint (fun θ ↦ G.toCMDP.paramRewardLoss πk (π θ))
      (fun j θ ↦ G.toCMDP.paramCostConstraint πk (π θ) j) θBar lamBar)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ j : Fin m, lamBar j < κ) (θ : Θ) :
    IsPenalizedMinimizer (fun θ' ↦ G.toCMDP.paramRewardLoss πk (π θ'))
      (fun j θ' ↦ G.toCMDP.paramCostConstraint πk (π θ') j) κ θ ↔
      IsConstrainedOptimal (fun θ' ↦ G.toCMDP.paramRewardLoss πk (π θ'))
        (fun j θ' ↦ G.toCMDP.paramCostConstraint πk (π θ') j) θ :=
  G.toCMDP.penalizedParamObj_minimizer_iff_constrained_optimal π πk hkkt hκ₀ hκ θ

/-- **MAP3O Proximal Approximation Error Bound**: replacing the joint future state distribution
$d^{\boldsymbol{\pi}}$ by the current joint policy's state distribution $d^{\boldsymbol{\pi}_k}$
incurs worst-case objective discrepancy at most
$(1 + \kappa m)\,\frac{\gamma\,\varepsilon_{\max}\sqrt{2\delta}}{1 - \gamma}$. -/
theorem DecPOCMDP.proximalError
    [MeasurableSpace (∀ i : Fin N, A i)]
    (hsingleton : ∀ a : ∀ i : Fin N, A i, MeasurableSet ({a} : Set (∀ i : Fin N, A i)))
    {πk π : S → PMF (∀ i : Fin N, A i)}
    (hac : ∀ s a, πk s a = 0 → π s a = 0)
    {κ εMax : ℝ} (hκ₀ : 0 ≤ κ) (hε₀ : 0 ≤ εMax)
    (hεR : ∀ s : S, |∑ a : ∀ i : Fin N, A i,
      (π s a).toReal * G.toCMDP.advantageFn G.toCMDP.R πk s a| ≤ εMax)
    (hεC : ∀ (j : Fin m) (s : S), |∑ a : ∀ i : Fin N, A i,
      (π s a).toReal * G.toCMDP.advantageFn (G.toCMDP.C j) πk s a| ≤ εMax) :
    |G.toCMDP.penalizedParamObj κ πk π - G.toCMDP.samplePenalizedObj κ πk π| ≤
      (1 + κ * (m : ℝ)) *
        (G.toCMDP.γ * εMax * Real.sqrt (2 * G.toCMDP.expectedPolicyKL πk π) /
          (1 - G.toCMDP.γ)) := by
  have : MeasurableSingletonClass (∀ i : Fin N, A i) := ⟨hsingleton⟩
  exact G.toCMDP.theorem3_proximal_error_bound hac hκ₀ hε₀ hεR hεC

end MultiAgentP3O

end Papers.arxiv_2205_11814

end
end
