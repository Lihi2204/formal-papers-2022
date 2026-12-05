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

public import Papers.arxiv_2203_16668.RandomizedPolicy

import Mathlib.Tactic.Linarith

/-!
# Per-Epoch Regret and Decisional Divergence Bounds for HTEIGW

This module formalizes the per-epoch randomized-policy regret identities and bounds for the
Heterogeneous Treatment Effect Inverse Gap Weighting (`HTE-IGW`) action-selection kernel under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.condExpectedRegret_eq_integral_invCdfPolicy`,
  `Papers.arxiv_2203_16668.condExpectedRegret_eq_sum_policyProductProb`: conditional
  expected instantaneous regret identities via inverse-CDF randomized policies on arbitrary
  measurable context spaces and via product policy distributions on finite context spaces.
- `Papers.arxiv_2203_16668.hteigwKernel_estRegret_le`,
  `Papers.arxiv_2203_16668.integral_invCdfPolicy_instRegret_le`,
  `Papers.arxiv_2203_16668.sum_policyProductProb_instRegret_le` (`Lemma 3`): per-epoch
  estimated instantaneous regret bound $\le K / \gamma_m$.
- `Papers.arxiv_2203_16668.integrable_inv_hteigwKernel`,
  `Papers.arxiv_2203_16668.decisionalDivergence_hteigwKernel_le` (`Lemma 4`): integrability of
  inverse IGW propensities and decisional divergence bound
  $V(p_m, \pi) \le K + \gamma_m\,\mathrm{Reg}_{\hat{g}_m}(\pi)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Appendix B.6: `hteigwKernel_estRegret_le`,
  `integral_invCdfPolicy_instRegret_le`, `sum_policyProductProb_instRegret_le`.
- Appendix B.6: `decisionalDivergence_hteigwKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

section PerEpochBounds

/-- Pointwise reward suboptimality gap $f^*(x, \pi^*(x)) - f^*(x, a)$ is bounded and
measurable. -/
theorem isBoundedMeasurableModel_optimalGap {X A : Type*} [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    IsBoundedMeasurableModel
      (fun x a ↦ condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) := by
  classical
  have hopt : Measurable (fun x ↦ condMeanReward D x (optimalPolicy D x)) := by
    have heq : (fun x ↦ condMeanReward D x (optimalPolicy D x)) =
        fun x ↦ ∑ a' : A, if optimalPolicy D x = a' then condMeanReward D x a' else 0 := by
      ext x
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a' _ ↦
      Measurable.ite ((measurable_optimalPolicy D) (measurableSet_singleton a'))
        (measurable_condMeanReward D a') measurable_const
  rw [isBoundedMeasurableModel_iff]
  refine ⟨fun a ↦ hopt.sub (measurable_condMeanReward D a), 2, fun x a ↦ ?_⟩
  have h1 := condMeanReward_nonneg D x (optimalPolicy D x)
  have h2 := condMeanReward_le_one D x (optimalPolicy D x)
  have h3 := condMeanReward_nonneg D x a
  have h4 := condMeanReward_le_one D x a
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise estimated greedy gap $\hat{g}(x, \pi_{\hat{g}}(x)) - \hat{g}(x, a)$ is bounded and
measurable for any bounded measurable model $\hat{g}$. -/
theorem isBoundedMeasurableModel_greedyGap {X A : Type*} [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    IsBoundedMeasurableModel (fun x a ↦ g x (greedyPolicy g x) - g x a) := by
  classical
  have hgp : Measurable (fun x ↦ g x (greedyPolicy g x)) := by
    have heq : (fun x ↦ g x (greedyPolicy g x)) =
        fun x ↦ ∑ a' : A, if greedyPolicy g x = a' then g x a' else 0 := by
      ext x
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a' _ ↦
      Measurable.ite ((measurable_greedyPolicy hg.measurable) (measurableSet_singleton a'))
        (hg.measurable a') measurable_const
  obtain ⟨M, hb⟩ := hg.exists_bound
  rw [isBoundedMeasurableModel_iff]
  refine ⟨fun a ↦ hgp.sub (hg.measurable a), 2 * M, fun x a ↦ ?_⟩
  exact (abs_sub _ _).trans (by linarith [hb x (greedyPolicy g x), hb x a])

/-- Conditional expected instantaneous regret identity via inverse-CDF randomized policies on
arbitrary measurable context spaces:
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p(a \mid x)
(f^*(x, \pi^*(x)) - f^*(x, a))\big] =
\int_0^1 \mathrm{Reg}(\pi_u)\, du$. -/
theorem condExpectedRegret_eq_integral_invCdfPolicy
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    ∫ x, ∑ a : A, (p x).real {a} *
        (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
      ∂(contextMarginal D) =
      ∫ u in Set.Ico (0 : ℝ) 1, trueInstRegret D (invCdfPolicy p u) := by
  rw [integral_sum_kernel_eq_integral_invCdfPolicy (contextMarginal D) p
    (isBoundedMeasurableModel_optimalGap D)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  exact (trueInstRegret_eq_integral D (measurable_invCdfPolicy p u)).symm

/-- Conditional expected instantaneous regret identity on finite context spaces:
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p(a \mid x)
(f^*(x, \pi^*(x)) - f^*(x, a))\big] = \sum_{\pi \in \Psi} Q_p(\pi)\,\mathrm{Reg}(\pi)$. -/
theorem condExpectedRegret_eq_sum_policyProductProb
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    ∫ x, ∑ a : A, (p x).real {a} *
        (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
      ∂(contextMarginal D) =
      ∑ π : X → A, policyProductProb p π * trueInstRegret D π := by
  classical
  have hswap : ∀ x : X,
      ∑ a : A, (p x).real {a} *
          (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) =
        ∑ π : X → A, policyProductProb p π *
          (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x)) := by
    intro x
    calc
      ∑ a : A, (p x).real {a} * (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
        = ∑ a : A, (∑ π : X → A, if π x = a then policyProductProb p π else 0) *
            (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [sum_policyProductProb_ite_eq p x a]
      _ = ∑ a : A, ∑ π : X → A, if π x = a then
            policyProductProb p π *
              (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x)) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            split_ifs with hπ
            · rw [hπ]
            · rw [zero_mul]
      _ = ∑ π : X → A, ∑ a : A, if π x = a then
            policyProductProb p π *
              (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x)) else 0 :=
            Finset.sum_comm
      _ = ∑ π : X → A, policyProductProb p π *
            (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x)) := by
            simp
  simp_rw [hswap]
  have hint : ∀ π : X → A, Integrable (fun x ↦ policyProductProb p π *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x)))
      (contextMarginal D) := by
    intro π
    refine Integrable.const_mul ?_ _
    have hf_bm := isBoundedMeasurableModel_condMeanReward D
    exact (integrable_eval_policy hf_bm (measurable_optimalPolicy D) (contextMarginal D)).sub
      (integrable_eval_policy hf_bm (measurable_of_finite π) (contextMarginal D))
  rw [integral_finsetSum Finset.univ fun π _ ↦ hint π]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [integral_const_mul, ← trueInstRegret_eq_integral D (measurable_of_finite π)]

/-- Estimated implicit regret bound for an IGW kernel (`Lemma 3`, kernel expectation form):
for any bounded measurable model $\hat{g}$ and exploration rate $\gamma > 0$,
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p(a \mid x)
(\hat{g}(x, \pi_{\hat{g}}(x)) - \hat{g}(x, a))\big] \le \frac{K}{\gamma}$. -/
theorem hteigwKernel_estRegret_le {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gHat : X → A → ℝ} (hgHat : IsBoundedMeasurableModel gHat)
    {γ : ℝ} (hγ : 0 < γ) :
    ∫ x, ∑ a : A, (hteigwKernel gHat hgHat.measurable γ hγ.le x).real {a} *
        (gHat x (greedyPolicy gHat x) - gHat x a)
      ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) / γ := by
  have hint : Integrable (fun x ↦ ∑ a : A,
      (hteigwKernel gHat hgHat.measurable γ hγ.le x).real {a} *
        (gHat x (greedyPolicy gHat x) - gHat x a)) (contextMarginal D) := by
    refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hgap_bm := isBoundedMeasurableModel_greedyGap hgHat
    have hmeas : Measurable (fun x ↦ (hteigwKernel gHat hgHat.measurable γ hγ.le x).real {a} *
        (gHat x (greedyPolicy gHat x) - gHat x a)) := by
      simp_rw [hteigwKernel_real_singleton]
      exact (measurable_hteigwWeight gHat hgHat.measurable γ a).mul (hgap_bm.measurable a)
    obtain ⟨M, hb⟩ := hgHat.exists_bound
    refine Integrable.mono' (integrable_const (2 * M)) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, hteigwKernel_real_singleton,
      abs_of_nonneg (hteigwWeight_nonneg gHat hγ.le x a)]
    have hw1 : hteigwWeight gHat γ x a ≤ 1 := by
      calc
        hteigwWeight gHat γ x a
          ≤ ∑ a' : A, hteigwWeight gHat γ x a' :=
            Finset.single_le_sum
              (fun a' _ ↦ hteigwWeight_nonneg gHat hγ.le x a') (Finset.mem_univ a)
        _ = 1 := sum_hteigwWeight_eq_one gHat γ x
    have hgap : |gHat x (greedyPolicy gHat x) - gHat x a| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hb x (greedyPolicy gHat x), hb x a])
    calc
      hteigwWeight gHat γ x a * |gHat x (greedyPolicy gHat x) - gHat x a|
        ≤ 1 * (2 * M) := mul_le_mul hw1 hgap (abs_nonneg _) zero_le_one
      _ = 2 * M := one_mul _
  calc
    ∫ x, ∑ a : A, (hteigwKernel gHat hgHat.measurable γ hγ.le x).real {a} *
        (gHat x (greedyPolicy gHat x) - gHat x a) ∂(contextMarginal D)
      ≤ ∫ _x : X, ((Fintype.card A : ℝ) / γ) ∂(contextMarginal D) := by
        refine integral_mono hint (integrable_const _) fun x ↦ ?_
        simp_rw [hteigwKernel_real_singleton]
        exact sum_hteigwWeight_mul_gap_le gHat hγ x
    _ = (Fintype.card A : ℝ) / γ := by simp

/-- Inverse-CDF randomized-policy version of `hteigwKernel_estRegret_le` (`Lemma 3`) on arbitrary
measurable context spaces:
$\int_0^1 \mathrm{Reg}_{\hat{g}_m}(\pi_u)\, du \le \frac{K}{\gamma_m}$. -/
theorem integral_invCdfPolicy_instRegret_le {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gHat : X → A → ℝ} (hgHat : IsBoundedMeasurableModel gHat)
    {γ : ℝ} (hγ : 0 < γ) :
    ∫ u in Set.Ico (0 : ℝ) 1,
        instRegret D gHat (invCdfPolicy (hteigwKernel gHat hgHat.measurable γ hγ.le) u) ≤
      (Fintype.card A : ℝ) / γ := by
  let p := hteigwKernel gHat hgHat.measurable γ hγ.le
  have heq : (fun u : ℝ ↦ instRegret D gHat (invCdfPolicy p u)) =
      fun u ↦ ∫ x, (gHat x (greedyPolicy gHat x) - gHat x (invCdfPolicy p u x))
        ∂(contextMarginal D) :=
    funext fun u ↦ instRegret_def D gHat (invCdfPolicy p u)
  change ∫ u in Set.Ico (0 : ℝ) 1, instRegret D gHat (invCdfPolicy p u) ≤
    (Fintype.card A : ℝ) / γ
  rw [heq, ← integral_sum_kernel_eq_integral_invCdfPolicy (contextMarginal D) p
    (isBoundedMeasurableModel_greedyGap hgHat)]
  exact hteigwKernel_estRegret_le D hgHat hγ

/-- Finite-context randomized-policy version of `hteigwKernel_estRegret_le` (`Lemma 3`,
`lem:QmRegEst`):
$\sum_{\pi \in \Psi} Q_m(\pi)\,\mathrm{Reg}_{\hat{g}_m}(\pi) \le \frac{K}{\gamma_m}$. -/
theorem sum_policyProductProb_instRegret_le
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gHat : X → A → ℝ} (hgHat : IsBoundedMeasurableModel gHat)
    {γ : ℝ} (hγ : 0 < γ) :
    ∑ π : X → A,
        policyProductProb (hteigwKernel gHat hgHat.measurable γ hγ.le) π *
          instRegret D gHat π ≤
      (Fintype.card A : ℝ) / γ := by
  classical
  let p := hteigwKernel gHat hgHat.measurable γ hγ.le
  have heq : ∑ π : X → A, policyProductProb p π * instRegret D gHat π =
      ∫ x, ∑ a : A, (p x).real {a} * (gHat x (greedyPolicy gHat x) - gHat x a)
        ∂(contextMarginal D) := by
    have hint : ∀ π : X → A, Integrable (fun x ↦ policyProductProb p π *
        (gHat x (greedyPolicy gHat x) - gHat x (π x))) (contextMarginal D) := fun π ↦
      (integrable_eval_policy hgHat (measurable_greedyPolicy hgHat.measurable)
        (contextMarginal D)).sub
        (integrable_eval_policy hgHat (measurable_of_finite π) (contextMarginal D))
      |>.const_mul _
    simp_rw [instRegret_def, ← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun π _ ↦ hint π]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    calc
      ∑ π : X → A, policyProductProb p π * (gHat x (greedyPolicy gHat x) - gHat x (π x))
        = ∑ π : X → A, ∑ a : A, if π x = a then
            policyProductProb p π * (gHat x (greedyPolicy gHat x) - gHat x a) else 0 := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            simp
      _ = ∑ a : A, ∑ π : X → A, if π x = a then
            policyProductProb p π * (gHat x (greedyPolicy gHat x) - gHat x a) else 0 :=
            Finset.sum_comm
      _ = ∑ a : A, (p x).real {a} * (gHat x (greedyPolicy gHat x) - gHat x a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hite : ∀ π : X → A, (if π x = a then
                policyProductProb p π * (gHat x (greedyPolicy gHat x) - gHat x a) else 0) =
                (if π x = a then policyProductProb p π else 0) *
                  (gHat x (greedyPolicy gHat x) - gHat x a) := fun π ↦ by
              split_ifs <;> simp
            simp_rw [hite, ← Finset.sum_mul, sum_policyProductProb_ite_eq p x a]
  rw [heq]
  exact hteigwKernel_estRegret_le D hgHat hγ

/-- Integrability of the inverse propensity $x \mapsto 1 / p(\pi(x) \mid x)$ under an IGW
kernel for any bounded measurable model and measurable policy. -/
theorem integrable_inv_hteigwKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gHat : X → A → ℝ} (hgHat : IsBoundedMeasurableModel gHat)
    {γ : ℝ} (hγ : 0 ≤ γ) {π : X → A} (hπ : Measurable π) :
    Integrable (fun x ↦ 1 / (hteigwKernel gHat hgHat.measurable γ hγ x).real {π x})
      (contextMarginal D) := by
  classical
  have heq : (fun x ↦ 1 / (hteigwKernel gHat hgHat.measurable γ hγ x).real {π x}) =
      fun x ↦ ∑ a : A, if π x = a then 1 / hteigwWeight gHat γ x a else 0 := by
    ext x; simp
  have hmeas : Measurable (fun x ↦ 1 / (hteigwKernel gHat hgHat.measurable γ hγ x).real {π x}) := by
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ (measurableSet_singleton a))
        (measurable_const.div (measurable_hteigwWeight gHat hgHat.measurable γ a)) measurable_const
  obtain ⟨M, hb⟩ := hgHat.exists_bound
  refine Integrable.mono' (integrable_const ((Fintype.card A : ℝ) + γ * (2 * M)))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, hteigwKernel_real_singleton,
    abs_of_nonneg (one_div_nonneg.mpr (hteigwWeight_nonneg gHat hγ x (π x)))]
  have hinv := inv_hteigwWeight_le gHat hγ x (π x)
  have hgap : gHat x (greedyPolicy gHat x) - gHat x (π x) ≤ 2 * M := by
    have h1 := le_abs_self (gHat x (greedyPolicy gHat x) - gHat x (π x))
    have h2 : |gHat x (greedyPolicy gHat x) - gHat x (π x)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hb x (greedyPolicy gHat x), hb x (π x)])
    linarith
  nlinarith

/-- Decisional divergence bound (`Lemma 4`, `lem:InverseProbBound`): for an IGW kernel $p_m$
induced by a bounded measurable model $\hat{g}_m$ and $\gamma_m \ge 0$, and any measurable policy
$\pi$,
$V(p_m, \pi) \le K + \gamma_m\,\mathrm{Reg}_{\hat{g}_m}(\pi)$. -/
theorem decisionalDivergence_hteigwKernel_le {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gHat : X → A → ℝ} (hgHat : IsBoundedMeasurableModel gHat)
    {γ : ℝ} (hγ : 0 ≤ γ) {π : X → A} (hπ : Measurable π) :
    decisionalDivergence D (hteigwKernel gHat hgHat.measurable γ hγ) π ≤
      (Fintype.card A : ℝ) + γ * instRegret D gHat π := by
  rw [decisionalDivergence_def, instRegret_def]
  have hint_lhs := integrable_inv_hteigwKernel D hgHat hγ hπ
  have hint_gap : Integrable (fun x ↦ gHat x (greedyPolicy gHat x) - gHat x (π x))
      (contextMarginal D) :=
    (integrable_eval_policy hgHat (measurable_greedyPolicy hgHat.measurable)
      (contextMarginal D)).sub
      (integrable_eval_policy hgHat hπ (contextMarginal D))
  have hint_rhs : Integrable (fun x ↦
      (Fintype.card A : ℝ) + γ * (gHat x (greedyPolicy gHat x) - gHat x (π x)))
      (contextMarginal D) :=
    (integrable_const _).add (hint_gap.const_mul γ)
  calc
    ∫ x, 1 / (hteigwKernel gHat hgHat.measurable γ hγ x).real {π x} ∂(contextMarginal D)
      ≤ ∫ x, ((Fintype.card A : ℝ) + γ * (gHat x (greedyPolicy gHat x) - gHat x (π x)))
          ∂(contextMarginal D) := by
        refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
        rw [hteigwKernel_real_singleton]
        exact inv_hteigwWeight_le gHat hγ x (π x)
    _ = (Fintype.card A : ℝ) + γ * ∫ x, (gHat x (greedyPolicy gHat x) - gHat x (π x))
          ∂(contextMarginal D) := by
        rw [integral_add (integrable_const _) (hint_gap.const_mul γ), integral_const_mul]
        simp

end PerEpochBounds

end Papers.arxiv_2203_16668
