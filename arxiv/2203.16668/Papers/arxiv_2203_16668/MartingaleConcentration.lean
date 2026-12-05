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

public import Papers.arxiv_2203_16668.PerEpochBounds
public import Papers.arxiv_2203_16668.TrajectoryProcess
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Moments.Azuma

/-!
# Conditional Regret Decomposition (`Lemma 2`) and Azuma–Hoeffding Concentration

This module formalizes the conditional regret decomposition (`Lemma 2`,
) and the Azuma–Hoeffding martingale-difference concentration
inequality (Appendix B.9) for the sequential HTEIGW contextual bandit process on the canonical
Ionescu-Tulcea trajectory probability measure `hteigwTrajMeasure` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.realizedRoundRegret`,
  `Papers.arxiv_2203_16668.realizedCumRegret`: realized single-round regret
  $r_t(\pi^*(x_t)) - r_t(a_t)$ and cumulative realized regret
  $\mathrm{Reg}_{\mathrm{CB}}(T) = \sum_{t=1}^T (r_t(\pi^*(x_t)) - r_t(a_t))$.
- `Papers.arxiv_2203_16668.roundCondRegretKernel`,
  `Papers.arxiv_2203_16668.trajCondRoundRegret`,
  `Papers.arxiv_2203_16668.trajCondCumRegret`: conditional expected single-round and cumulative
  regret $\sum_{t=1}^T \mathbb{E}[r_t(\pi^*(x_t)) - r_t(a_t) \mid \Gamma_{t-1}]$.
- `Papers.arxiv_2203_16668.integral_roundObsMeasure_regDiff`,
  `Papers.arxiv_2203_16668.condExp_realizedRoundRegret` (`Lemma 2`): almost sure identity
  between the `Filtration.piLE n` conditional expectation of `realizedRoundRegret` at round
  $n + 1$ and `trajCondRoundRegret` at round $n + 1$.
- `Papers.arxiv_2203_16668.prob_realizedCumRegret_le_condCumRegret_add_half`,
  `Papers.arxiv_2203_16668.prob_realizedCumRegret_le_condCumRegret_add` (Appendix B.9):
  Azuma–Hoeffding high-probability upper tail bound
  $\mathbb{P}\big(\mathrm{Reg}_{\mathrm{CB}}(T) \le \sum_{t=1}^T \mathbb{E}[\Delta_t \mid
  \Gamma_{t-1}] + \sqrt{8 T \log(2 / \delta)}\big) \ge 1 - \delta / 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Appendix B.6: `integral_roundObsMeasure_regDiff`,
  `condExp_realizedRoundRegret`.
- Appendix B.9 (Azuma–Hoeffding concentration step of `Theorem 1`):
  `prob_realizedCumRegret_le_condCumRegret_add_half`,
  `prob_realizedCumRegret_le_condCumRegret_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2203_16668

section MartingaleConcentration

/-! ### 1. Single-Round Realized vs. Conditional Regret -/

/-- Measurability of the single-round realized reward difference
$z \mapsto r(\pi^*(x)) - r(a)$ on `RoundObs X A`. -/
@[fun_prop]
theorem measurable_regDiff_obs {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    Measurable (fun z : RoundObs X A ↦
      (z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)) := by
  classical
  have h1 : Measurable (fun z : RoundObs X A ↦ (z.1.2 (optimalPolicy D z.1.1) : ℝ)) := by
    have heq : (fun z : RoundObs X A ↦ (z.1.2 (optimalPolicy D z.1.1) : ℝ)) =
        fun z ↦ ∑ a : A, if optimalPolicy D z.1.1 = a then (z.1.2 a : ℝ) else 0 := by
      ext z; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
      (((measurable_optimalPolicy D).comp (measurable_fst.comp measurable_fst))
        (measurableSet_singleton a))
      (measurable_subtype_coe.comp ((measurable_pi_apply a).comp
        (measurable_snd.comp measurable_fst))) measurable_const
  have h2 : Measurable (fun z : RoundObs X A ↦ (z.1.2 z.2 : ℝ)) := by
    have heq : (fun z : RoundObs X A ↦ (z.1.2 z.2 : ℝ)) =
        fun z ↦ ∑ a : A, if z.2 = a then (z.1.2 a : ℝ) else 0 := by
      ext z; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
      (measurable_snd (measurableSet_singleton a))
      (measurable_subtype_coe.comp ((measurable_pi_apply a).comp
        (measurable_snd.comp measurable_fst))) measurable_const
  exact h1.sub h2

/-- Pointwise bound $|r(\pi(x)) - r(a)| \le 1$ on `RoundObs X A`. -/
theorem abs_regDiff_obs_le_one {X A : Type*} (π : X → A) (z : RoundObs X A) :
    |(z.1.2 (π z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [unitInterval.nonneg (z.1.2 (π z.1.1)),
    unitInterval.le_one (z.1.2 (π z.1.1)),
    unitInterval.nonneg (z.1.2 z.2), unitInterval.le_one (z.1.2 z.2)]

/-- Expected single-round reward difference under an action kernel `p : Kernel X A`:
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p(a \mid x)
(f^*(x, \pi^*(x)) - f^*(x, a))\big]$. -/
def roundCondRegretKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) : ℝ :=
  ∫ x, ∑ a : A, (p x).real {a} *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
    ∂(contextMarginal D)

/-- Definitional unfolding of `roundCondRegretKernel`. -/
theorem roundCondRegretKernel_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) :
    roundCondRegretKernel D p =
      ∫ x, ∑ a : A, (p x).real {a} *
          (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
        ∂(contextMarginal D) := by rfl

/-- `roundCondRegretKernel D p` lies in $[0, 1]$ for every Markov kernel `p`. -/
theorem roundCondRegretKernel_mem_Icc {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    roundCondRegretKernel D p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [roundCondRegretKernel_def]
  have hnonneg : ∀ x : X, 0 ≤ ∑ a : A, (p x).real {a} *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) := fun x ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg
      (sub_nonneg.mpr (le_condMeanReward_optimalPolicy D x a))
  have hle_one : ∀ x : X, ∑ a : A, (p x).real {a} *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) ≤ 1 := by
    intro x
    have hgap_le : ∀ a : A,
        condMeanReward D x (optimalPolicy D x) - condMeanReward D x a ≤ 1 := fun a ↦ by
      linarith [condMeanReward_nonneg D x a, condMeanReward_le_one D x (optimalPolicy D x)]
    have hsum_prob : ∑ a : A, (p x).real {a} = 1 := by
      have h1 : ∑ a : A, (p x) {a} = 1 := by
        rw [← measure_biUnion_finset
          (fun a _ b _ hab ↦ Set.disjoint_singleton.2 hab)
          (fun a _ ↦ measurableSet_singleton a)]
        have huniv : (⋃ a ∈ (Finset.univ : Finset A), ({a} : Set A)) = Set.univ := by
          ext a; simp
        rw [huniv, measure_univ]
      have hne : ∀ a ∈ (Finset.univ : Finset A), (p x) {a} ≠ ⊤ :=
        fun a _ ↦ measure_ne_top (p x) {a}
      simp only [Measure.real]
      rw [← ENNReal.toReal_sum hne, h1, ENNReal.toReal_one]
    calc
      ∑ a : A, (p x).real {a} *
          (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)
        ≤ ∑ a : A, (p x).real {a} * 1 :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hgap_le a) measureReal_nonneg
      _ = 1 := by simp [hsum_prob]
  have hmeas : Measurable (fun x : X ↦ ∑ a : A, (p x).real {a} *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)) :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      ((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
        ((isBoundedMeasurableModel_optimalGap D).measurable a)
  have hint : Integrable (fun x : X ↦ ∑ a : A, (p x).real {a} *
      (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a)) (contextMarginal D) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
    exact hle_one x
  refine ⟨integral_nonneg hnonneg, ?_⟩
  calc
    ∫ x, ∑ a : A, (p x).real {a} *
        (condMeanReward D x (optimalPolicy D x) - condMeanReward D x a) ∂(contextMarginal D)
      ≤ ∫ _, (1 : ℝ) ∂(contextMarginal D) :=
        integral_mono hint (integrable_const 1) hle_one
    _ = 1 := by simp

private lemma integrable_of_bound_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (M : ℝ)
    (hb : ∀ ω, |f ω| ≤ M) : Integrable f μ := by
  refine Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hb ω

/-- Expected single-round reward difference $r(\pi^*(x)) - r(a)$ under `roundObsMeasure D p`
equals `roundCondRegretKernel D p`. -/
theorem integral_roundObsMeasure_regDiff {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    ∫ z : RoundObs X A, ((z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ))
        ∂(roundObsMeasure D p) =
      roundCondRegretKernel D p := by
  classical
  rw [roundCondRegretKernel_def]
  have hint : Integrable (fun z : RoundObs X A ↦
      (z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)) (roundObsMeasure D p) :=
    integrable_of_bound_prob (roundObsMeasure D p) (measurable_regDiff_obs D) 1
      (abs_regDiff_obs_le_one (optimalPolicy D))
  rw [integral_roundObsMeasure D p hint]
  have hint_D : Integrable (fun xr : X × (A → unitInterval) ↦
      ∑ a : A, (p xr.1).real {a} * ((xr.2 (optimalPolicy D xr.1) : ℝ) - (xr.2 a : ℝ))) D := by
    refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hmeas_a : Measurable (fun xr : X × (A → unitInterval) ↦
        (p xr.1).real {a} * ((xr.2 (optimalPolicy D xr.1) : ℝ) - (xr.2 a : ℝ))) := by
      have h1 : Measurable (fun xr : X × (A → unitInterval) ↦
          (xr.2 (optimalPolicy D xr.1) : ℝ)) := by
        have heq : (fun xr : X × (A → unitInterval) ↦ (xr.2 (optimalPolicy D xr.1) : ℝ)) =
            fun xr ↦ ∑ a' : A, if optimalPolicy D xr.1 = a' then (xr.2 a' : ℝ) else 0 := by
          ext xr; simp
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun a' _ ↦ Measurable.ite
          (((measurable_optimalPolicy D).comp measurable_fst) (measurableSet_singleton a'))
          (measurable_subtype_coe.comp ((measurable_pi_apply a').comp measurable_snd))
          measurable_const
      exact (((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp
        measurable_fst).mul (h1.sub (measurable_subtype_coe.comp
          ((measurable_pi_apply a).comp measurable_snd)))
    refine integrable_of_bound_prob D hmeas_a 1 fun xr ↦ ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul (by simp : (p xr.1).real {a} ≤ 1)
      (abs_regDiff_obs_le_one (optimalPolicy D) (xr, a))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [contextMarginal_eq_fst, ← Measure.integral_condKernel hint_D]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hint_ck : ∀ a : A, Integrable (fun r : A → unitInterval ↦
      (p x).real {a} * ((r (optimalPolicy D x) : ℝ) - (r a : ℝ))) (D.condKernel x) := by
    intro a
    have hcont : Continuous (fun r : A → unitInterval ↦
        (p x).real {a} * ((r (optimalPolicy D x) : ℝ) - (r a : ℝ))) :=
      continuous_const.mul ((continuous_subtype_val.comp
        (continuous_apply (optimalPolicy D x))).sub (continuous_subtype_val.comp
        (continuous_apply a)))
    refine integrable_of_bound_prob (D.condKernel x) hcont.measurable 1 fun r ↦ ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul (by simp : (p x).real {a} ≤ 1)
      (abs_regDiff_obs_le_one (optimalPolicy D) ((x, r), a))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_ck a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hr_int : ∀ a' : A, Integrable (fun r : A → unitInterval ↦ (r a' : ℝ))
      (D.condKernel x) := fun a' ↦ by
    refine integrable_of_bound_prob (D.condKernel x)
      (continuous_subtype_val.comp (continuous_apply a')).measurable 1 fun r ↦ ?_
    rw [abs_of_nonneg (unitInterval.nonneg (r a'))]
    exact unitInterval.le_one (r a')
  rw [integral_sub (hr_int (optimalPolicy D x)) (hr_int a), condMeanReward_def, condMeanReward_def]

/-! ### 2. Trajectory Realized Regret, Conditional Regret, and `Lemma 2` -/

/-- Realized single-round regret at round $t$ along trajectory $\omega$: $0$ at $t = 0$, and
$r_t(\pi^*(x_t)) - r_t(a_t)$ for $t \ge 1$. -/
def realizedRoundRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (ω : Π k : ℕ, TrajState X A k) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let z : RoundObs X A := ω (n + 1)
    (z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)

/-- `realizedRoundRegret` at step `0` is `0`. -/
@[simp]
theorem realizedRoundRegret_zero {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (ω : Π k : ℕ, TrajState X A k) :
    realizedRoundRegret D ω 0 = 0 := by rfl

/-- `realizedRoundRegret` at round `n + 1` evaluates
$r_{n+1}(\pi^*(x_{n+1})) - r_{n+1}(a_{n+1})$. -/
@[simp]
theorem realizedRoundRegret_succ {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (ω : Π k : ℕ, TrajState X A k) (n : ℕ) :
    realizedRoundRegret D ω (n + 1) =
      ((ω (n + 1)).1.2 (optimalPolicy D (ω (n + 1)).1.1) : ℝ) -
        ((ω (n + 1)).1.2 (ω (n + 1)).2 : ℝ) := by rfl

/-- Realized cumulative regret $\mathrm{Reg}_{\mathrm{CB}}(T) = \sum_{t=1}^T
(r_t(\pi^*(x_t)) - r_t(a_t))$ over horizon $T$. -/
def realizedCumRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (T : ℕ) (ω : Π k : ℕ, TrajState X A k) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, realizedRoundRegret D ω t

/-- Definitional unfolding of `realizedCumRegret`. -/
theorem realizedCumRegret_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (T : ℕ) (ω : Π k : ℕ, TrajState X A k) :
    realizedCumRegret D T ω = ∑ t ∈ Finset.Icc 1 T, realizedRoundRegret D ω t := by rfl

/-- Conditional expected single-round regret at round $t$ given $\Gamma_{t-1}$ along trajectory
$\omega$: $0$ at $t = 0$, and `roundCondRegretKernel D (trajActiveKernel ... (frestrictLe n ω))`
at round $t = n + 1$. -/
def trajCondRoundRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    roundCondRegretKernel D
      (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf (frestrictLe n ω))

/-- `trajCondRoundRegret` at step `0` is `0`. -/
@[simp]
theorem trajCondRoundRegret_zero {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) :
    trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω 0 = 0 := by rfl

/-- `trajCondRoundRegret` at round `n + 1` evaluates `roundCondRegretKernel` at
`trajActiveKernel`. -/
@[simp]
theorem trajCondRoundRegret_succ {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) (n : ℕ) :
    trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (n + 1) =
      roundCondRegretKernel D
        (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf (frestrictLe n ω)) := by
  rfl

/-- Cumulative conditional expected regret
$\sum_{t=1}^T \mathbb{E}[r_t(\pi^*(x_t)) - r_t(a_t) \mid \Gamma_{t-1}]$ over horizon $T$. -/
def trajCondCumRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (T : ℕ) (ω : Π k : ℕ, TrajState X A k) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t

/-- Definitional unfolding of `trajCondCumRegret`. -/
theorem trajCondCumRegret_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (T : ℕ) (ω : Π k : ℕ, TrajState X A k) :
    trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω =
      ∑ t ∈ Finset.Icc 1 T,
        trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t := by rfl

/-- Measurability of the prefix-indexed conditional expected regret
`h ↦ roundCondRegretKernel D (trajActiveKernel ... h)`. -/
theorem measurable_roundCondRegretKernel_trajActiveKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    Measurable (fun h : Π k : Iic n, TrajState X A k ↦
      roundCondRegretKernel D
        (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h)) := by
  let jointFn : (Π k : Iic n, TrajState X A k) × X → ℝ := fun q ↦
    ∑ a : A, hteigwParamWeight
        (histActiveModel τ hτ0 hτ oracle safetyCheck)
        (fun h ↦ igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
        q a *
      (condMeanReward D q.2 (optimalPolicy D q.2) - condMeanReward D q.2 a)
  have hjoint_meas : Measurable jointFn := by
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    have hw := measurable_hteigwParamWeight
      (histActiveModel τ hτ0 hτ oracle safetyCheck)
      (measurable_histActiveModel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas n)
      (fun h ↦ igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
      (Measurable.of_discrete.comp (measurable_histActiveEpoch τ hτ safetyCheck hSafetyMeas n))
      a
    exact hw.mul (((isBoundedMeasurableModel_optimalGap D).measurable a).comp measurable_snd)
  have heq : (fun h : Π k : Iic n, TrajState X A k ↦
      roundCondRegretKernel D
        (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h)) =
      fun h ↦ ∫ x, jointFn (h, x) ∂(contextMarginal D) := by
    ext h
    rw [roundCondRegretKernel_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [jointFn]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trajActiveKernel_def, hteigwKernel_real_singleton, hteigwParamWeight_def]
  rw [heq]
  exact (hjoint_meas.stronglyMeasurable.integral_prod_right).measurable

/-- `trajMeasure` collapses to a single `Kernel.traj κ 0` fiber at the unique initial prefix. -/
theorem hteigwTrajMeasure_eq_traj_zero {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) :
    hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf =
      let u₀ : TrajState X A 0 := PUnit.unit
      Kernel.traj
        (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf)
        0 ((MeasurableEquiv.piUnique fun i : Iic 0 ↦ TrajState X A i).symm u₀) := by
  let u₀ : TrajState X A 0 := PUnit.unit
  let e : TrajState X A 0 ≃ᵐ Π i : Iic 0, TrajState X A i :=
    (MeasurableEquiv.piUnique fun i : Iic 0 ↦ TrajState X A i).symm
  let κ := hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  have hdirac_map :
      (@Measure.dirac (TrajState X A 0) (instMeasurableSpaceTrajState 0) u₀).map e =
        Measure.dirac (e u₀) :=
    @Measure.map_dirac' (TrajState X A 0) (Π i : Iic 0, TrajState X A i)
      (instMeasurableSpaceTrajState 0) _ e e.measurable u₀
  rw [hteigwTrajMeasure_def]
  change (Kernel.traj κ 0) ∘ₘ
      ((@Measure.dirac (TrajState X A 0) (instMeasurableSpaceTrajState 0) u₀).map e) =
    Kernel.traj κ 0 (e u₀)
  rw [hdirac_map, Measure.dirac_bind (Kernel.measurable _)]

/-- Conditional regret identity (`Lemma 2`, ):
for every round $n + 1 \ge 1$, the conditional expectation of the realized round-$(n+1)$ regret
$r_{n+1}(\pi^*(x_{n+1})) - r_{n+1}(a_{n+1})$ given the prefix filtration `Filtration.piLE n`
equals `trajCondRoundRegret ... (n + 1)` almost surely under `hteigwTrajMeasure`. -/
theorem condExp_realizedRoundRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    (hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf)[
        fun ω ↦ realizedRoundRegret D ω (n + 1) | Filtration.piLE n]
      =ᵐ[hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf]
    fun ω ↦ trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (n + 1) := by
  let κ := hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  let u₀ : TrajState X A 0 := PUnit.unit
  let x₀ : Π i : Iic 0, TrajState X A i :=
    (MeasurableEquiv.piUnique fun i : Iic 0 ↦ TrajState X A i).symm u₀
  let regObs : RoundObs X A → ℝ := fun z ↦
    (z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)
  have hregObs_meas : Measurable regObs := measurable_regDiff_obs D
  let f : (Π k : ℕ, TrajState X A k) → ℝ := fun ω ↦ realizedRoundRegret D ω (n + 1)
  have hf_meas : Measurable f := hregObs_meas.comp (measurable_pi_apply (n + 1))
  have hf_int : Integrable f (Kernel.traj κ 0 x₀) :=
    integrable_of_bound_prob (Kernel.traj κ 0 x₀) hf_meas 1
      (fun ω ↦ abs_regDiff_obs_le_one (optimalPolicy D) (ω (n + 1)))
  rw [hteigwTrajMeasure_eq_traj_zero]
  filter_upwards [Kernel.condExp_traj (Nat.zero_le n) hf_int] with ω hω
  rw [hω]
  let h := frestrictLe n ω
  have hmap_step : (Kernel.traj κ n h).map (fun y ↦ y (n + 1)) = κ n h := by
    rw [← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self]
  have hint_step : ∫ y, f y ∂(Kernel.traj κ n h) = ∫ z : RoundObs X A, regObs z ∂(κ n h) := by
    have h1 := integral_map (μ := Kernel.traj κ n h) (measurable_pi_apply (n + 1)).aemeasurable
      (f := regObs)
    rw [hmap_step] at h1
    have hint_κ : Integrable regObs (κ n h) :=
      integrable_of_bound_prob (κ n h) hregObs_meas 1 (abs_regDiff_obs_le_one (optimalPolicy D))
    exact (h1 hint_κ.aestronglyMeasurable).symm
  let ν : Measure (RoundObs X A) := κ n h
  have hκ_eq : ν =
      roundObsMeasure D (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h) :=
    hteigwStepKernel_apply_eq D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n h
  have hint_ν : ∫ z : RoundObs X A, regObs z ∂(κ n h) = ∫ z : RoundObs X A, regObs z ∂ν := rfl
  rw [hint_step, hint_ν, hκ_eq]
  exact (integral_roundObsMeasure_regDiff D
    (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h)).trans
    (trajCondRoundRegret_succ D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω n).symm

/-! ### 3. Azuma–Hoeffding Concentration Bound (Appendix B.9) -/

/-- Complement Azuma–Hoeffding tail probability bound: for any horizon $T \in \mathbb{N}$ and
$\delta \in (0, 2]$, the outer measure under `hteigwTrajMeasure` on which cumulative realized regret
exceeds cumulative conditional expected regret plus $\sqrt{8 T \log(2 / \delta)}$ is at most
$\delta / 2$. -/
theorem prob_compl_realizedCumRegret_le_half {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (T : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) :
    hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        {ω | realizedCumRegret D T ω ≤
          trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω +
            Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ))}ᶜ ≤
      ENNReal.ofReal (δ / 2) := by
  let P := hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  let ε : ℝ := Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ))
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le)
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  by_cases hT : T = 0
  · subst hT
    have hcompl_emp :
        {ω : Π k : ℕ, TrajState X A k | realizedCumRegret D 0 ω ≤
          trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf 0 ω + ε}ᶜ = ∅ := by
      ext ω
      simp [realizedCumRegret_def, trajCondCumRegret_def, hε_nonneg]
    rw [hcompl_emp, measure_empty]
    exact bot_le
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    let Y : ℕ → (Π k : ℕ, TrajState X A k) → ℝ
      | 0 => fun _ ↦ 0
      | i + 1 => fun ω ↦
          realizedRoundRegret D ω (i + 1) -
            trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)
    have hY_adapted : StronglyAdapted (Filtration.piLE (X := TrajState X A)) Y := by
      rw [stronglyAdapted_iff_adapted]
      intro k
      cases k with
      | zero => exact measurable_const
      | succ i =>
        rw [Filtration.piLE_eq_comap_frestrictLe (i + 1)]
        have h1 : Measurable[MeasurableSpace.pi.comap (frestrictLe (i + 1))]
            (fun ω : Π r : ℕ, TrajState X A r ↦ realizedRoundRegret D ω (i + 1)) := by
          let idx : Iic (i + 1) := ⟨i + 1, mem_Iic.2 le_rfl⟩
          let fPrefix : (Π r : Iic (i + 1), TrajState X A r) → ℝ := fun h ↦
            let z : RoundObs X A := h idx
            (z.1.2 (optimalPolicy D z.1.1) : ℝ) - (z.1.2 z.2 : ℝ)
          have hfP : Measurable fPrefix :=
            (measurable_regDiff_obs D).comp (measurable_pi_apply idx)
          exact hfP.comp (comap_measurable (frestrictLe (i + 1)))
        have h2 : Measurable[MeasurableSpace.pi.comap (frestrictLe (i + 1))]
            (fun ω : Π r : ℕ, TrajState X A r ↦
              trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)) := by
          let gPrefix : (Π r : Iic (i + 1), TrajState X A r) → ℝ := fun h ↦
            roundCondRegretKernel D
              (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf
                (frestrictLe₂ i.le_succ h))
          have hgP : Measurable gPrefix :=
            (measurable_roundCondRegretKernel_trajActiveKernel D τ hτ0 hτ oracle hOracleMeas
              safetyCheck hSafetyMeas ξ δConf i).comp (measurable_frestrictLe₂ i.le_succ)
          have heq : (fun ω : Π r : ℕ, TrajState X A r ↦
              trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)) =
              gPrefix ∘ frestrictLe (i + 1) := by
            ext ω
            dsimp only [gPrefix, Function.comp_apply]
            rw [trajCondRoundRegret_succ]
            have hfre : frestrictLe₂ i.le_succ (frestrictLe (i + 1) ω) = frestrictLe i ω := by
              rw [← Function.comp_apply (f := frestrictLe₂ i.le_succ),
                frestrictLe₂_comp_frestrictLe]
            rw [hfre]
          rw [heq]
          exact hgP.comp (comap_measurable (frestrictLe (i + 1)))
        exact h1.sub h2
    let b : ℕ → ℝ≥0
      | 0 => 0
      | _ + 1 => 2
    have hY_bound : ∀ k < T + 1, ∀ᵐ ω ∂P, |Y k ω| ≤ (b k : ℝ) := by
      intro k _
      refine Eventually.of_forall fun ω ↦ ?_
      cases k with
      | zero => simp [Y, b]
      | succ i =>
        dsimp only [Y, b]
        have h1 : |realizedRoundRegret D ω (i + 1)| ≤ 1 := by
          rw [realizedRoundRegret_succ]
          exact abs_regDiff_obs_le_one (optimalPolicy D) (ω (i + 1))
        have h2_mem := roundCondRegretKernel_mem_Icc D
          (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf (frestrictLe i ω))
        have h2 : |trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω
            (i + 1)| ≤ 1 := by
          rw [trajCondRoundRegret_succ, abs_le]
          exact ⟨by linarith [h2_mem.1], h2_mem.2⟩
        calc
          |realizedRoundRegret D ω (i + 1) -
              trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)|
            ≤ |realizedRoundRegret D ω (i + 1)| +
                |trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = ((2 : ℝ≥0) : ℝ) := by norm_num
    have hmean0 : ∫ ω, Y 0 ω ∂P = 0 := by simp [Y]
    have hmean : ∀ i < (T + 1) - 1,
        P[Y (i + 1) | Filtration.piLE i] =ᵐ[P] 0 := by
      intro i _
      let f1 : (Π r : ℕ, TrajState X A r) → ℝ := fun ω ↦ realizedRoundRegret D ω (i + 1)
      let f2 : (Π r : ℕ, TrajState X A r) → ℝ := fun ω ↦
        trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω (i + 1)
      have hf1_int : Integrable f1 P :=
        integrable_of_bound_prob P
          ((measurable_regDiff_obs D).comp (measurable_pi_apply (i + 1))) 1
          (fun ω ↦ by
            dsimp only [f1]
            rw [realizedRoundRegret_succ]
            exact abs_regDiff_obs_le_one (optimalPolicy D) (ω (i + 1)))
      have hf2_meas_pi : Measurable[Filtration.piLE i] f2 := by
        rw [Filtration.piLE_eq_comap_frestrictLe i]
        exact (measurable_roundCondRegretKernel_trajActiveKernel D τ hτ0 hτ oracle hOracleMeas
          safetyCheck hSafetyMeas ξ δConf i).comp (comap_measurable (frestrictLe i))
      have hf2_meas : Measurable f2 := hf2_meas_pi.mono (Filtration.piLE.le i) le_rfl
      have hf2_int : Integrable f2 P := by
        refine integrable_of_bound_prob P hf2_meas 1 fun ω ↦ ?_
        have hm := roundCondRegretKernel_mem_Icc D
          (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf (frestrictLe i ω))
        dsimp only [f2]
        rw [trajCondRoundRegret_succ, abs_le]
        exact ⟨by linarith [hm.1], hm.2⟩
      have hcond1 : P[f1 | Filtration.piLE i] =ᵐ[P] f2 :=
        condExp_realizedRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf i
      have hcond2 : P[f2 | Filtration.piLE i] = f2 :=
        condExp_of_stronglyMeasurable (Filtration.piLE.le i) hf2_meas_pi.stronglyMeasurable hf2_int
      have hsub := condExp_sub hf1_int hf2_int (Filtration.piLE i)
      filter_upwards [hsub, hcond1] with ω hω_sub hω_1
      change P[f1 - f2 | Filtration.piLE i] ω = 0
      rw [hω_sub, Pi.sub_apply, hω_1, hcond2, sub_self]
    have hsum_eq : ∀ ω : Π k : ℕ, TrajState X A k,
        ∑ k ∈ Finset.range (T + 1), Y k ω =
          realizedCumRegret D T ω -
            trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω := by
      intro ω
      rw [Finset.sum_range_succ']
      simp only [Y, add_zero]
      have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨ht1, htT⟩
          exact ⟨t - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [realizedCumRegret_def, trajCondCumRegret_def, hIcc, Finset.sum_map, Finset.sum_map,
        ← Finset.sum_sub_distrib]
      rfl
    have hsum_b : ∑ k ∈ Finset.range (T + 1), (b k : ℝ) ^ 2 = 4 * (T : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [b, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, NNReal.coe_ofNat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    by_cases hδ2 : δ = 2
    · subst hδ2
      calc
        P {ω | realizedCumRegret D T ω ≤
            trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω + ε}ᶜ
          ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal ((2 : ℝ) / 2) := by norm_num
    · have hδ_lt_two : δ < 2 := lt_of_le_of_ne hδ_le hδ2
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos ((one_lt_div hδ_pos).mpr hδ_lt_two)
      have hazuma :=
        TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
          (μ := P) hY_adapted (T + 1) hY_bound hmean0 hmean hε_nonneg
      have hexp_eq : Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range (T + 1), (b k : ℝ) ^ 2)) =
          δ / 2 := by
        rw [hsum_b]
        have hsq : ε ^ 2 = 8 * (T : ℝ) * Real.log (2 / δ) :=
          Real.sq_sqrt (by positivity)
        have hdiv : -(8 * (T : ℝ) * Real.log (2 / δ)) / (2 * (4 * (T : ℝ))) =
            -Real.log (2 / δ) := by
          have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
          field_simp [hT_ne]
          ring
        rw [hsq, hdiv, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [hexp_eq] at hazuma
      let tailSet : Set (Π k : ℕ, TrajState X A k) :=
        {ω | ε ≤ ∑ k ∈ Finset.range (T + 1), Y k ω}
      have hP_tail_le : P tailSet ≤ ENNReal.ofReal (δ / 2) := by
        have hne : P tailSet ≠ ⊤ := measure_ne_top P tailSet
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal hazuma
      let goodSet : Set (Π k : ℕ, TrajState X A k) :=
        {ω | realizedCumRegret D T ω ≤
          trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω + ε}
      have hcompl_sub : goodSetᶜ ⊆ tailSet := by
        intro ω hω
        simp only [goodSet, tailSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        rw [hsum_eq ω]
        linarith
      exact (measure_mono hcompl_sub).trans hP_tail_le

/-- Tight Azuma–Hoeffding concentration bound for cumulative realized regret against cumulative
conditional expected regret:
for any horizon $T \in \mathbb{N}$ and $\delta \in (0, 2]$, with probability at least
$1 - \delta / 2$ under `hteigwTrajMeasure`,
$\mathrm{Reg}_{\mathrm{CB}}(T) \le \sum_{t=1}^T \mathbb{E}[\Delta_t \mid \Gamma_{t-1}] +
\sqrt{8 T \log(2 / \delta)}$. -/
theorem prob_realizedCumRegret_le_condCumRegret_add_half {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (T : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) :
    1 - ENNReal.ofReal (δ / 2) ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        {ω | realizedCumRegret D T ω ≤
          trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω +
            Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ))} := by
  let P := hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
  let goodSet : Set (Π k : ℕ, TrajState X A k) :=
    {ω | realizedCumRegret D T ω ≤
      trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω +
        Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ))}
  have hcompl_le := prob_compl_realizedCumRegret_le_half D τ hτ0 hτ oracle hOracleMeas
    safetyCheck hSafetyMeas ξ δConf T hδ_pos hδ_le
  have huniv_le : (1 : ℝ≥0∞) ≤ P goodSet + P goodSetᶜ := by
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (goodSet ∪ goodSetᶜ) := by rw [Set.union_compl_self]
      _ ≤ P goodSet + P goodSetᶜ := measure_union_le goodSet goodSetᶜ
  exact tsub_le_iff_right.mpr (huniv_le.trans (add_le_add_right hcompl_le (P goodSet)))

/-- Azuma–Hoeffding concentration bound for cumulative realized regret with $1 - \delta$
confidence lower bound. -/
theorem prob_realizedCumRegret_le_condCumRegret_add {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (T : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2) :
    1 - ENNReal.ofReal δ ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        {ω | realizedCumRegret D T ω ≤
          trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω +
            Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ))} := by
  have hle : 1 - ENNReal.ofReal δ ≤ 1 - ENNReal.ofReal (δ / 2) :=
    tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by linarith)) 1
  exact hle.trans (prob_realizedCumRegret_le_condCumRegret_add_half D τ hτ0 hτ oracle hOracleMeas
    safetyCheck hSafetyMeas ξ δConf T hδ_pos hδ_le)

end MartingaleConcentration

end Papers.arxiv_2203_16668
