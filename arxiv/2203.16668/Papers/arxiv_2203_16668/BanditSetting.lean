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

public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Integral
import Mathlib.Topology.MetricSpace.Polish

/-!
# Contextual Bandit Setting, Reward Disintegration, and Induced Data Distribution

This module formalizes the stochastic contextual bandit problem setup, conditional mean rewards
via regular conditional probability disintegration, canonical deterministic greedy/optimal policies,
treatment-effect/confounder decompositions, and the observable context-action-reward data
distribution induced by an action-selection Markov kernel under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.contextMarginal`, `Papers.arxiv_2203_16668.condMeanReward`,
  `Papers.arxiv_2203_16668.condMeanReward_mem_Icc`,
  `Papers.arxiv_2203_16668.measurable_condMeanReward`: marginal context distribution and
  conditional mean reward function $f^*(x, a) = \mathbb{E}[r(a) \mid x] \in [0, 1]$.
- `Papers.arxiv_2203_16668.argmaxAction`, `Papers.arxiv_2203_16668.greedyPolicy`,
  `Papers.arxiv_2203_16668.optimalAction`, `Papers.arxiv_2203_16668.optimalPolicy`:
  canonical tie-breaking $\arg\max$ action selector and optimal policy $\pi^*$.
- `Papers.arxiv_2203_16668.IsTreatmentEffectDecomp`,
  `Papers.arxiv_2203_16668.treatmentEffect_sub_eq`,
  `Papers.arxiv_2203_16668.optimalPolicy_eq_of_isTreatmentEffectDecomp`: reward decomposition
  $f^*(x, a) = g^*(x, a) + h^*(x)$, preservation of reward differences, and invariance of $\pi^*$.
- `Papers.arxiv_2203_16668.inducedDataDist`,
  `Papers.arxiv_2203_16668.map_fst_inducedDataDist`,
  `Papers.arxiv_2203_16668.integral_inducedDataDist`,
  `Papers.arxiv_2203_16668.integral_inducedDataDist_fst_snd`,
  `Papers.arxiv_2203_16668.integral_inducedDataDist_sub_condMeanReward_mul`: observable
  context-action-reward distribution $D(p)$, disintegration calculus, and residual orthogonality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`), Section 2:
- `contextMarginal`, `condMeanReward`, `argmaxAction`, `greedyPolicy`, `optimalAction`,
  `optimalPolicy`, `IsTreatmentEffectDecomp`, `treatmentEffect_sub_eq`,
  `optimalPolicy_eq_of_isTreatmentEffectDecomp`, and `inducedDataDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2203_16668

/-! ### 1. Context Marginal, Conditional Mean Reward, and Treatment Effect Decomposition -/

section RewardAndDecomposition

/-- The marginal distribution $D_{\mathcal{X}}$ of contexts under the joint context-reward
distribution $D$. -/
def contextMarginal {X : Type*} [MeasurableSpace X] {A : Type*}
    (D : Measure (X × (A → unitInterval))) : Measure X :=
  D.map Prod.fst

/-- Definitional unfolding of `contextMarginal`. -/
theorem contextMarginal_def {X : Type*} [MeasurableSpace X] {A : Type*}
    (D : Measure (X × (A → unitInterval))) :
    contextMarginal D = D.map Prod.fst := by rfl

/-- `contextMarginal D` coincides with `D.fst`. -/
theorem contextMarginal_eq_fst {X : Type*} [MeasurableSpace X] {A : Type*}
    (D : Measure (X × (A → unitInterval))) :
    contextMarginal D = D.fst := by rfl

/-- `contextMarginal D` is a probability measure whenever `D` is a probability measure. -/
instance instIsProbabilityMeasureContextMarginal {X : Type*} [MeasurableSpace X] {A : Type*}
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (contextMarginal D) := by
  rw [contextMarginal_def]
  infer_instance

/-- The true conditional mean reward $f^*(x, a) = \mathbb{E}[r(a) \mid x]$ under $D$, defined via
the regular conditional probability kernel `D.condKernel`. -/
def condMeanReward {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) : ℝ :=
  ∫ r, (r a : ℝ) ∂(D.condKernel x)

/-- Definitional unfolding of `condMeanReward`. -/
theorem condMeanReward_def {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) :
    condMeanReward D x a = ∫ r, (r a : ℝ) ∂(D.condKernel x) := by rfl

/-- For each action $a$, the conditional mean reward $x \mapsto f^*(x, a)$ is measurable. -/
@[fun_prop]
theorem measurable_condMeanReward {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (a : A) : Measurable (fun x ↦ condMeanReward D x a) := by
  have hcont : Continuous (fun r : A → unitInterval ↦ (r a : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply a)
  simpa only [condMeanReward_def] using hcont.stronglyMeasurable.integral_kernel.measurable

/-- The conditional mean reward $f^*(x, a)$ lies in $[0, 1]$ for all $(x, a)$. -/
theorem condMeanReward_mem_Icc {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) : condMeanReward D x a ∈ Set.Icc (0 : ℝ) 1 := by
  have hcont : Continuous (fun r : A → unitInterval ↦ (r a : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply a)
  have hint : Integrable (fun r : A → unitInterval ↦ (r a : ℝ)) (D.condKernel x) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      hcont.stronglyMeasurable.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg (r a))]
    exact unitInterval.le_one (r a)
  rw [condMeanReward_def]
  refine ⟨integral_nonneg fun r ↦ unitInterval.nonneg (r a), ?_⟩
  calc
    ∫ r, (r a : ℝ) ∂(D.condKernel x)
      ≤ ∫ _ : A → unitInterval, (1 : ℝ) ∂(D.condKernel x) :=
        integral_mono hint (integrable_const 1) fun r ↦ unitInterval.le_one (r a)
    _ = 1 := by simp

/-- The conditional mean reward $f^*(x, a)$ is nonnegative. -/
theorem condMeanReward_nonneg {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) : 0 ≤ condMeanReward D x a :=
  (condMeanReward_mem_Icc D x a).1

/-- The conditional mean reward $f^*(x, a)$ is at most $1$. -/
theorem condMeanReward_le_one {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) : condMeanReward D x a ≤ 1 :=
  (condMeanReward_mem_Icc D x a).2

/-- Every real-valued function on a finite nonempty type attains its maximum. -/
theorem exists_max_action {A : Type*} [Finite A] [Nonempty A] (f : A → ℝ) :
    {a : A | ∀ a' : A, f a' ≤ f a}.Nonempty := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, fun a' ↦ ha a' (Finset.mem_univ a')⟩

/-- Finset of canonical indices `Fin (Fintype.card A)` attaining the maximum of `f`. -/
def argmaxFinSet {A : Type*} [Fintype A] (f : A → ℝ) :
    Finset (Fin (Fintype.card A)) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ a' : A, f a' ≤ f ((Fintype.equivFin A).symm i)

/-- `argmaxFinSet f` is nonempty whenever `A` is finite and nonempty. -/
theorem argmaxFinSet_nonempty {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (argmaxFinSet f).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := exists_max_action f
  exact ⟨Fintype.equivFin A a,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [argmaxFinSet] using ha⟩⟩

/-- Deterministic tie-breaking maximizer $\arg\max_{a \in \mathcal{A}} f(a)$ over a finite
nonempty action space. -/
def argmaxAction {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) : A :=
  (Fintype.equivFin A).symm ((argmaxFinSet f).min' (argmaxFinSet_nonempty f))

/-- Definitional unfolding of `argmaxAction`. -/
theorem argmaxAction_def {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    argmaxAction f =
      (Fintype.equivFin A).symm ((argmaxFinSet f).min' (argmaxFinSet_nonempty f)) := by rfl

/-- `argmaxAction f` attains the maximum of `f` over all actions. -/
theorem le_argmaxAction {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    f a ≤ f (argmaxAction f) := by
  classical
  rw [argmaxAction_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (argmaxFinSet_nonempty f))).2 a

/-- Shifting a payoff vector by an action-independent constant preserves `argmaxAction`. -/
theorem argmaxAction_add_const {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ) :
    argmaxAction (fun a ↦ f a + c) = argmaxAction f := by
  classical
  have hset : argmaxFinSet (fun a ↦ f a + c) = argmaxFinSet f := by
    ext i; simp [argmaxFinSet]
  simp only [argmaxAction_def]
  refine congrArg (Fintype.equivFin A).symm
    (le_antisymm (Finset.min'_le _ _ (by rw [hset]; exact Finset.min'_mem _ _))
      (Finset.min'_le _ _ (by rw [← hset]; exact Finset.min'_mem _ _)))

/-- Characterization of `argmaxAction f = a` via optimality and tie-breaking minimality. -/
theorem argmaxAction_eq_iff {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    argmaxAction f = a ↔
      (∀ a' : A, f a' ≤ f a) ∧
        ∀ j < Fintype.equivFin A a, ¬ ∀ a' : A, f a' ≤ f ((Fintype.equivFin A).symm j) := by
  classical
  let e := Fintype.equivFin A
  rw [argmaxAction_def, e.symm_apply_eq]
  constructor
  · intro hmin
    have hmem := (Finset.mem_filter.mp (hmin ▸ Finset.min'_mem _ (argmaxFinSet_nonempty f))).2
    refine ⟨fun a' ↦ by simpa [e] using hmem a', fun j hj hopt ↦ ?_⟩
    have hjmem : j ∈ argmaxFinSet f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopt⟩
    have hle : e a ≤ j := hmin ▸ Finset.min'_le _ j hjmem
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hj hle)
  · rintro ⟨ha, hmin⟩
    have hamem : e a ∈ argmaxFinSet f :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a' ↦ by simpa [e] using ha a'⟩
    refine le_antisymm (Finset.min'_le _ _ hamem) ?_
    by_contra! hlt
    exact hmin _ hlt (Finset.mem_filter.mp (Finset.min'_mem _ (argmaxFinSet_nonempty f))).2

/-- The greedy policy $\pi_g(x) \coloneqq \arg\max_{a \in \mathcal{A}} g(x, a)$ induced by a model
$g : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$. -/
def greedyPolicy {X A : Type*} [Fintype A] [Nonempty A] (g : X → A → ℝ) (x : X) : A :=
  argmaxAction (g x)

/-- Definitional unfolding of `greedyPolicy`. -/
theorem greedyPolicy_def {X A : Type*} [Fintype A] [Nonempty A] (g : X → A → ℝ) :
    greedyPolicy g = fun x ↦ argmaxAction (g x) := by rfl

/-- Pointwise evaluation of `greedyPolicy`. -/
@[simp, grind =]
theorem greedyPolicy_apply {X A : Type*} [Fintype A] [Nonempty A] (g : X → A → ℝ) (x : X) :
    greedyPolicy g x = argmaxAction (g x) := by rfl

/-- `greedyPolicy g x` maximizes `g x` across all actions. -/
theorem le_greedyPolicy {X A : Type*} [Fintype A] [Nonempty A] (g : X → A → ℝ) (x : X) (a : A) :
    g x a ≤ g x (greedyPolicy g x) :=
  le_argmaxAction (g x) a

/-- An optimal action $\pi^*(x) \coloneqq \arg\max_{a \in \mathcal{A}} f^*(x, a)$ at context $x$
under the true conditional mean reward. -/
def optimalAction {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (x : X) : A :=
  argmaxAction (condMeanReward D x)

/-- Definitional unfolding of `optimalAction`. -/
theorem optimalAction_def {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (x : X) :
    optimalAction D x = argmaxAction (condMeanReward D x) := by rfl

/-- `optimalAction D x` maximizes the true conditional mean reward at context $x$. -/
theorem le_condMeanReward_optimalAction {X : Type*} [MeasurableSpace X] {A : Type*}
    [Fintype A] [Nonempty A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) :
    condMeanReward D x a ≤ condMeanReward D x (optimalAction D x) :=
  le_argmaxAction (condMeanReward D x) a

/-- The optimal policy $\pi^*(x) \coloneqq \arg\max_{a \in \mathcal{A}} f^*(x, a)$ maximizing the
true conditional mean reward. -/
def optimalPolicy {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] : X → A :=
  optimalAction D

/-- Definitional unfolding of `optimalPolicy`. -/
theorem optimalPolicy_def {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    optimalPolicy D = optimalAction D := by rfl

/-- Pointwise evaluation of `optimalPolicy`. -/
@[simp, grind =]
theorem optimalPolicy_apply {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (x : X) :
    optimalPolicy D x = optimalAction D x := by rfl

/-- `optimalPolicy D` maximizes the true conditional mean reward at every context. -/
theorem le_condMeanReward_optimalPolicy {X : Type*} [MeasurableSpace X] {A : Type*}
    [Fintype A] [Nonempty A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (x : X) (a : A) :
    condMeanReward D x a ≤ condMeanReward D x (optimalPolicy D x) :=
  le_condMeanReward_optimalAction D x a

/-- Predicate asserting that $f^*(x, a) = g^*(x, a) + h^*(x)$ for all $(x, a)$, where $g^*$ is a
true treatment effect model and $h^*$ is an action-independent confounder model. -/
def IsTreatmentEffectDecomp {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (gStar : X → A → ℝ) (hStar : X → ℝ) : Prop :=
  ∀ x a, condMeanReward D x a = gStar x a + hStar x

/-- Definitional unfolding of `IsTreatmentEffectDecomp`. -/
theorem isTreatmentEffectDecomp_def {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (gStar : X → A → ℝ) (hStar : X → ℝ) :
    IsTreatmentEffectDecomp D gStar hStar =
      (∀ x a, condMeanReward D x a = gStar x a + hStar x) := by rfl

/-- Characterization of `IsTreatmentEffectDecomp`. -/
@[simp, grind =]
theorem isTreatmentEffectDecomp_iff {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (gStar : X → A → ℝ) (hStar : X → ℝ) :
    IsTreatmentEffectDecomp D gStar hStar ↔
      ∀ x a, condMeanReward D x a = gStar x a + hStar x := Iff.rfl

/-- The trivial decomposition $f^*(x, a) = f^*(x, a) + 0$. -/
theorem isTreatmentEffectDecomp_self_zero {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    IsTreatmentEffectDecomp D (condMeanReward D) 0 := fun x a ↦ by simp

/-- Any true treatment effect model $g^*$ in a reward decomposition captures all pairwise
action reward differences: $g^*(x, a) - g^*(x, a') = f^*(x, a) - f^*(x, a')$. -/
theorem treatmentEffect_sub_eq {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    {D : Measure (X × (A → unitInterval))} [IsProbabilityMeasure D]
    {gStar : X → A → ℝ} {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar)
    (x : X) (a a' : A) :
    gStar x a - gStar x a' = condMeanReward D x a - condMeanReward D x a' := by
  rw [isTreatmentEffectDecomp_iff] at hDecomp
  rw [hDecomp x a, hDecomp x a']
  ring

/-- The optimal policy coincides with the greedy policy of any true treatment effect model
$g^*$: $\pi^*(x) = \arg\max_a g^*(x, a)$. -/
theorem optimalPolicy_eq_of_isTreatmentEffectDecomp {X : Type*} [MeasurableSpace X] {A : Type*}
    [Fintype A] [Nonempty A] {D : Measure (X × (A → unitInterval))} [IsProbabilityMeasure D]
    {gStar : X → A → ℝ} {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    optimalPolicy D = greedyPolicy gStar := by
  ext x
  rw [optimalPolicy_apply, optimalAction_def, greedyPolicy_apply]
  have hfun : condMeanReward D x = fun a ↦ gStar x a + hStar x :=
    funext ((isTreatmentEffectDecomp_iff D gStar hStar).mp hDecomp x)
  rw [hfun, argmaxAction_add_const]

/-- `optimalPolicy D x` maximizes $g^*(x, \cdot)$ for any true treatment effect model $g^*$. -/
theorem le_gStar_optimalPolicy_of_isTreatmentEffectDecomp {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] {D : Measure (X × (A → unitInterval))}
    [IsProbabilityMeasure D] {gStar : X → A → ℝ} {hStar : X → ℝ}
    (hDecomp : IsTreatmentEffectDecomp D gStar hStar) (x : X) (a : A) :
    gStar x a ≤ gStar x (optimalPolicy D x) := by
  rw [optimalPolicy_eq_of_isTreatmentEffectDecomp hDecomp]
  exact le_greedyPolicy gStar x a

end RewardAndDecomposition

/-! ### 2. Induced Observable Data Distribution and Disintegration -/

section InducedDataDist

private def inducedDataMap {X A : Type*} (q : (X × (A → unitInterval)) × A) :
    X × A × unitInterval :=
  (q.1.1, q.2, q.1.2 q.2)

private lemma measurable_inducedDataMap {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measurable (inducedDataMap (X := X) (A := A)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk ?_)
  intro s hs
  have hpre : (fun q : (X × (A → unitInterval)) × A ↦ q.1.2 q.2) ⁻¹' s =
      ⋃ a : A, ((fun q : (X × (A → unitInterval)) × A ↦ q.1.2 a) ⁻¹' s) ∩
        (Prod.snd ⁻¹' {a}) := by
    ext q
    simp
  rw [hpre]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.inter ?_ ?_
  · exact ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)) hs
  · exact measurable_snd (measurableSet_singleton a)

/-- The observable data-generating distribution $D(p)$ over $\mathcal{X} \times \mathcal{A}
\times [0, 1]$ induced by sampling $(x, r) \sim D$, sampling $a \sim p(\cdot \mid x)$, and
revealing $(x, a, r(a))$. -/
def inducedDataDist {X : Type*} [MeasurableSpace X] {A : Type*} [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) :
    Measure (X × A × unitInterval) :=
  (D ⊗ₘ (p.comap Prod.fst measurable_fst)).map
    (fun q : (X × (A → unitInterval)) × A ↦ (q.1.1, q.2, q.1.2 q.2))

/-- Definitional unfolding of `inducedDataDist`. -/
theorem inducedDataDist_def {X : Type*} [MeasurableSpace X] {A : Type*} [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) :
    inducedDataDist D p =
      (D ⊗ₘ (p.comap Prod.fst measurable_fst)).map
        (fun q : (X × (A → unitInterval)) × A ↦ (q.1.1, q.2, q.1.2 q.2)) := by rfl

/-- `inducedDataDist D p` is a probability measure when `D` is a probability measure and `p` is a
Markov kernel. -/
instance instIsProbabilityMeasureInducedDataDist {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    IsProbabilityMeasure (inducedDataDist D p) := by
  have := measurable_inducedDataMap (X := X) (A := A)
  rw [inducedDataDist_def]
  infer_instance

/-- The context marginal of `inducedDataDist D p` equals `contextMarginal D`. -/
theorem map_fst_inducedDataDist {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    (inducedDataDist D p).map Prod.fst = contextMarginal D := by
  rw [inducedDataDist_def]
  change ((D ⊗ₘ (p.comap Prod.fst measurable_fst)).map inducedDataMap).map Prod.fst =
    contextMarginal D
  rw [Measure.map_map measurable_fst measurable_inducedDataMap]
  have hcomp : Prod.fst ∘ (inducedDataMap (X := X) (A := A)) = Prod.fst ∘ Prod.fst := rfl
  have hfst : (D ⊗ₘ (p.comap Prod.fst measurable_fst)).map Prod.fst = D :=
    Measure.fst_compProd D (p.comap Prod.fst measurable_fst)
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, hfst]
  rfl

/-- `Prod.fst` is measure-preserving from `inducedDataDist D p` to `contextMarginal D`. -/
theorem measurePreserving_fst_inducedDataDist {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    MeasurePreserving Prod.fst (inducedDataDist D p) (contextMarginal D) :=
  ⟨measurable_fst, map_fst_inducedDataDist D p⟩

private lemma integrable_of_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] (g : α → ℝ) :
    Integrable g ν := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hg : g = fun x ↦ ∑ a : α, Set.indicator ({a} : Set α) (fun _ ↦ g a) x := by
    ext x
    simp
  rw [hg]
  refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
  rw [integrable_indicator_iff (measurableSet_singleton a)]
  exact integrableOn_const (hs := measure_ne_top ν {a})

private lemma integrable_of_bound_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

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

/-- Disintegration formula for integration against the induced observable data distribution
$D(p)$: integrating $f(x, a, r)$ over $D(p)$ equals integrating
$\sum_{a} p(a \mid x) \int r\, f(x, a, r(a))\, dD(\cdot \mid x)$ over $x \sim D_{\mathcal{X}}$. -/
theorem integral_inducedDataDist {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {f : X × A × unitInterval → ℝ} (hf : Integrable f (inducedDataDist D p)) :
    ∫ z, f z ∂(inducedDataDist D p) =
      ∫ x, ∑ a : A, (p x).real {a} * ∫ r, f (x, a, r a) ∂(D.condKernel x)
        ∂(contextMarginal D) := by
  let μ₀ : Measure ((X × (A → unitInterval)) × A) := D ⊗ₘ (p.comap Prod.fst measurable_fst)
  have hmap : inducedDataDist D p = μ₀.map inducedDataMap := rfl
  have hf_map : Integrable (f ∘ inducedDataMap) μ₀ :=
    (integrable_map_measure hf.1 measurable_inducedDataMap.aemeasurable).mp (hmap ▸ hf)
  have h_norm_int : Integrable (fun xr : X × (A → unitInterval) ↦
      ∑ a : A, (p xr.1).real {a} * ‖f (xr.1, a, xr.2 a)‖) D := by
    have hcomp := ((Measure.integrable_compProd_iff hf_map.1).mp hf_map).2
    refine hcomp.congr (Filter.Eventually.of_forall fun xr ↦ ?_)
    change ∫ a, ‖f (xr.1, a, xr.2 a)‖ ∂((p.comap Prod.fst measurable_fst) xr) = _
    rw [Kernel.comap_apply, integral_fintype (integrable_of_fintype (p xr.1) _)]
    simp [smul_eq_mul]
  have hga_int : ∀ a : A, Integrable
      (fun xr : X × (A → unitInterval) ↦ (p xr.1).real {a} * f (xr.1, a, xr.2 a)) D := by
    intro a
    let E : Set (X × (A → unitInterval)) := {xr | (p xr.1) {a} ≠ 0}
    have hE : MeasurableSet E :=
      ((p.measurable_coe (measurableSet_singleton a))
        (measurableSet_singleton 0)).compl.preimage measurable_fst
    let ψ : X × (A → unitInterval) → X × A × unitInterval := fun xr ↦ (xr.1, a, xr.2 a)
    have hψ : Measurable ψ :=
      measurable_fst.prodMk (measurable_const.prodMk ((measurable_pi_apply a).comp measurable_snd))
    have hac : (D.restrict E).map ψ ≪ inducedDataDist D p := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
      rw [Measure.map_apply hψ hs, Measure.restrict_apply (hψ hs)]
      rw [hmap, Measure.map_apply measurable_inducedDataMap hs,
        Measure.compProd_apply (measurable_inducedDataMap hs),
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_inducedDataMap hs))]
        at hs0
      refine measure_mono_null (fun xr hxr ↦ ?_) (ae_iff.mp hs0)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E, ψ] at hxr ⊢
      intro hzero; apply hxr.2
      refine measure_mono_null (fun a' ha' ↦ ?_) hzero
      rw [Set.mem_singleton_iff] at ha'; subst ha'; exact hxr.1
    have hae_E : AEStronglyMeasurable
        (fun xr : X × (A → unitInterval) ↦ (p xr.1).real {a} * f (xr.1, a, xr.2 a))
        (D.restrict E) :=
      (((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp
        measurable_fst).aestronglyMeasurable.mul ((hf.1.mono_ac hac).comp_measurable hψ)
    have hae_Ec : AEStronglyMeasurable
        (fun xr : X × (A → unitInterval) ↦ (p xr.1).real {a} * f (xr.1, a, xr.2 a))
        (D.restrict Eᶜ) :=
      aestronglyMeasurable_zero.congr (ae_restrict_of_forall_mem hE.compl fun xr hxr ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, E] at hxr
        simp [Measure.real, hxr])
    have hae : AEStronglyMeasurable
        (fun xr : X × (A → unitInterval) ↦ (p xr.1).real {a} * f (xr.1, a, xr.2 a)) D := by
      rw [← Measure.restrict_add_restrict_compl (μ := D) hE]; exact hae_E.add_measure hae_Ec
    refine Integrable.mono' h_norm_int hae (Filter.Eventually.of_forall fun xr ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact Finset.single_le_sum
      (fun a' _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg (f (xr.1, a', xr.2 a'))))
      (Finset.mem_univ a)
  calc
    ∫ z, f z ∂(inducedDataDist D p)
      = ∫ q, f (inducedDataMap q) ∂μ₀ := integral_map measurable_inducedDataMap.aemeasurable hf.1
    _ = ∫ xr, ∫ a, f (xr.1, a, xr.2 a) ∂(p xr.1) ∂D := by
        change ∫ q, (f ∘ inducedDataMap) q ∂(D ⊗ₘ (p.comap Prod.fst measurable_fst)) = _
        rw [Measure.integral_compProd hf_map]; simp_rw [Kernel.comap_apply]; rfl
    _ = ∫ xr, ∑ a : A, (p xr.1).real {a} * f (xr.1, a, xr.2 a) ∂D :=
        integral_congr_ae (Filter.Eventually.of_forall fun xr ↦ by
          dsimp only; rw [integral_fintype (integrable_of_fintype (p xr.1) _)]; simp [smul_eq_mul])
    _ = ∑ a : A, ∫ xr, (p xr.1).real {a} * f (xr.1, a, xr.2 a) ∂D :=
        integral_finsetSum Finset.univ fun a _ ↦ hga_int a
    _ = ∑ a : A, ∫ x, (p x).real {a} * ∫ r, f (x, a, r a) ∂(D.condKernel x)
          ∂(contextMarginal D) := Finset.sum_congr rfl fun a _ ↦ by
        rw [contextMarginal_eq_fst, ← Measure.integral_condKernel (hga_int a)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [integral_const_mul])
    _ = ∫ x, ∑ a : A, (p x).real {a} * ∫ r, f (x, a, r a) ∂(D.condKernel x)
          ∂(contextMarginal D) := by
        rw [contextMarginal_eq_fst]; symm
        refine integral_finsetSum Finset.univ fun a _ ↦ ?_
        have hint_x : Integrable (fun x ↦ ∫ r, (p x).real {a} * f (x, a, r a) ∂(D.condKernel x))
            D.fst :=
          ⟨(hga_int a).1.integral_condKernel, by
            simpa [hasFiniteIntegral_iff_eNorm] using ((hga_int a).norm_integral_condKernel).2⟩
        exact hint_x.congr (Filter.Eventually.of_forall fun x ↦ integral_const_mul _ _)

/-- Disintegration formula for functions depending only on context and action. -/
theorem integral_inducedDataDist_fst_snd {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {g : X → A → ℝ}
    (hg : Integrable (fun z : X × A × unitInterval ↦ g z.1 z.2.1) (inducedDataDist D p)) :
    ∫ z, g z.1 z.2.1 ∂(inducedDataDist D p) =
      ∫ x, ∑ a : A, (p x).real {a} * g x a ∂(contextMarginal D) := by
  rw [integral_inducedDataDist D p hg]
  simp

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

/-- Orthogonality of the realized reward residual $r(a) - f^*(x, a)$ against any integrable
context-action function under $D(p)$:
$\mathbb{E}_{(x, a, r) \sim D(p)}\big[(r - f^*(x, a))\,\varphi(x, a)\big] = 0$. -/
theorem integral_inducedDataDist_sub_condMeanReward_mul {X : Type*} [MeasurableSpace X]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {φ : X → A → ℝ}
    (hφ : Integrable (fun z : X × A × unitInterval ↦ φ z.1 z.2.1) (inducedDataDist D p)) :
    ∫ z, ((z.2.2 : ℝ) - condMeanReward D z.1 z.2.1) * φ z.1 z.2.1
      ∂(inducedDataDist D p) = 0 := by
  have : Fintype A := Fintype.ofFinite A
  rw [integral_inducedDataDist D p (integrable_reward_sub_condMeanReward_mul D p hφ)]
  have hinner : ∀ x a,
      ∫ r, ((r a : ℝ) - condMeanReward D x a) * φ x a ∂(D.condKernel x) = 0 := by
    intro x a
    rw [integral_mul_const]
    have hint_r : Integrable (fun r : A → unitInterval ↦ (r a : ℝ)) (D.condKernel x) := by
      have hcont : Continuous (fun r : A → unitInterval ↦ (r a : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply a)
      refine integrable_of_bound_of_measurable (D.condKernel x) hcont.measurable 1 fun r ↦ ?_
      rw [abs_of_nonneg (unitInterval.nonneg (r a))]
      exact unitInterval.le_one (r a)
    rw [integral_sub hint_r (integrable_const _)]
    simp [condMeanReward_def]
  simp [hinner]

end InducedDataDist

end Papers.arxiv_2203_16668
