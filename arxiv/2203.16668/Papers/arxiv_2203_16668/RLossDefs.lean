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

public import Papers.arxiv_2203_16668.BanditSetting

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Locally Centered Treatment Effects, $R$-Loss Risk, Misspecification, and Oracle Rate

This module formalizes Robinson's local centering transformation (`centeredModel`), treatment effect
model classes (`IsBoundedMeasurableModel`, `IsUnitModel`), multi-treatment $R$-loss population risk
(`rLossRisk`), empirical risk (`empRLossRisk`), excess risk (`rLossExcessRisk`,
`rLossExcessRiskCanonical`), misspecification error (`rLossMisspecification`,
`sqLossMisspecification`), and empirical $R$-loss risk (`empRLossRisk`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.centeredModel`, `Papers.arxiv_2203_16668.sum_measureReal_singleton`,
  `Papers.arxiv_2203_16668.sum_mul_centeredModel`,
  `Papers.arxiv_2203_16668.centeredModel_add_const`,
  `Papers.arxiv_2203_16668.centeredModel_const`,
  `Papers.arxiv_2203_16668.abs_centeredModel_le`: Robinson's local centering transformation and
  its algebraic and boundedness properties.
- `Papers.arxiv_2203_16668.IsBoundedMeasurableModel`, `Papers.arxiv_2203_16668.IsUnitModel`:
  measurable bounded and $[0, 1]$-valued treatment effect model classes.
- `Papers.arxiv_2203_16668.condRealizedReward`, `Papers.arxiv_2203_16668.rLossRisk`,
  `Papers.arxiv_2203_16668.rLossMinRisk`, `Papers.arxiv_2203_16668.rLossExcessRisk`,
  `Papers.arxiv_2203_16668.rLossExcessRiskCanonical`, `Papers.arxiv_2203_16668.empRLossRisk`:
  multi-treatment $R$-loss risk, empirical $R$-loss risk, and excess risk.
- `Papers.arxiv_2203_16668.rLossMisspecification`, `Papers.arxiv_2203_16668.sqLossRisk`,
  `Papers.arxiv_2203_16668.sqLossMisspecification`: $R$-loss and squared-error average
  misspecification errors.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Section 3.1 (, Eqs. (1)–(3)): `rLossRisk`, `rLossMinRisk`,
  `rLossExcessRisk`, `rLossMisspecification`.
- Section 3.3 (, Eq. (6)): `empRLossRisk`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2203_16668

/-! ### 1. Locally Centered Treatment Effect Models -/

section CenteredModel

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]

/-- Robinson's local centering transformation
$\langle e_a - p(x), g(x, \cdot) \rangle = g(x, a) - \sum_{a' \in \mathcal{A}}
p(a' \mid x) g(x, a')$. -/
def centeredModel (p : Kernel X A) (g : X → A → ℝ) (x : X) (a : A) : ℝ :=
  g x a - ∑ a' : A, (p x).real {a'} * g x a'

/-- Definitional unfolding of `centeredModel`. -/
theorem centeredModel_def (p : Kernel X A) (g : X → A → ℝ) (x : X) (a : A) :
    centeredModel p g x a = g x a - ∑ a' : A, (p x).real {a'} * g x a' := by rfl

/-- Pointwise evaluation of `centeredModel`. -/
@[simp, grind =]
theorem centeredModel_apply (p : Kernel X A) (g : X → A → ℝ) (x : X) (a : A) :
    centeredModel p g x a = g x a - ∑ a' : A, (p x).real {a'} * g x a' := by rfl

private lemma integrable_of_fintype_action {α : Type*} [Finite α] [MeasurableSpace α]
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

/-- The action probabilities under a Markov kernel sum to $1$ at every context. -/
theorem sum_measureReal_singleton (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (x : X) :
    ∑ a : A, (p x).real {a} = 1 := by
  have h := (integral_fintype (integrable_of_fintype_action (p x) (fun _ ↦ (1 : ℝ)))).symm
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  exact h

/-- Conditional expectation of a locally centered model under $a \sim p(\cdot \mid x)$ is zero:
$\sum_{a \in \mathcal{A}} p(a \mid x) \langle e_a - p(x), g(x, \cdot) \rangle = 0$. -/
theorem sum_mul_centeredModel (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (g : X → A → ℝ) (x : X) :
    ∑ a : A, (p x).real {a} * centeredModel p g x a = 0 := by
  simp_rw [centeredModel_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_measureReal_singleton p x, one_mul, sub_self]

/-- Adding an action-independent function $h(x)$ leaves `centeredModel` unchanged. -/
theorem centeredModel_add_const (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (g : X → A → ℝ) (h : X → ℝ) (x : X) (a : A) :
    centeredModel p (fun x' a' ↦ g x' a' + h x') x a = centeredModel p g x a := by
  simp_rw [centeredModel_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_measureReal_singleton p x, one_mul]
  ring

/-- Local centering of an action-independent function is identically zero. -/
theorem centeredModel_const (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (h : X → ℝ) (x : X) (a : A) :
    centeredModel p (fun x' _ ↦ h x') x a = 0 := by
  simp_rw [centeredModel_apply, ← Finset.sum_mul, sum_measureReal_singleton p x,
    one_mul, sub_self]

/-- Additivity of `centeredModel` in the model argument. -/
theorem centeredModel_add (p : Kernel X A) (g₁ g₂ : X → A → ℝ) (x : X) (a : A) :
    centeredModel p (g₁ + g₂) x a = centeredModel p g₁ x a + centeredModel p g₂ x a := by
  simp_rw [centeredModel_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Negation of `centeredModel` in the model argument. -/
theorem centeredModel_neg (p : Kernel X A) (g : X → A → ℝ) (x : X) (a : A) :
    centeredModel p (-g) x a = -centeredModel p g x a := by
  simp_rw [centeredModel_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Linearity of `centeredModel` under subtraction of models. -/
theorem centeredModel_sub (p : Kernel X A) (g₁ g₂ : X → A → ℝ) (x : X) (a : A) :
    centeredModel p (g₁ - g₂) x a = centeredModel p g₁ x a - centeredModel p g₂ x a := by
  simp_rw [centeredModel_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Pointwise bound on $| \langle e_a - p(x), g(x, \cdot) \rangle |$ when $|g(x, a')| \le M$ for all
$a' \in \mathcal{A}$. -/
theorem abs_centeredModel_le (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (g : X → A → ℝ) (x : X) (a : A) {M : ℝ}
    (hg : ∀ a', |g x a'| ≤ M) :
    |centeredModel p g x a| ≤ 2 * M := by
  calc
    |centeredModel p g x a|
      = |g x a - ∑ a' : A, (p x).real {a'} * g x a'| := by rw [centeredModel_apply]
    _ ≤ |g x a| + |∑ a' : A, (p x).real {a'} * g x a'| := abs_sub _ _
    _ ≤ M + ∑ a' : A, |(p x).real {a'} * g x a'| :=
      add_le_add (hg a) (Finset.abs_sum_le_sum_abs _ _)
    _ = M + ∑ a' : A, (p x).real {a'} * |g x a'| := by
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    _ ≤ M + ∑ a' : A, (p x).real {a'} * M :=
      add_le_add le_rfl (Finset.sum_le_sum fun a' _ ↦
        mul_le_mul_of_nonneg_left (hg a') measureReal_nonneg)
    _ = M + (∑ a' : A, (p x).real {a'}) * M := by rw [Finset.sum_mul]
    _ = 2 * M := by rw [sum_measureReal_singleton p x, one_mul, two_mul]

/-- Sharp bound $| \langle e_a - p(x), g(x, \cdot) \rangle | \le 1$ when $g(x, a') \in [0, 1]$ for
all $a' \in \mathcal{A}$. -/
theorem abs_centeredModel_le_one_of_mem_Icc (p : Kernel X A) [IsMarkovKernel p]
    [MeasurableSingletonClass A] (g : X → A → ℝ) (x : X) (a : A)
    (hg : ∀ a', g x a' ∈ Set.Icc (0 : ℝ) 1) :
    |centeredModel p g x a| ≤ 1 := by
  rw [centeredModel_apply, abs_le]
  have hsum_nonneg : 0 ≤ ∑ a' : A, (p x).real {a'} * g x a' :=
    Finset.sum_nonneg fun a' _ ↦ mul_nonneg measureReal_nonneg (hg a').1
  have hsum_le : ∑ a' : A, (p x).real {a'} * g x a' ≤ 1 := by
    calc
      ∑ a' : A, (p x).real {a'} * g x a'
        ≤ ∑ a' : A, (p x).real {a'} * 1 :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hg a').2 measureReal_nonneg
      _ = 1 := by simp [sum_measureReal_singleton p x]
  constructor <;> linarith [(hg a).1, (hg a).2]

end CenteredModel

/-! ### 2. Model Classes, Multi-Treatment R-Loss Risk, Excess Risk, and Misspecification -/

section RLossDefinitions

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

/-- Predicate asserting that $g : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$ is coordinatewise
measurable in $x$ and uniformly bounded. -/
def IsBoundedMeasurableModel {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) : Prop :=
  (∀ a, Measurable (fun x ↦ g x a)) ∧ ∃ M : ℝ, ∀ x a, |g x a| ≤ M

/-- Definitional unfolding of `IsBoundedMeasurableModel`. -/
theorem isBoundedMeasurableModel_def {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) :
    IsBoundedMeasurableModel g =
      ((∀ a, Measurable (fun x ↦ g x a)) ∧ ∃ M : ℝ, ∀ x a, |g x a| ≤ M) := by rfl

/-- Characterization of `IsBoundedMeasurableModel`. -/
@[simp, grind =]
theorem isBoundedMeasurableModel_iff {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) :
    IsBoundedMeasurableModel g ↔
      (∀ a, Measurable (fun x ↦ g x a)) ∧ ∃ M : ℝ, ∀ x a, |g x a| ≤ M := Iff.rfl

/-- Predicate asserting that $g : \mathcal{X} \times \mathcal{A} \to [0, 1]$ is coordinatewise
measurable in $x$ and takes values in $[0, 1]$. -/
def IsUnitModel {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) : Prop :=
  (∀ a, Measurable (fun x ↦ g x a)) ∧ ∀ x a, g x a ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsUnitModel`. -/
theorem isUnitModel_def {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) :
    IsUnitModel g =
      ((∀ a, Measurable (fun x ↦ g x a)) ∧ ∀ x a, g x a ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Characterization of `IsUnitModel`. -/
@[simp, grind =]
theorem isUnitModel_iff {X : Type*} [MeasurableSpace X] {A : Type*} (g : X → A → ℝ) :
    IsUnitModel g ↔
      (∀ a, Measurable (fun x ↦ g x a)) ∧ ∀ x a, g x a ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Coordinatewise measurability of a bounded measurable model. -/
theorem IsBoundedMeasurableModel.measurable {X : Type*} [MeasurableSpace X] {A : Type*}
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    ∀ a, Measurable (fun x ↦ g x a) := hg.1

/-- Uniform bound existence for a bounded measurable model. -/
theorem IsBoundedMeasurableModel.exists_bound {X : Type*} [MeasurableSpace X] {A : Type*}
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    ∃ M : ℝ, ∀ x a, |g x a| ≤ M := hg.2

/-- Coordinatewise measurability of a unit model. -/
theorem IsUnitModel.measurable {X : Type*} [MeasurableSpace X] {A : Type*}
    {g : X → A → ℝ} (hg : IsUnitModel g) :
    ∀ a, Measurable (fun x ↦ g x a) := hg.1

/-- Unit-interval membership for a unit model. -/
theorem IsUnitModel.mem_Icc {X : Type*} [MeasurableSpace X] {A : Type*}
    {g : X → A → ℝ} (hg : IsUnitModel g) (x : X) (a : A) :
    g x a ∈ Set.Icc (0 : ℝ) 1 := hg.2 x a

/-- Every unit model is a bounded measurable model with bound $1$. -/
theorem IsUnitModel.isBoundedMeasurableModel {X : Type*} [MeasurableSpace X] {A : Type*}
    {g : X → A → ℝ} (hg : IsUnitModel g) :
    IsBoundedMeasurableModel g := by
  refine ⟨hg.1, 1, fun x a ↦ ?_⟩
  rw [abs_le]
  exact ⟨by linarith [(hg.2 x a).1], (hg.2 x a).2⟩

/-- The zero model is bounded and measurable. -/
theorem isBoundedMeasurableModel_zero {X : Type*} [MeasurableSpace X] {A : Type*} :
    IsBoundedMeasurableModel (0 : X → A → ℝ) :=
  ⟨fun _ ↦ measurable_const, 0, fun _ _ ↦ by simp⟩

/-- Bounded measurable models are closed under addition. -/
theorem IsBoundedMeasurableModel.add {X : Type*} [MeasurableSpace X] {A : Type*}
    {g₁ g₂ : X → A → ℝ} (hg₁ : IsBoundedMeasurableModel g₁) (hg₂ : IsBoundedMeasurableModel g₂) :
    IsBoundedMeasurableModel (g₁ + g₂) := by
  obtain ⟨hm₁, M₁, hb₁⟩ := hg₁
  obtain ⟨hm₂, M₂, hb₂⟩ := hg₂
  refine ⟨fun a ↦ (hm₁ a).add (hm₂ a), M₁ + M₂, fun x a ↦ ?_⟩
  exact (abs_add_le (g₁ x a) (g₂ x a)).trans (add_le_add (hb₁ x a) (hb₂ x a))

/-- Bounded measurable models are closed under subtraction. -/
theorem IsBoundedMeasurableModel.sub {X : Type*} [MeasurableSpace X] {A : Type*}
    {g₁ g₂ : X → A → ℝ} (hg₁ : IsBoundedMeasurableModel g₁) (hg₂ : IsBoundedMeasurableModel g₂) :
    IsBoundedMeasurableModel (g₁ - g₂) := by
  obtain ⟨hm₁, M₁, hb₁⟩ := hg₁
  obtain ⟨hm₂, M₂, hb₂⟩ := hg₂
  refine ⟨fun a ↦ (hm₁ a).sub (hm₂ a), M₁ + M₂, fun x a ↦ ?_⟩
  exact (abs_sub (g₁ x a) (g₂ x a)).trans (add_le_add (hb₁ x a) (hb₂ x a))

/-- The true conditional mean reward $f^*$ is a unit model. -/
theorem isUnitModel_condMeanReward {X : Type*} [MeasurableSpace X] {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    IsUnitModel (condMeanReward D) :=
  ⟨measurable_condMeanReward D, condMeanReward_mem_Icc D⟩

/-- The true conditional mean reward $f^*$ is a bounded measurable model. -/
theorem isBoundedMeasurableModel_condMeanReward {X : Type*} [MeasurableSpace X] {A : Type*}
    [Countable A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    IsBoundedMeasurableModel (condMeanReward D) :=
  (isUnitModel_condMeanReward D).isBoundedMeasurableModel

/-- Coordinatewise measurability of `centeredModel p g` for a bounded measurable model `g`. -/
theorem IsBoundedMeasurableModel.measurable_centeredModel_apply {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) (p : Kernel X A) (a : A) :
    Measurable (fun x ↦ centeredModel p g x a) := by
  refine (hg.1 a).sub (Finset.measurable_sum Finset.univ fun a' _ ↦ ?_)
  exact ((p.measurable_coe (measurableSet_singleton a')).ennreal_toReal).mul (hg.1 a')

/-- Joint measurability of `fun z ↦ centeredModel p g z.1 z.2.1` on $X \times A \times [0, 1]$
for a bounded measurable model `g`. -/
theorem IsBoundedMeasurableModel.measurable_centeredModel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) (p : Kernel X A) :
    Measurable (fun z : X × A × unitInterval ↦ centeredModel p g z.1 z.2.1) :=
  measurable_eval_action (hg.measurable_centeredModel_apply p)

/-- Local centering preserves `IsBoundedMeasurableModel`. -/
theorem IsBoundedMeasurableModel.centeredModel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) (p : Kernel X A) [IsMarkovKernel p] :
    IsBoundedMeasurableModel (centeredModel p g) :=
  ⟨hg.measurable_centeredModel_apply p, 2 * hg.2.choose,
    fun x a ↦ abs_centeredModel_le p g x a (hg.2.choose_spec x)⟩

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]

/-- The conditional mean realized reward $\mu(x) \coloneqq \mathbb{E}_{a \sim p(\cdot \mid x)}
[f^*(x, a)] = \sum_{a \in \mathcal{A}} p(a \mid x) f^*(x, a)$. -/
def condRealizedReward (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (x : X) : ℝ :=
  ∑ a : A, (p x).real {a} * condMeanReward D x a

/-- Definitional unfolding of `condRealizedReward`. -/
theorem condRealizedReward_def (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (x : X) :
    condRealizedReward D p x = ∑ a : A, (p x).real {a} * condMeanReward D x a := by rfl

/-- Pointwise evaluation of `condRealizedReward`. -/
@[simp, grind =]
theorem condRealizedReward_apply (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (x : X) :
    condRealizedReward D p x = ∑ a : A, (p x).real {a} * condMeanReward D x a := by rfl

/-- Coordinatewise measurability of `condRealizedReward D p`. -/
@[fun_prop]
theorem measurable_condRealizedReward
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [MeasurableSingletonClass A] :
    Measurable (condRealizedReward D p) := by
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  exact ((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
    (measurable_condMeanReward D a)

/-- Pointwise bound $|\mu(x)| \le 1$ on `condRealizedReward`. -/
theorem abs_condRealizedReward_le_one
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] [MeasurableSingletonClass A] (x : X) :
    |condRealizedReward D p x| ≤ 1 := by
  rw [condRealizedReward_apply, abs_of_nonneg]
  · calc
      ∑ a : A, (p x).real {a} * condMeanReward D x a
        ≤ ∑ a : A, (p x).real {a} * 1 :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (condMeanReward_le_one D x a) measureReal_nonneg
      _ = 1 := by simp [sum_measureReal_singleton p x]
  · exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg measureReal_nonneg (condMeanReward_nonneg D x a)

/-- The multi-treatment $R$-loss risk
$\mathcal{R}_p(g) \coloneqq \mathbb{E}_{(x, a, r) \sim D(p)}\big[(r - \hat{\mu}(x) -
\langle e_a - p(x), g(x, \cdot) \rangle)^2\big]$
of a treatment effect model $g$ under kernel $p$ and nuisance estimate $\hat{\mu}$. -/
def rLossRisk (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) (g : X → A → ℝ) : ℝ :=
  ∫ z, ((z.2.2 : ℝ) - μhat z.1 - centeredModel p g z.1 z.2.1) ^ 2 ∂(inducedDataDist D p)

/-- Definitional unfolding of `rLossRisk`. -/
theorem rLossRisk_def (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) (g : X → A → ℝ) :
    rLossRisk D p μhat g =
      ∫ z, ((z.2.2 : ℝ) - μhat z.1 - centeredModel p g z.1 z.2.1) ^ 2
        ∂(inducedDataDist D p) := by rfl

/-- `rLossRisk` is always nonnegative. -/
theorem rLossRisk_nonneg (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) (g : X → A → ℝ) : 0 ≤ rLossRisk D p μhat g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Empirical multi-treatment $R$-loss risk over a finite dataset $\mathcal{D} = \{(x_t, a_t,
r_t)\}_{t=1}^n$ with fold-independent nuisance estimates $\hat{\mu}_t(x_t)$. -/
def empRLossRisk (p : Kernel X A) (n : ℕ) (μhat : Fin n → X → ℝ)
    (𝒟 : Fin n → X × A × unitInterval) (g : X → A → ℝ) : ℝ :=
  (∑ t : Fin n, (((𝒟 t).2.2 : ℝ) - μhat t (𝒟 t).1 -
    centeredModel p g (𝒟 t).1 (𝒟 t).2.1) ^ 2) / (n : ℝ)

/-- Definitional unfolding of `empRLossRisk`. -/
theorem empRLossRisk_def (p : Kernel X A) (n : ℕ) (μhat : Fin n → X → ℝ)
    (𝒟 : Fin n → X × A × unitInterval) (g : X → A → ℝ) :
    empRLossRisk p n μhat 𝒟 g =
      (∑ t : Fin n, (((𝒟 t).2.2 : ℝ) - μhat t (𝒟 t).1 -
        centeredModel p g (𝒟 t).1 (𝒟 t).2.1) ^ 2) / (n : ℝ) := by rfl

/-- `empRLossRisk` is always nonnegative. -/
theorem empRLossRisk_nonneg (p : Kernel X A) (n : ℕ) (μhat : Fin n → X → ℝ)
    (𝒟 : Fin n → X × A × unitInterval) (g : X → A → ℝ) :
    0 ≤ empRLossRisk p n μhat 𝒟 g :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- The minimum $R$-loss risk $\inf_{g'} \mathcal{R}_p(g')$ over bounded measurable models $g'$. -/
def rLossMinRisk (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (μhat : X → ℝ) : ℝ :=
  ⨅ g' : {g' : X → A → ℝ // IsBoundedMeasurableModel g'}, rLossRisk D p μhat g'.1

/-- Definitional unfolding of `rLossMinRisk`. -/
theorem rLossMinRisk_def (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (μhat : X → ℝ) :
    rLossMinRisk D p μhat =
      ⨅ g' : {g' : X → A → ℝ // IsBoundedMeasurableModel g'},
        rLossRisk D p μhat g'.1 := by rfl

/-- `rLossMinRisk` is always nonnegative. -/
theorem rLossMinRisk_nonneg (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) : 0 ≤ rLossMinRisk D p μhat := by
  have : Nonempty {g' : X → A → ℝ // IsBoundedMeasurableModel g'} :=
    ⟨⟨0, isBoundedMeasurableModel_zero⟩⟩
  exact le_ciInf fun g' ↦ rLossRisk_nonneg D p μhat g'.1

/-- The $R$-loss excess risk $\mathcal{E}_p(g) \coloneqq \mathcal{R}_p(g) -
\inf_{g'} \mathcal{R}_p(g')$ of a model $g$ under kernel $p$ and nuisance estimate $\hat{\mu}$. -/
def rLossExcessRisk (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) (g : X → A → ℝ) : ℝ :=
  rLossRisk D p μhat g - rLossMinRisk D p μhat

/-- Definitional unfolding of `rLossExcessRisk`. -/
theorem rLossExcessRisk_def (D : Measure (X × (A → unitInterval))) (p : Kernel X A)
    (μhat : X → ℝ) (g : X → A → ℝ) :
    rLossExcessRisk D p μhat g = rLossRisk D p μhat g - rLossMinRisk D p μhat := by rfl

/-- The canonical (nuisance-independent) $R$-loss excess risk
$\mathbb{E}_{(x, a, r) \sim D(p)}\big[\langle e_a - p(x),
g(x, \cdot) - f^*(x, \cdot) \rangle^2\big]$. -/
def rLossExcessRiskCanonical (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (g : X → A → ℝ) : ℝ :=
  ∫ z, (centeredModel p (g - condMeanReward D) z.1 z.2.1) ^ 2 ∂(inducedDataDist D p)

/-- Definitional unfolding of `rLossExcessRiskCanonical`. -/
theorem rLossExcessRiskCanonical_def (D : Measure (X × (A → unitInterval)))
    [IsProbabilityMeasure D] (p : Kernel X A) (g : X → A → ℝ) :
    rLossExcessRiskCanonical D p g =
      ∫ z, (centeredModel p (g - condMeanReward D) z.1 z.2.1) ^ 2
        ∂(inducedDataDist D p) := by rfl

/-- `rLossExcessRiskCanonical` is always nonnegative. -/
theorem rLossExcessRiskCanonical_nonneg (D : Measure (X × (A → unitInterval)))
    [IsProbabilityMeasure D] (p : Kernel X A) (g : X → A → ℝ) :
    0 ≤ rLossExcessRiskCanonical D p g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The canonical $R$-loss excess risk of the true conditional mean reward $f^*$ is zero. -/
@[simp]
theorem rLossExcessRiskCanonical_self (D : Measure (X × (A → unitInterval)))
    [IsProbabilityMeasure D] (p : Kernel X A) :
    rLossExcessRiskCanonical D p (condMeanReward D) = 0 := by
  simp [rLossExcessRiskCanonical_def]

private lemma iSup_subtype_iInf_eq_sSup {ι : Type*} (P : ι → Prop) {κ : Type*} (S : Set κ)
    (F : ι → κ → ℝ) :
    (⨆ i : {i : ι // P i}, ⨅ k : S, F i.1 k.1) =
      sSup {b : ℝ | ∃ i : ι, P i ∧ b = sInf {c : ℝ | ∃ k ∈ S, c = F i k}} := by
  refine congrArg sSup (Set.ext fun b ↦ ?_)
  simp only [Set.mem_range, Subtype.exists, Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hrange : Set.range (fun k : S ↦ F i k.1) = {c : ℝ | ∃ k ∈ S, c = F i k} := by
    ext c; simp [eq_comm]
  rw [iInf, hrange, eq_comm]

/-- The $R$-loss average misspecification error
$B \coloneqq \sup_{p \in \mathcal{P}} \inf_{g \in \mathcal{G}} \mathcal{E}_p(g)$
of a model class $\mathcal{G}$ under $D$. -/
def rLossMisspecification (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) : ℝ :=
  ⨆ p : {p : Kernel X A // IsMarkovKernel p}, ⨅ g : 𝒢, rLossExcessRiskCanonical D p.1 g.1

/-- Definitional unfolding of `rLossMisspecification`. -/
theorem rLossMisspecification_def (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) :
    rLossMisspecification D 𝒢 =
      ⨆ p : {p : Kernel X A // IsMarkovKernel p},
        ⨅ g : 𝒢, rLossExcessRiskCanonical D p.1 g.1 := by rfl

/-- Set-theoretic `sSup`/`sInf` characterization of `rLossMisspecification`. -/
theorem rLossMisspecification_eq_sSup (D : Measure (X × (A → unitInterval)))
    [IsProbabilityMeasure D] (𝒢 : Set (X → A → ℝ)) :
    rLossMisspecification D 𝒢 =
      sSup {b : ℝ | ∃ p : Kernel X A, IsMarkovKernel p ∧
        b = sInf {c : ℝ | ∃ g ∈ 𝒢, c = rLossExcessRiskCanonical D p g}} :=
  iSup_subtype_iInf_eq_sSup IsMarkovKernel 𝒢 (rLossExcessRiskCanonical D)

/-- The squared-error risk
$\mathbb{E}_{(x, a, r) \sim D(p)}\big[(f(x, a) - f^*(x, a))^2\big]$
of a reward model $f$ under kernel $p$. -/
def sqLossRisk (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (f : X → A → ℝ) : ℝ :=
  ∫ z, (f z.1 z.2.1 - condMeanReward D z.1 z.2.1) ^ 2 ∂(inducedDataDist D p)

/-- Definitional unfolding of `sqLossRisk`. -/
theorem sqLossRisk_def (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (f : X → A → ℝ) :
    sqLossRisk D p f =
      ∫ z, (f z.1 z.2.1 - condMeanReward D z.1 z.2.1) ^ 2 ∂(inducedDataDist D p) := by rfl

/-- `sqLossRisk` is always nonnegative. -/
theorem sqLossRisk_nonneg (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) (f : X → A → ℝ) : 0 ≤ sqLossRisk D p f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The squared-error average misspecification error
$B_{\mathrm{sq}} \coloneqq \sup_{p \in \mathcal{P}} \inf_{f \in \mathcal{G}}
\mathbb{E}_{(x, a, r) \sim D(p)}\big[(f(x, a) - f^*(x, a))^2\big]$
of a model class $\mathcal{G}$ under $D$. -/
def sqLossMisspecification (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) : ℝ :=
  ⨆ p : {p : Kernel X A // IsMarkovKernel p}, ⨅ f : 𝒢, sqLossRisk D p.1 f.1

/-- Definitional unfolding of `sqLossMisspecification`. -/
theorem sqLossMisspecification_def (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) :
    sqLossMisspecification D 𝒢 =
      ⨆ p : {p : Kernel X A // IsMarkovKernel p}, ⨅ f : 𝒢, sqLossRisk D p.1 f.1 := by rfl

/-- Set-theoretic `sSup`/`sInf` characterization of `sqLossMisspecification`. -/
theorem sqLossMisspecification_eq_sSup (D : Measure (X × (A → unitInterval)))
    [IsProbabilityMeasure D] (𝒢 : Set (X → A → ℝ)) :
    sqLossMisspecification D 𝒢 =
      sSup {b : ℝ | ∃ p : Kernel X A, IsMarkovKernel p ∧
        b = sInf {c : ℝ | ∃ f ∈ 𝒢, c = sqLossRisk D p f}} :=
  iSup_subtype_iInf_eq_sSup IsMarkovKernel 𝒢 (sqLossRisk D)

end RLossDefinitions

end Papers.arxiv_2203_16668
