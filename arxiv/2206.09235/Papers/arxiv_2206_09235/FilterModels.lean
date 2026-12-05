module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz R. Bielecki, Igor Cialenco, and
   Andrzej Ruszczyński, "Risk Filtering and Risk-Averse Control of Markovian Systems Subject to
   Model Uncertainty", arXiv:2206.09235 (v1), https://arxiv.org/abs/2206.09235. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2206_09235.UncertainMDP
public import Papers.arxiv_2206_09235.RiskFilters

/-!
# Canonical Additive and Entropic Risk Filter Models and Recursive Filter Carriers

Shared definitions and regularity APIs for the additive expectation risk filter, the entropic
risk-sensitive filter, the clinical-trials Bernoulli transition kernel, policy risk evaluation,
and recursive dynamic risk filters (`arXiv:2206.09235v1`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2206_09235.totalTailCost`, `Papers.arxiv_2206_09235.expectationMap`,
  `Papers.arxiv_2206_09235.additiveCondRiskFilter`,
  `Papers.arxiv_2206_09235.additiveDynamicRiskFilter`.
* `Papers.arxiv_2206_09235.entropicRiskMap`,
  `Papers.arxiv_2206_09235.entropicDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.bernoulliProb`, `Papers.arxiv_2206_09235.clinicalTrialsKernel`.
* `Papers.arxiv_2206_09235.mdpPolicyValue`,
  `Papers.arxiv_2206_09235.condContinuationValue`,
  `Papers.arxiv_2206_09235.IsRecursiveWithOperators`,
  `Papers.arxiv_2206_09235.IsRecursiveDynamicFilter`.

## Source correspondence

* Section 3.3: additive expectation and
  entropic conditional/dynamic risk filters and clinical-trials Bernoulli transitions.
* Section 4: policy value $v_t^\pi(h_t)$,
  parameter-conditioned continuation value $\widetilde{v}_{t+1}^{\pi,\theta}$, and recursive
  dynamic risk filters.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### 1. Total Stage-Sum Tail Cost and Expectation Risk Maps -/

/-- Sum of conditional stage costs `∑_{s=t}^T Z_{t,s}(x_{t+1:s}, θ)` along a tail path and
parameter realization `(xs, θ)`. -/
def totalTailCost {X Θ : Type*} {t T : ℕ} (Z : CondCostSeq X Θ t T)
    (p : TailPath X t T × Θ) : ℝ :=
  ∑ s : Set.Icc t T, Z s (tailPrefixIoc s.2.2 p.1, p.2)

theorem totalTailCost_def {X Θ : Type*} {t T : ℕ} (Z : CondCostSeq X Θ t T)
    (p : TailPath X t T × Θ) :
    totalTailCost Z p = ∑ s : Set.Icc t T, Z s (tailPrefixIoc s.2.2 p.1, p.2) := (rfl)

@[simp, grind =] theorem totalTailCost_zero {X Θ : Type*} {t T : ℕ} (p : TailPath X t T × Θ) :
    totalTailCost (0 : CondCostSeq X Θ t T) p = 0 := by
  simp [totalTailCost_def]

@[simp, grind =] theorem totalTailCost_add {X Θ : Type*} {t T : ℕ}
    (Z W : CondCostSeq X Θ t T) (p : TailPath X t T × Θ) :
    totalTailCost (Z + W) p = totalTailCost Z p + totalTailCost W p := by
  simp [totalTailCost_def, Finset.sum_add_distrib]

@[simp, grind =] theorem totalTailCost_terminal {X Θ : Type*} {T : ℕ}
    (Z : CondCostSeq X Θ T T) (p : TailPath X T T × Θ) :
    totalTailCost Z p = headCostFun le_rfl Z p.2 := by
  rw [totalTailCost_def, Finset.sum_eq_single ⟨T, ⟨le_rfl, le_rfl⟩⟩
    (fun ⟨s, hs₁, hs₂⟩ _ hne ↦ absurd (Subtype.ext (le_antisymm hs₂ hs₁)) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h), headCostFun_apply]
  exact congrArg (Z ⟨T, ⟨le_rfl, le_rfl⟩⟩) (Prod.ext (Subsingleton.elim _ _) rfl)

@[simp, grind =] theorem totalTailCost_addInitConst {X Θ : Type*} {t T : ℕ} (ht : t ≤ T) (V : ℝ)
    (Z : CondCostSeq X Θ t T) (p : TailPath X t T × Θ) :
    totalTailCost (addInitConst V Z) p = V + totalTailCost Z p := by
  rw [totalTailCost_def, totalTailCost_def]
  let i₀ : Set.Icc t T := ⟨t, ⟨le_rfl, ht⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ (fun s : Set.Icc t T ↦ Z s (tailPrefixIoc s.2.2 p.1, p.2))
      (Finset.mem_univ i₀)]
  rw [addInitConst_apply_self ht, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hne : s.val ≠ t := fun heq ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext heq)
  exact addInitConst_apply_of_ne V Z hne _

/-- Recursive step splitting `totalTailCost` at stage `t < T` into `headCostFun` plus the sliced
tail sum `totalTailCost (sliceCostSeq Z x)`. -/
theorem totalTailCost_consIoc {X Θ : Type*} {t T : ℕ} (ht : t < T) (Z : CondCostSeq X Θ t T)
    (x : X) (ys : TailPath X (t + 1) T) (θ : Θ) :
    totalTailCost Z (consIoc x ys, θ) =
      headCostFun ht.le Z θ + totalTailCost (sliceCostSeq Z x) (ys, θ) := by
  rw [totalTailCost_def, totalTailCost_def]
  let i₀ : Set.Icc t T := ⟨t, ⟨le_rfl, ht.le⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hhead : Z i₀ (tailPrefixIoc i₀.2.2 (consIoc x ys), θ) = headCostFun ht.le Z θ := by
    rw [headCostFun_apply]
    exact congrArg (Z i₀) (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hhead]
  congr 1
  refine Finset.sum_bij (fun s hs ↦ (⟨s.val, ⟨?_, s.2.2⟩⟩ : Set.Icc (t + 1) T))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.Icc (t + 1) T → ℕ) h))
    (fun b _ ↦ ⟨⟨b.val, ⟨(Nat.le_succ t).trans b.2.1, b.2.2⟩⟩,
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have hv : b.val = t := congrArg Subtype.val h
        have hb := b.2.1
        omega, Finset.mem_univ _⟩, rfl⟩)
    fun s hs ↦ ?_
  · have hne : s.val ≠ t := fun heq ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext heq)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne s.2.1 (Ne.symm hne))
  · dsimp only
    rw [sliceCostSeq_apply, tailPrefixIoc_consIoc]

/-- Single-stage linear expectation risk map `f, μ ↦ ∫ a, f a ∂μ`. -/
def expectationMap (α : Type*) [MeasurableSpace α] : (α → ℝ) → ProbabilityMeasure α → ℝ :=
  fun f μ ↦ ∫ a, f a ∂(μ : Measure α)

theorem expectationMap_def (α : Type*) [MeasurableSpace α] :
    expectationMap α = fun (f : α → ℝ) (μ : ProbabilityMeasure α) ↦ ∫ a, f a ∂(μ : Measure α) :=
  (rfl)

@[simp, grind =] theorem expectationMap_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (μ : ProbabilityMeasure α) :
    expectationMap α f μ = ∫ a, f a ∂(μ : Measure α) := (rfl)

theorem isNormalizedMap_expectationMap (α : Type*) [MeasurableSpace α] :
    IsNormalizedMap (expectationMap α) :=
  isNormalizedMap_iff.mpr fun _ ↦ by simp

theorem isMonotonicMap_expectationMap (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsMonotonicMap (expectationMap α) :=
  isMonotonicMap_iff.mpr fun _ _ hfg _ ↦ integral_mono .of_finite .of_finite hfg

theorem isTranslationInvariantMap_expectationMap (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsTranslationInvariantMap (expectationMap α) :=
  isTranslationInvariantMap_iff.mpr fun V _ _ ↦ by
    rw [expectationMap_apply, expectationMap_apply,
      integral_add (integrable_const V) .of_finite, integral_const, probReal_univ, one_smul]

theorem hasSupportPropertyMap_expectationMap (α : Type*) [Countable α] [MeasurableSpace α] :
    HasSupportPropertyMap (expectationMap α) :=
  hasSupportPropertyMap_iff.mpr fun f μ ↦ by
    rw [expectationMap_apply, expectationMap_apply]
    exact (integral_congr_ae (ae_iff_of_countable.mpr fun a ha ↦
      Set.indicator_of_mem ((mem_atomSupp_iff μ a).mpr ha) f)).symm

/-- Stage-`t` additive conditional risk filter `E_P[∑_{s=t}^T Z_{t,s}]`. -/
def additiveCondRiskFilter (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (t T : ℕ) :
    CondRiskFilter X Θ t T :=
  fun Z P ↦ ∫ p, totalTailCost Z p ∂(P : Measure (TailPath X t T × Θ))

theorem additiveCondRiskFilter_def (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ]
    (t T : ℕ) : additiveCondRiskFilter X Θ t T =
      fun (Z : CondCostSeq X Θ t T) (P : TailJointProb X Θ t T) ↦
        ∫ p, totalTailCost Z p ∂(P : Measure (TailPath X t T × Θ)) := (rfl)

@[simp, grind =] theorem additiveCondRiskFilter_apply {X Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] (t T : ℕ) (Z : CondCostSeq X Θ t T) (P : TailJointProb X Θ t T) :
    additiveCondRiskFilter X Θ t T Z P =
      ∫ p, totalTailCost Z p ∂(P : Measure (TailPath X t T × Θ)) := (rfl)

/-- Additive dynamic risk filter `{E_P[∑_{s=t}^T Z_{t,s}]}_{t=1}^T`. -/
def additiveDynamicRiskFilter (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (T : ℕ) :
    DynamicRiskFilter X Θ T :=
  fun t ↦ additiveCondRiskFilter X Θ t.val T

@[simp, grind =] theorem additiveDynamicRiskFilter_apply {X Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] (T : ℕ) (t : Set.Icc 1 T) (Z : CondCostSeq X Θ t.val T)
    (P : TailJointProb X Θ t.val T) :
    additiveDynamicRiskFilter X Θ T t Z P = additiveCondRiskFilter X Θ t.val T Z P := (rfl)

/-! ### 2. Entropic Risk Maps, Dynamic Entropic Filter, and Clinical-Trials Kernel -/

/-- Single-stage entropic risk map `f, μ ↦ entropicRisk μ κ f`. -/
def entropicRiskMap (α : Type*) [MeasurableSpace α] (κ : ℝ) :
    (α → ℝ) → ProbabilityMeasure α → ℝ :=
  fun f μ ↦ entropicRisk (μ : Measure α) κ f

theorem entropicRiskMap_def (α : Type*) [MeasurableSpace α] (κ : ℝ) :
    entropicRiskMap α κ =
      fun (f : α → ℝ) (μ : ProbabilityMeasure α) ↦ entropicRisk (μ : Measure α) κ f := (rfl)

@[simp, grind =] theorem entropicRiskMap_apply {α : Type*} [MeasurableSpace α] (κ : ℝ)
    (f : α → ℝ) (μ : ProbabilityMeasure α) :
    entropicRiskMap α κ f μ = entropicRisk (μ : Measure α) κ f := (rfl)

private theorem exists_abs_le_of_finite' {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ M : ℝ, ∀ a : α, |f a| ≤ M :=
  let ⟨M, hM⟩ := (Set.toFinite (Set.range fun a ↦ |f a|)).bddAbove; ⟨M, fun a ↦ hM ⟨a, rfl⟩⟩

theorem isNormalizedMap_entropicRiskMap (α : Type*) [MeasurableSpace α] (κ : ℝ) :
    IsNormalizedMap (entropicRiskMap α κ) :=
  isNormalizedMap_iff.mpr fun μ ↦ entropicRisk_zero (μ : Measure α) κ

theorem isMonotonicMap_entropicRiskMap (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 0 < κ) :
    IsMonotonicMap (entropicRiskMap α κ) :=
  isMonotonicMap_iff.mpr fun f g hfg μ ↦
    entropicRisk_mono (P := (μ : Measure α)) hκ .of_discrete (exists_abs_le_of_finite' f)
      .of_discrete (exists_abs_le_of_finite' g) hfg

theorem isTranslationInvariantMap_entropicRiskMap (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 0 < κ) :
    IsTranslationInvariantMap (entropicRiskMap α κ) :=
  isTranslationInvariantMap_iff.mpr fun V f μ ↦ by
    rw [entropicRiskMap_apply, entropicRiskMap_apply,
      show (fun a : α ↦ V + f a) = fun a ↦ f a + V from funext fun _ ↦ add_comm _ _,
      entropicRisk_add_const (P := (μ : Measure α)) hκ .of_discrete
        (exists_abs_le_of_finite' f) V, add_comm]

theorem hasSupportPropertyMap_entropicRiskMap (α : Type*) [Countable α] [MeasurableSpace α]
    (κ : ℝ) : HasSupportPropertyMap (entropicRiskMap α κ) :=
  hasSupportPropertyMap_iff.mpr fun f μ ↦ by
    rw [entropicRiskMap_apply, entropicRiskMap_apply]
    exact (entropicRisk_congr_ae (ae_iff_of_countable.mpr fun a ha ↦
      Set.indicator_of_mem ((mem_atomSupp_iff μ a).mpr ha) f)).symm

/-- Dynamic entropic risk filter built recursively from `entropicRiskMap Θ κ` and
`entropicRiskMap X κ`. -/
def entropicDynamicRiskFilter (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ]
    [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X] (κ : ℝ) (T : ℕ) :
    DynamicRiskFilter X Θ T :=
  mkDynamicRiskFilter (fun _ ↦ entropicRiskMap Θ κ) (fun _ _ ↦ entropicRiskMap X κ)

theorem entropicDynamicRiskFilter_def (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ]
    [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X] (κ : ℝ) (T : ℕ) :
    entropicDynamicRiskFilter X Θ κ T =
      mkDynamicRiskFilter (fun _ ↦ entropicRiskMap Θ κ) (fun _ _ ↦ entropicRiskMap X κ) := (rfl)

/-- Bernoulli probability measure on `Bool` assigning probability `p ∈ [0, 1]` to `true` and
`1 - p` to `false`. -/
def bernoulliProb (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ProbabilityMeasure Bool :=
  @Measure.toProbabilityMeasure _ _
    (ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true)
    ⟨by
      simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel,
        ENNReal.ofReal_one]⟩

theorem bernoulliProb_toMeasure (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) =
      ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true := (rfl)

@[simp, grind =] theorem integral_bernoulliProb (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliProb p hp : Measure Bool) = (1 - p) * f false + p * f true := by
  rw [integral_fintype .of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, bernoulliProb_toMeasure]
  simp only [add_apply, smul_apply, Measure.dirac_apply, Set.mem_singleton_iff,
    reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, Pi.one_apply,
    smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  ring

/-- Clinical-trials state-independent Bernoulli transition law `K_θ(true | x, u) = Ψ(θ, u)`,
`K_θ(false | x, u) = 1 - Ψ(θ, u)` on `Bool`. -/
def clinicalTrialsKernel {U Θ : Type*} (Ψ : Θ → U → ℝ) (hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1) :
    TransitionLaw Bool U Θ :=
  fun θ _ u ↦ bernoulliProb (Ψ θ u) (hΨ θ u)

@[simp, grind =] theorem clinicalTrialsKernel_apply {U Θ : Type*} (Ψ : Θ → U → ℝ)
    (hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1) (θ : Θ) (x : Bool) (u : U) :
    clinicalTrialsKernel Ψ hΨ θ x u = bernoulliProb (Ψ θ u) (hΨ θ u) := (rfl)

/-! ### 3. Policy Risk Evaluation and Recursive Dynamic Risk Filter Predicates -/

section PolicyEvaluation

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Countable X] [MeasurableSingletonClass X] [Nonempty X]
  [Countable Θ] [MeasurableSingletonClass Θ]

/-- Policy risk value `v_t^π(h_t) = ρ_t(Z^{π, h_t}; P^{π^{t, h_t}}_{t+1, T})`. -/
def mdpPolicyValue {T : ℕ} (ρ : DynamicRiskFilter X Θ T) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) : ℝ :=
  ρ t (policyCostSeq c π t.2.1 t.2.2 h) (tailJointLaw K π hT x₁ ξ₁ t.2.2 h)

theorem mdpPolicyValue_def {T : ℕ} (ρ : DynamicRiskFilter X Θ T) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    mdpPolicyValue ρ K c π hT x₁ ξ₁ t h =
      ρ t (policyCostSeq c π t.2.1 t.2.2 h) (tailJointLaw K π hT x₁ ξ₁ t.2.2 h) := (rfl)

/-- Parameter-conditioned continuation value `ṽ_{t+1}^{π, θ}(h_t, x_{t+1})`. -/
def condContinuationValue {T : ℕ} (ρ : DynamicRiskFilter X Θ T) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ)
    (h : StateHistory X t) (x' : X) : ℝ :=
  ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
    (sliceCostSeq (policyCostSeq c π ht₁ ht.le h) x')
    (sliceTailProb ht (diracSemidirectProb θ
      (condKernelTheta (tailJointLaw K π hT x₁ ξ₁ ht.le h))) x')

theorem condContinuationValue_def {T : ℕ} (ρ : DynamicRiskFilter X Θ T) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ)
    (h : StateHistory X t) (x' : X) :
    condContinuationValue ρ K c π hT x₁ ξ₁ ht₁ ht θ h x' =
      ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
        (sliceCostSeq (policyCostSeq c π ht₁ ht.le h) x')
        (sliceTailProb ht (diracSemidirectProb θ
          (condKernelTheta (tailJointLaw K π hT x₁ ξ₁ ht.le h))) x') := (rfl)

/-- Recursiveness of a dynamic risk filter `ρ` with explicit marginal and transition operators
`(ρHat, σ)` on an uncertain MDP `(K, c, x₁, ξ₁)`. -/
def IsRecursiveWithOperators {T : ℕ} (ρ : DynamicRiskFilter X Θ T)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : Prop :=
  (∀ i, IsNormalizedMap (ρHat i) ∧ IsMonotonicMap (ρHat i) ∧
    IsTranslationInvariantMap (ρHat i) ∧ HasSupportPropertyMap (ρHat i)) ∧
  (∀ j θ, IsNormalizedMap (σ j θ) ∧ IsMonotonicMap (σ j θ) ∧ HasSupportPropertyMap (σ j θ)) ∧
  ρ = mkDynamicRiskFilter ρHat σ ∧
  (∀ (π : Policy X U T) (h : StateHistory X T),
    historyProb K π hT x₁ ξ₁ le_rfl h ≠ 0 →
    mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨T, ⟨hT, le_rfl⟩⟩ h =
      ρHat ⟨T, ⟨hT, le_rfl⟩⟩
        (fun θ ↦ c ⟨T, ⟨hT, le_rfl⟩⟩ (currentState hT h) (π ⟨T, ⟨hT, le_rfl⟩⟩ h) θ)
        (posteriorBelief K π hT x₁ ξ₁ le_rfl h)) ∧
  (∀ (π : Policy X U T) ⦃t : ℕ⦄ (ht₁ : 1 ≤ t) (ht : t < T) (h : StateHistory X t),
    historyProb K π hT x₁ ξ₁ ht.le h ≠ 0 →
    mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨t, ⟨ht₁, ht.le⟩⟩ h =
      ρHat ⟨t, ⟨ht₁, ht.le⟩⟩
        (fun θ ↦ c ⟨t, ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h) (π ⟨t, ⟨ht₁, ht.le⟩⟩ h) θ +
          σ ⟨t, ⟨ht₁, ht⟩⟩ θ
            (fun x' ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁
              ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x'))
            (nextStepLawTheta K π ht θ h))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h))

@[simp, grind =] theorem isRecursiveWithOperators_iff {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ} :
    IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁ ↔
      (∀ i, IsNormalizedMap (ρHat i) ∧ IsMonotonicMap (ρHat i) ∧
        IsTranslationInvariantMap (ρHat i) ∧ HasSupportPropertyMap (ρHat i)) ∧
      (∀ j θ, IsNormalizedMap (σ j θ) ∧ IsMonotonicMap (σ j θ) ∧ HasSupportPropertyMap (σ j θ)) ∧
      ρ = mkDynamicRiskFilter ρHat σ ∧
      (∀ (π : Policy X U T) (h : StateHistory X T),
        historyProb K π hT x₁ ξ₁ le_rfl h ≠ 0 →
        mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨T, ⟨hT, le_rfl⟩⟩ h =
          ρHat ⟨T, ⟨hT, le_rfl⟩⟩
            (fun θ ↦ c ⟨T, ⟨hT, le_rfl⟩⟩ (currentState hT h) (π ⟨T, ⟨hT, le_rfl⟩⟩ h) θ)
            (posteriorBelief K π hT x₁ ξ₁ le_rfl h)) ∧
      (∀ (π : Policy X U T) ⦃t : ℕ⦄ (ht₁ : 1 ≤ t) (ht : t < T) (h : StateHistory X t),
        historyProb K π hT x₁ ξ₁ ht.le h ≠ 0 →
        mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨t, ⟨ht₁, ht.le⟩⟩ h =
          ρHat ⟨t, ⟨ht₁, ht.le⟩⟩
            (fun θ ↦ c ⟨t, ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h) (π ⟨t, ⟨ht₁, ht.le⟩⟩ h) θ +
              σ ⟨t, ⟨ht₁, ht⟩⟩ θ
                (fun x' ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁
                  ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x'))
                (nextStepLawTheta K π ht θ h))
            (posteriorBelief K π hT x₁ ξ₁ ht.le h)) := Iff.rfl

/-- A dynamic risk filter `ρ` is recursive for `(K, c, x₁, ξ₁)` if there exist regular marginal
and transition risk mappings `(ρHat, σ)` satisfying `IsRecursiveWithOperators`. -/
def IsRecursiveDynamicFilter {T : ℕ} (ρ : DynamicRiskFilter X Θ T)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : Prop :=
  ∃ ρHat σ, IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁

@[simp, grind =] theorem isRecursiveDynamicFilter_iff {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {K : TransitionLaw X U Θ} {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ} :
    IsRecursiveDynamicFilter ρ K c hT x₁ ξ₁ ↔
      ∃ ρHat σ, IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁ := Iff.rfl

end PolicyEvaluation

end Papers.arxiv_2206_09235
