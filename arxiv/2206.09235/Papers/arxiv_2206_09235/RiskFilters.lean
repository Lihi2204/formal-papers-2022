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
public import Papers.arxiv_2206_09235.Disintegration

/-!
# Conditional and Dynamic Risk Filters, Parameter and Time Consistency

Axiomatic theory of conditional and dynamic risk filters under parametric model uncertainty
(`arXiv:2206.09235v1`, Sections 3.1–3.3, under standard Lean axioms): regularity axioms, parameter
consistency, marginal disintegration (`marginalRiskMap`), time consistency, transition risk
mappings (`transitionRiskMap`), and the recursive structure theorem (`mkDynamicRiskFilter`,
`dynamicRiskFilter_structure_iff`).

## Formalization Notes

In Theorem 3.14 and `\eqref{sigma-def-tom-original-0}` of
`arXiv:2206.09235v1`: (1) Lemma 3.13 fixes $\theta$, so $\sigma_{t,\theta}$ generally depends on
$\theta$ (`exists_regularFilter_no_thetaIndep_transitionRiskMap`); (2) $\rho_t$ is translation
invariant at stage $t$ (`addInitConst`) whereas $\sigma_{t,\theta}$ embeds costs at stage $t + 1$
(`liftNextCost`), so $\sigma_{t,\theta}$ need not be translation invariant
(`exists_regularFilter_not_translationInvariant_transitionRiskMap`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_09235

/-! ### 1. Single-Stage Marginal and Transition Risk Mappings -/
/-- Single-stage marginal risk mapping `(Θ → ℝ) → ProbabilityMeasure Θ → ℝ`. -/
abbrev MarginalRiskMap (Θ : Type*) [MeasurableSpace Θ] : Type _ :=
  (Θ → ℝ) → ProbabilityMeasure Θ → ℝ
/-- Single-stage transition risk mapping `(X → ℝ) → ProbabilityMeasure X → ℝ`. -/
abbrev TransitionRiskMap (X : Type*) [MeasurableSpace X] : Type _ :=
  (X → ℝ) → ProbabilityMeasure X → ℝ
section SingleStageRiskMaps
variable {α : Type*} [MeasurableSpace α]
/-- A single-stage risk mapping `r` is normalized if `r 0 μ = 0` for all `μ`. -/
def IsNormalizedMap (r : (α → ℝ) → ProbabilityMeasure α → ℝ) : Prop := ∀ μ, r 0 μ = 0
@[simp, grind =] theorem isNormalizedMap_iff {r : (α → ℝ) → ProbabilityMeasure α → ℝ} :
    IsNormalizedMap r ↔ ∀ μ, r 0 μ = 0 := Iff.rfl
/-- A single-stage risk mapping `r` is monotonic if `f ≤ g` implies `r f μ ≤ r g μ`. -/
def IsMonotonicMap (r : (α → ℝ) → ProbabilityMeasure α → ℝ) : Prop :=
  ∀ ⦃f g : α → ℝ⦄, f ≤ g → ∀ μ, r f μ ≤ r g μ
@[simp, grind =] theorem isMonotonicMap_iff {r : (α → ℝ) → ProbabilityMeasure α → ℝ} :
    IsMonotonicMap r ↔ ∀ ⦃f g : α → ℝ⦄, f ≤ g → ∀ μ, r f μ ≤ r g μ := Iff.rfl
/-- A single-stage risk mapping `r` is translation invariant if `r (V + f) μ = V + r f μ`. -/
def IsTranslationInvariantMap (r : (α → ℝ) → ProbabilityMeasure α → ℝ) : Prop :=
  ∀ V f μ, r (fun a ↦ V + f a) μ = V + r f μ
@[simp, grind =] theorem isTranslationInvariantMap_iff {r : (α → ℝ) → ProbabilityMeasure α → ℝ} :
    IsTranslationInvariantMap r ↔ ∀ V f μ, r (fun a ↦ V + f a) μ = V + r f μ := Iff.rfl
/-- A single-stage risk mapping `r` has the support property under `atomSupp μ`. -/
def HasSupportPropertyMap (r : (α → ℝ) → ProbabilityMeasure α → ℝ) : Prop :=
  ∀ f μ, r f μ = r ((atomSupp μ).indicator f) μ
@[simp, grind =] theorem hasSupportPropertyMap_iff {r : (α → ℝ) → ProbabilityMeasure α → ℝ} :
    HasSupportPropertyMap r ↔ ∀ f μ, r f μ = r ((atomSupp μ).indicator f) μ := Iff.rfl
/-- Indicator multiplication commutes with any normalized single-stage risk mapping. -/
theorem indicator_mul_of_isNormalizedMap {r : (α → ℝ) → ProbabilityMeasure α → ℝ}
    (hr : IsNormalizedMap r) {Y : Type*} (A : Set Y) (y : Y) (f : Y → α → ℝ)
    (μ : ProbabilityMeasure α) :
    A.indicator (fun _ ↦ (1 : ℝ)) y * r (f y) μ = r (A.indicator (fun _ ↦ (1 : ℝ)) y • f y) μ := by
  by_cases hy : y ∈ A <;> simp [hy, isNormalizedMap_iff.mp hr]
private theorem congr_of_hasSupportPropertyMap {r : (α → ℝ) → ProbabilityMeasure α → ℝ}
    (hr : HasSupportPropertyMap r) {μ : ProbabilityMeasure α} {f g : α → ℝ}
    (hfg : Set.EqOn f g (atomSupp μ)) : r f μ = r g μ := by
  rw [hr f μ, Set.indicator_congr hfg, ← hr g μ]
/-- Any regular single-stage risk mapping evaluates at `diracProb a` by point evaluation at `a`. -/
theorem apply_diracProb_of_regularMap [MeasurableSingletonClass α]
    {r : (α → ℝ) → ProbabilityMeasure α → ℝ} (hnorm : IsNormalizedMap r)
    (htrans : IsTranslationInvariantMap r) (hsupp : HasSupportPropertyMap r)
    (f : α → ℝ) (a : α) : r f (diracProb a) = f a := by
  rw [congr_of_hasSupportPropertyMap hsupp (g := fun _ ↦ f a)
    (fun b hb ↦ by rw [atomSupp_diracProb, Set.mem_singleton_iff] at hb; subst hb; rfl)]
  simpa [isNormalizedMap_iff.mp hnorm] using
    isTranslationInvariantMap_iff.mp htrans (f a) 0 (diracProb a)
end SingleStageRiskMaps

/-! ### 2. Conditional and Dynamic Risk Filters -/
/-- Stage-`t` conditional risk filter `CondCostSeq X Θ t T → TailJointProb X Θ t T → ℝ`. -/
abbrev CondRiskFilter (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (t T : ℕ) : Type _ :=
  CondCostSeq X Θ t T → TailJointProb X Θ t T → ℝ
/-- Dynamic risk filter indexed by stages `t ∈ Set.Icc 1 T`. -/
abbrev DynamicRiskFilter (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (T : ℕ) : Type _ :=
  ∀ t : Set.Icc 1 T, CondRiskFilter X Θ t.val T
section CondAndDynamicFilterAxioms
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {t T : ℕ}
/-- A conditional risk filter `ρ_t` is normalized if `ρ_t 0 P = 0` for all `P`. -/
def IsNormalizedCondFilter (ρ_t : CondRiskFilter X Θ t T) : Prop := ∀ P, ρ_t 0 P = 0
theorem isNormalizedCondFilter_def (ρ_t : CondRiskFilter X Θ t T) :
    IsNormalizedCondFilter ρ_t = ∀ P, ρ_t 0 P = 0 := (rfl)
@[simp, grind =] theorem isNormalizedCondFilter_iff {ρ_t : CondRiskFilter X Θ t T} :
    IsNormalizedCondFilter ρ_t ↔ ∀ P, ρ_t 0 P = 0 := Iff.rfl
/-- A conditional risk filter `ρ_t` is monotonic if `Z ≤ W` implies `ρ_t Z P ≤ ρ_t W P`. -/
def IsMonotonicCondFilter (ρ_t : CondRiskFilter X Θ t T) : Prop :=
  ∀ ⦃Z W : CondCostSeq X Θ t T⦄, Z ≤ W → ∀ P, ρ_t Z P ≤ ρ_t W P
theorem isMonotonicCondFilter_def (ρ_t : CondRiskFilter X Θ t T) :
    IsMonotonicCondFilter ρ_t = ∀ ⦃Z W⦄, Z ≤ W → ∀ P, ρ_t Z P ≤ ρ_t W P := (rfl)
@[simp, grind =] theorem isMonotonicCondFilter_iff {ρ_t : CondRiskFilter X Θ t T} :
    IsMonotonicCondFilter ρ_t ↔ ∀ ⦃Z W⦄, Z ≤ W → ∀ P, ρ_t Z P ≤ ρ_t W P := Iff.rfl
/-- A conditional risk filter `ρ_t` is translation invariant under `addInitConst V`. -/
def IsTranslationInvariantCondFilter (ρ_t : CondRiskFilter X Θ t T) : Prop :=
  ∀ V Z P, ρ_t (addInitConst V Z) P = V + ρ_t Z P
theorem isTranslationInvariantCondFilter_def (ρ_t : CondRiskFilter X Θ t T) :
    IsTranslationInvariantCondFilter ρ_t = ∀ V Z P, ρ_t (addInitConst V Z) P = V + ρ_t Z P := (rfl)
@[simp, grind =] theorem isTranslationInvariantCondFilter_iff {ρ_t : CondRiskFilter X Θ t T} :
    IsTranslationInvariantCondFilter ρ_t ↔ ∀ V Z P, ρ_t (addInitConst V Z) P = V + ρ_t Z P :=
  Iff.rfl
/-- A conditional risk filter `ρ_t` has the support property under `restrictSeqToSupp P`. -/
def HasSupportPropertyCondFilter (ρ_t : CondRiskFilter X Θ t T) : Prop :=
  ∀ Z P, ρ_t Z P = ρ_t (restrictSeqToSupp P Z) P
theorem hasSupportPropertyCondFilter_def (ρ_t : CondRiskFilter X Θ t T) :
    HasSupportPropertyCondFilter ρ_t = ∀ Z P, ρ_t Z P = ρ_t (restrictSeqToSupp P Z) P := (rfl)
@[simp, grind =] theorem hasSupportPropertyCondFilter_iff {ρ_t : CondRiskFilter X Θ t T} :
    HasSupportPropertyCondFilter ρ_t ↔ ∀ Z P, ρ_t Z P = ρ_t (restrictSeqToSupp P Z) P := Iff.rfl
/-- Indicator multiplication commutes with any normalized conditional risk filter. -/
theorem indicator_mul_condRiskFilter {ρ_t : CondRiskFilter X Θ t T}
    (hnorm : IsNormalizedCondFilter ρ_t) {Y : Type*} (A : Set Y) (y : Y)
    (Z : Y → CondCostSeq X Θ t T) (P : TailJointProb X Θ t T) :
    A.indicator (fun _ ↦ (1 : ℝ)) y * ρ_t (Z y) P =
      ρ_t (A.indicator (fun _ ↦ (1 : ℝ)) y • Z y) P := by
  by_cases hy : y ∈ A <;> simp [hy, isNormalizedCondFilter_iff.mp hnorm]
private theorem congr_of_hasSupportPropertyCondFilter {ρ_t : CondRiskFilter X Θ t T}
    (hsupp : HasSupportPropertyCondFilter ρ_t) {P : TailJointProb X Θ t T}
    {Z W : CondCostSeq X Θ t T} (h : restrictSeqToSupp P Z = restrictSeqToSupp P W) :
    ρ_t Z P = ρ_t W P := by rw [hsupp Z P, h, ← hsupp W P]
/-- Normalized, translation-invariant `ρ_t` (`t ≤ T`) maps `(V, 0, …)` to `V`. -/
theorem condRiskFilter_liftInitCost_const (_ht : t ≤ T) {ρ_t : CondRiskFilter X Θ t T}
    (hnorm : IsNormalizedCondFilter ρ_t) (htrans : IsTranslationInvariantCondFilter ρ_t)
    (V : ℝ) (P : TailJointProb X Θ t T) : ρ_t (liftInitCost t T (fun _ ↦ V)) P = V := by
  have heq : liftInitCost (X := X) (Θ := Θ) t T (fun _ ↦ V) = addInitConst V 0 := by
    simpa [liftInitCost_zero] using (addInitConst_liftInitCost (X := X) V (0 : Θ → ℝ)).symm
  rw [heq, htrans V 0 P, hnorm P, add_zero]
/-- Stagewise normalization of a dynamic risk filter. -/
def IsNormalizedFilter (ρ : DynamicRiskFilter X Θ T) : Prop := ∀ t, IsNormalizedCondFilter (ρ t)
@[simp, grind =] theorem isNormalizedFilter_iff {ρ : DynamicRiskFilter X Θ T} :
    IsNormalizedFilter ρ ↔ ∀ t, IsNormalizedCondFilter (ρ t) := Iff.rfl
/-- Stagewise monotonicity of a dynamic risk filter. -/
def IsMonotonicFilter (ρ : DynamicRiskFilter X Θ T) : Prop := ∀ t, IsMonotonicCondFilter (ρ t)
@[simp, grind =] theorem isMonotonicFilter_iff {ρ : DynamicRiskFilter X Θ T} :
    IsMonotonicFilter ρ ↔ ∀ t, IsMonotonicCondFilter (ρ t) := Iff.rfl
/-- Stagewise translation invariance of a dynamic risk filter. -/
def IsTranslationInvariantFilter (ρ : DynamicRiskFilter X Θ T) : Prop :=
  ∀ t, IsTranslationInvariantCondFilter (ρ t)
@[simp, grind =] theorem isTranslationInvariantFilter_iff {ρ : DynamicRiskFilter X Θ T} :
    IsTranslationInvariantFilter ρ ↔ ∀ t, IsTranslationInvariantCondFilter (ρ t) := Iff.rfl
/-- Stagewise atomic support property of a dynamic risk filter. -/
def HasSupportPropertyFilter (ρ : DynamicRiskFilter X Θ T) : Prop :=
  ∀ t, HasSupportPropertyCondFilter (ρ t)
@[simp, grind =] theorem hasSupportPropertyFilter_iff {ρ : DynamicRiskFilter X Θ T} :
    HasSupportPropertyFilter ρ ↔ ∀ t, HasSupportPropertyCondFilter (ρ t) := Iff.rfl
end CondAndDynamicFilterAxioms

/-! ### 3. Parameter Consistency and Marginal Risk Disintegration -/
section ParameterConsistency
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
/-- Canonical marginal risk mapping `U, Λ ↦ ρ_t (U, 0, …, 0) (Λ ⊛ δ_{xs₀})`. -/
def marginalRiskMap [Nonempty X] (t T : ℕ) (ρ_t : CondRiskFilter X Θ t T) : MarginalRiskMap Θ :=
  fun U Λ ↦ ρ_t (liftInitCost t T U)
    (semidirectProb Λ (Kernel.const Θ (Measure.dirac (Classical.arbitrary (TailPath X t T)))))
theorem marginalRiskMap_def [Nonempty X] (t T : ℕ) (ρ_t : CondRiskFilter X Θ t T) :
    marginalRiskMap t T ρ_t = fun U Λ ↦ ρ_t (liftInitCost t T U)
      (semidirectProb Λ (Kernel.const Θ (Measure.dirac (Classical.arbitrary _)))) := (rfl)
@[simp, grind =] theorem marginalRiskMap_apply [Nonempty X] (t T : ℕ)
    (ρ_t : CondRiskFilter X Θ t T) (U : Θ → ℝ) (Λ : ProbabilityMeasure Θ) :
    marginalRiskMap t T ρ_t U Λ = ρ_t (liftInitCost t T U)
      (semidirectProb Λ (Kernel.const Θ (Measure.dirac (Classical.arbitrary _)))) := (rfl)
/-- Terminal evaluation of `marginalRiskMap T T ρ_T` via `tailZeroProbEquiv`. -/
theorem marginalRiskMap_terminal_eq [Nonempty X] {T : ℕ} (ρ_T : CondRiskFilter X Θ T T)
    (Z : CondCostSeq X Θ T T) (P : TailJointProb X Θ T T) :
    marginalRiskMap T T ρ_T (headCostFun le_rfl Z) (tailZeroProbEquiv X Θ T P) = ρ_T Z P := by
  rw [marginalRiskMap_apply, liftInitCost_headCostFun_terminal, tailZeroProbEquiv_apply,
    marginalTheta_injective_terminal (marginalTheta_semidirectProb (marginalTheta P) _)]
/-- `marginalRiskMap t T ρ_t` inherits normalization from `ρ_t`. -/
theorem isNormalizedMap_marginalRiskMap [Nonempty X] {t T : ℕ} {ρ_t : CondRiskFilter X Θ t T}
    (hnorm : IsNormalizedCondFilter ρ_t) : IsNormalizedMap (marginalRiskMap t T ρ_t) :=
  fun _ ↦ by rw [marginalRiskMap_apply, liftInitCost_zero, hnorm]
/-- `marginalRiskMap t T ρ_t` inherits monotonicity from `ρ_t`. -/
theorem isMonotonicMap_marginalRiskMap [Nonempty X] {t T : ℕ} {ρ_t : CondRiskFilter X Θ t T}
    (hmono : IsMonotonicCondFilter ρ_t) : IsMonotonicMap (marginalRiskMap t T ρ_t) :=
  fun _ _ hUW _ ↦ hmono (liftInitCost_mono hUW) _
/-- `marginalRiskMap t T ρ_t` inherits translation invariance from `ρ_t` for `t ≤ T`. -/
theorem isTranslationInvariantMap_marginalRiskMap [Nonempty X] {t T : ℕ} (_ht : t ≤ T)
    {ρ_t : CondRiskFilter X Θ t T} (htrans : IsTranslationInvariantCondFilter ρ_t) :
    IsTranslationInvariantMap (marginalRiskMap t T ρ_t) := fun V U Λ ↦ by
  rw [marginalRiskMap_apply, ← addInitConst_liftInitCost, htrans, marginalRiskMap_apply]
/-- `marginalRiskMap t T ρ_t` inherits the atomic support property from `ρ_t` for `t ≤ T`. -/
theorem hasSupportPropertyMap_marginalRiskMap [Countable X] [MeasurableSingletonClass Θ]
    [Nonempty X] {t T : ℕ} (ht : t ≤ T) {ρ_t : CondRiskFilter X Θ t T}
    (hsupp : HasSupportPropertyCondFilter ρ_t) : HasSupportPropertyMap (marginalRiskMap t T ρ_t) :=
  fun U Λ ↦ by rw [marginalRiskMap_apply, marginalRiskMap_apply, hsupp (liftInitCost t T U),
    restrictSeqToSupp_liftInitCost ht, marginalTheta_semidirectProb]
/-- View a single-stage `MarginalRiskMap Θ` as a terminal conditional risk filter. -/
def terminalCondFilterOfMarginal (T : ℕ) (r : MarginalRiskMap Θ) : CondRiskFilter X Θ T T :=
  fun Z P ↦ r (headCostFun le_rfl Z) (marginalTheta P)
@[simp, grind =] theorem terminalCondFilterOfMarginal_apply (T : ℕ) (r : MarginalRiskMap Θ)
    (Z : CondCostSeq X Θ T T) (P : TailJointProb X Θ T T) :
    terminalCondFilterOfMarginal (X := X) T r Z P = r (headCostFun le_rfl Z) (marginalTheta P) :=
  (rfl)
/-- Regular `ρ_t` (`t ≤ T`) maps `(U, 0, …)` at `δ_θ ⊛ κ` to `U θ`. -/
theorem condRiskFilter_liftInitCost_diracSemidirectProb [MeasurableSingletonClass Θ] {t T : ℕ}
    (ht : t ≤ T) {ρ_t : CondRiskFilter X Θ t T} (hnorm : IsNormalizedCondFilter ρ_t)
    (htrans : IsTranslationInvariantCondFilter ρ_t) (hsupp : HasSupportPropertyCondFilter ρ_t)
    (U : Θ → ℝ) (θ : Θ) (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] :
    ρ_t (liftInitCost t T U) (diracSemidirectProb θ κ) = U θ := by
  rw [congr_of_hasSupportPropertyCondFilter hsupp
    (restrictSeqToSupp_diracSemidirectProb_congr_theta θ κ (W := liftInitCost t T (fun _ ↦ U θ))
      fun s _ ↦ by by_cases hs : s.val = t <;> simp [liftInitCost_def, hs])]
  exact condRiskFilter_liftInitCost_const ht hnorm htrans (U θ) (diracSemidirectProb θ κ)
section WithCountableTheta
variable [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X]
/-- Parameter consistency of a conditional risk filter `ρ_t` across parameter fibers. -/
def IsParameterConsistentCondFilter {t T : ℕ} (ρ_t : CondRiskFilter X Θ t T) : Prop :=
  ∀ Z W P Q, marginalTheta P = marginalTheta Q →
    (∀ θ, ρ_t Z (diracSemidirectProb θ (condKernelTheta P)) ≤
      ρ_t W (diracSemidirectProb θ (condKernelTheta Q))) → ρ_t Z P ≤ ρ_t W Q
@[simp, grind =] theorem isParameterConsistentCondFilter_iff {t T : ℕ}
    {ρ_t : CondRiskFilter X Θ t T} :
    IsParameterConsistentCondFilter ρ_t ↔ ∀ Z W P Q, marginalTheta P = marginalTheta Q →
      (∀ θ, ρ_t Z (diracSemidirectProb θ (condKernelTheta P)) ≤
        ρ_t W (diracSemidirectProb θ (condKernelTheta Q))) → ρ_t Z P ≤ ρ_t W Q := Iff.rfl
/-- Stagewise parameter consistency of a dynamic risk filter. -/
def IsParameterConsistentFilter {T : ℕ} (ρ : DynamicRiskFilter X Θ T) : Prop :=
  ∀ t, IsParameterConsistentCondFilter (ρ t)
@[simp, grind =] theorem isParameterConsistentFilter_iff {T : ℕ} {ρ : DynamicRiskFilter X Θ T} :
    IsParameterConsistentFilter ρ ↔ ∀ t, IsParameterConsistentCondFilter (ρ t) := Iff.rfl
private theorem eq_of_isParameterConsistentCondFilter {t T : ℕ} {ρ_t : CondRiskFilter X Θ t T}
    (hparam : IsParameterConsistentCondFilter ρ_t) {Z W : CondCostSeq X Θ t T}
    {P Q : TailJointProb X Θ t T} (hmarg : marginalTheta P = marginalTheta Q)
    (hθ : ∀ θ, ρ_t Z (diracSemidirectProb θ (condKernelTheta P)) =
      ρ_t W (diracSemidirectProb θ (condKernelTheta Q))) : ρ_t Z P = ρ_t W Q :=
  le_antisymm (hparam Z W P Q hmarg fun θ ↦ (hθ θ).le)
    (hparam W Z Q P hmarg.symm fun θ ↦ (hθ θ).ge)
/-- At `t = T`, parameter consistency follows from the four basic regularity properties. -/
theorem isParameterConsistentCondFilter_terminal {T : ℕ} {ρ_T : CondRiskFilter X Θ T T}
    (hnorm : IsNormalizedCondFilter ρ_T) (hmono : IsMonotonicCondFilter ρ_T)
    (htrans : IsTranslationInvariantCondFilter ρ_T) (hsupp : HasSupportPropertyCondFilter ρ_T) :
    IsParameterConsistentCondFilter ρ_T := fun Z W P Q hmarg hθ ↦ by
  obtain rfl : P = Q := marginalTheta_injective_terminal hmarg
  rw [← liftInitCost_headCostFun_terminal T Z, ← liftInitCost_headCostFun_terminal T W]
  refine hmono (liftInitCost_mono fun θ ↦ ?_) P
  have heval (Y : CondCostSeq X Θ T T) :
      ρ_T Y (diracSemidirectProb θ (condKernelTheta P)) = headCostFun le_rfl Y θ := by
    simpa only [liftInitCost_headCostFun_terminal] using
      condRiskFilter_liftInitCost_diracSemidirectProb le_rfl hnorm htrans hsupp
        (headCostFun le_rfl Y) θ (condKernelTheta P)
  exact (heval Z).symm.trans_le ((hθ θ).trans_eq (heval W))
/-- Existence of a marginal risk mapping `ρHat` disintegrating any parameter-consistent `ρ_t`. -/
theorem exists_marginalRiskMap_of_isParameterConsistent {t T : ℕ} {ρ_t : CondRiskFilter X Θ t T}
    (hparam : IsParameterConsistentCondFilter ρ_t) :
    ∃ ρHat : MarginalRiskMap Θ, ∀ Z P, ρ_t Z P =
      ρHat (fun θ ↦ ρ_t Z (diracSemidirectProb θ (condKernelTheta P))) (marginalTheta P) := by
  classical
  let Witness (U : Θ → ℝ) (Λ : ProbabilityMeasure Θ) : Prop :=
    ∃ p : CondCostSeq X Θ t T × TailJointProb X Θ t T,
      (fun θ ↦ ρ_t p.1 (diracSemidirectProb θ (condKernelTheta p.2))) = U ∧ marginalTheta p.2 = Λ
  refine ⟨fun U Λ ↦ if h : Witness U Λ then ρ_t (Classical.choose h).1 (Classical.choose h).2
    else 0, fun Z P ↦ ?_⟩
  have hw : Witness _ (marginalTheta P) := ⟨(Z, P), rfl, rfl⟩
  simp only [dite_eq_left hw]; obtain ⟨hU, hΛ⟩ := Classical.choose_spec hw
  exact eq_of_isParameterConsistentCondFilter hparam hΛ.symm fun θ ↦ (congrFun hU θ).symm
/-- Marginal risk disintegration formula via `marginalRiskMap t T ρ_t` for `t ≤ T`. -/
theorem marginalRiskMap_disintegration {t T : ℕ} (ht : t ≤ T) {ρ_t : CondRiskFilter X Θ t T}
    (hparam : IsParameterConsistentCondFilter ρ_t) (hnorm : IsNormalizedCondFilter ρ_t)
    (htrans : IsTranslationInvariantCondFilter ρ_t) (hsupp : HasSupportPropertyCondFilter ρ_t)
    (Z : CondCostSeq X Θ t T) (P : TailJointProb X Θ t T) :
    ρ_t Z P = marginalRiskMap t T ρ_t
      (fun θ ↦ ρ_t Z (diracSemidirectProb θ (condKernelTheta P))) (marginalTheta P) := by
  rw [marginalRiskMap_apply]; exact eq_of_isParameterConsistentCondFilter hparam (by simp) fun θ ↦
    (condRiskFilter_liftInitCost_diracSemidirectProb ht hnorm htrans hsupp
      (fun θ' ↦ ρ_t Z (diracSemidirectProb θ' (condKernelTheta P))) θ _).symm
/-- Uniqueness of `marginalRiskMap t T ρ_t` (`t ≤ T`) among mappings satisfying disintegration. -/
theorem eq_marginalRiskMap_of_disintegration {t T : ℕ} (ht : t ≤ T) {ρ_t : CondRiskFilter X Θ t T}
    (hnorm : IsNormalizedCondFilter ρ_t) (htrans : IsTranslationInvariantCondFilter ρ_t)
    (hsupp : HasSupportPropertyCondFilter ρ_t) {ρHat : MarginalRiskMap Θ}
    (hdis : ∀ Z P, ρ_t Z P =
      ρHat (fun θ ↦ ρ_t Z (diracSemidirectProb θ (condKernelTheta P))) (marginalTheta P)) :
    ρHat = marginalRiskMap t T ρ_t := by
  ext U Λ; let P₀ := semidirectProb Λ
    (Kernel.const Θ (Measure.dirac (Classical.arbitrary (TailPath X t T))))
  have h := hdis (liftInitCost t T U) P₀
  rw [show (fun θ ↦ ρ_t (liftInitCost t T U) (diracSemidirectProb θ (condKernelTheta P₀))) = U from
    funext fun θ ↦ condRiskFilter_liftInitCost_diracSemidirectProb ht hnorm htrans hsupp U θ _,
    marginalTheta_semidirectProb] at h
  exact h.symm
/-- Any `ρHat` disintegrating a normalized conditional risk filter is normalized. -/
theorem isNormalizedMap_of_disintegration {t T : ℕ} {ρ_t : CondRiskFilter X Θ t T}
    (hnorm : IsNormalizedCondFilter ρ_t) {ρHat : MarginalRiskMap Θ}
    (hdis : ∀ Z P, ρ_t Z P =
      ρHat (fun θ ↦ ρ_t Z (diracSemidirectProb θ (condKernelTheta P))) (marginalTheta P)) :
    IsNormalizedMap ρHat := fun Λ ↦ by
  have h := hdis 0 (semidirectProb Λ (Kernel.const Θ (Measure.dirac (Classical.arbitrary _))))
  simp only [isNormalizedCondFilter_iff.mp hnorm, marginalTheta_semidirectProb] at h; exact h.symm
private theorem isRegular_terminalCondFilterOfMarginal [Countable X] (T : ℕ)
    {r : MarginalRiskMap Θ} (hn : IsNormalizedMap r) (hm : IsMonotonicMap r)
    (htr : IsTranslationInvariantMap r) (hs : HasSupportPropertyMap r) :
    let f := terminalCondFilterOfMarginal (X := X) T r
    IsNormalizedCondFilter f ∧ IsMonotonicCondFilter f ∧ IsTranslationInvariantCondFilter f ∧
      HasSupportPropertyCondFilter f ∧ IsParameterConsistentCondFilter f := by
  let f := terminalCondFilterOfMarginal (X := X) T r
  have hn' : IsNormalizedCondFilter f := fun _ ↦ by simp [f, isNormalizedMap_iff.mp hn]
  have hm' : IsMonotonicCondFilter f := fun _ _ h _ ↦ hm (headCostFun_mono le_rfl h) _
  have htr' : IsTranslationInvariantCondFilter f := fun V Z P ↦ by simpa [f] using htr V _ _
  have hs' : HasSupportPropertyCondFilter f := fun Z P ↦ congr_of_hasSupportPropertyMap hs
    fun θ hθ ↦ by rw [headCostFun_apply, headCostFun_apply, restrictSeqToSupp_apply,
      Set.indicator_of_mem ((mem_suppProj_self_iff le_rfl P θ).mpr hθ)]
  exact ⟨hn', hm', htr', hs', isParameterConsistentCondFilter_terminal hn' hm' htr' hs'⟩
/-- Combined inheritance of regularity and terminal parameter consistency by `marginalRiskMap`. -/
theorem isRegular_marginalRiskMap [Countable X] {t T : ℕ} (ht : t ≤ T)
    {ρ_t : CondRiskFilter X Θ t T} (hnorm : IsNormalizedCondFilter ρ_t)
    (hmono : IsMonotonicCondFilter ρ_t) (htrans : IsTranslationInvariantCondFilter ρ_t)
    (hsupp : HasSupportPropertyCondFilter ρ_t) :
    IsNormalizedMap (marginalRiskMap t T ρ_t) ∧ IsMonotonicMap (marginalRiskMap t T ρ_t) ∧
      IsTranslationInvariantMap (marginalRiskMap t T ρ_t) ∧
      HasSupportPropertyMap (marginalRiskMap t T ρ_t) ∧
      IsParameterConsistentCondFilter
        (terminalCondFilterOfMarginal (X := X) T (marginalRiskMap t T ρ_t)) :=
  let hn := isNormalizedMap_marginalRiskMap hnorm; let hm := isMonotonicMap_marginalRiskMap hmono
  let htr := isTranslationInvariantMap_marginalRiskMap ht htrans
  let hs := hasSupportPropertyMap_marginalRiskMap ht hsupp
  ⟨hn, hm, htr, hs, (isRegular_terminalCondFilterOfMarginal T hn hm htr hs).2.2.2.2⟩
end WithCountableTheta
end ParameterConsistency

/-! ### 4. Time Consistency, Transition Risk Mappings, and Structure Theorem -/
section TimeConsistencyAndStructure
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
/-- Embed `ν : ProbabilityMeasure X` and `θ : Θ` as `TailJointProb X Θ t T` with first-step `ν`. -/
def liftFirstStepJointProb [Nonempty X] (t T : ℕ) (θ : Θ) (ν : ProbabilityMeasure X) :
    TailJointProb X Θ t T :=
  diracSemidirectProb θ (Kernel.const Θ
    ((ν.map fun x ↦ consIoc x (Classical.arbitrary (TailPath X (t + 1) T))) : Measure _))
theorem liftFirstStepJointProb_def [Nonempty X] (t T : ℕ) (θ : Θ) (ν : ProbabilityMeasure X) :
    liftFirstStepJointProb t T θ ν = diracSemidirectProb θ (Kernel.const Θ
      ((ν.map fun x ↦ consIoc x (Classical.arbitrary (TailPath X (t + 1) T))) : Measure _)) := (rfl)
/-- Canonical stage-`t` parameter-indexed transition risk mapping `σ_{t,θ}` (`1 ≤ t < T`). -/
def transitionRiskMap [Nonempty X] {T : ℕ} (ρ : DynamicRiskFilter X Θ T) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) : TransitionRiskMap X :=
  fun v ν ↦ ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T (fun x _ ↦ v x)) (liftFirstStepJointProb t T θ ν)
theorem transitionRiskMap_def [Nonempty X] {T : ℕ} (ρ : DynamicRiskFilter X Θ T) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) : transitionRiskMap ρ ht₁ ht θ = fun v ν ↦
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T (fun x _ ↦ v x)) (liftFirstStepJointProb t T θ ν) :=
  (rfl)
@[simp, grind =] theorem transitionRiskMap_apply [Nonempty X] {T : ℕ}
    (ρ : DynamicRiskFilter X Θ T) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ)
    (v : X → ℝ) (ν : ProbabilityMeasure X) : transitionRiskMap ρ ht₁ ht θ v ν =
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T (fun x _ ↦ v x)) (liftFirstStepJointProb t T θ ν) :=
  (rfl)
/-- `transitionRiskMap ρ ht₁ ht θ` inherits normalization from stage `t` of `ρ`. -/
theorem isNormalizedMap_transitionRiskMap [Nonempty X] {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (hnorm : IsNormalizedCondFilter (ρ ⟨t, ⟨ht₁, ht.le⟩⟩))
    (θ : Θ) : IsNormalizedMap (transitionRiskMap ρ ht₁ ht θ) := fun _ ↦ by
  have h0 : (fun (x : X) (_ : Θ) ↦ (0 : X → ℝ) x) = 0 := rfl
  rw [transitionRiskMap_apply, h0, liftNextCost_zero, isNormalizedCondFilter_iff.mp hnorm]
/-- `transitionRiskMap ρ ht₁ ht θ` inherits monotonicity from stage `t` of `ρ`. -/
theorem isMonotonicMap_transitionRiskMap [Nonempty X] {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (hmono : IsMonotonicCondFilter (ρ ⟨t, ⟨ht₁, ht.le⟩⟩))
    (θ : Θ) : IsMonotonicMap (transitionRiskMap ρ ht₁ ht θ) :=
  fun _ _ hv _ ↦ hmono (liftNextCost_mono fun x _ ↦ hv x) _
/-- `transitionRiskMap ρ ht₁ ht θ` inherits the atomic support property from stage `t` of `ρ`. -/
theorem hasSupportPropertyMap_transitionRiskMap [MeasurableSingletonClass X]
    [MeasurableSingletonClass Θ] [Nonempty X] {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (hsupp : HasSupportPropertyCondFilter (ρ ⟨t, ⟨ht₁, ht.le⟩⟩))
    (θ : Θ) : HasSupportPropertyMap (transitionRiskMap ρ ht₁ ht θ) := fun v ν ↦ by
  refine congr_of_hasSupportPropertyCondFilter hsupp
    (restrictSeqToSupp_eq_of_eq_on_suppProj fun s ⟨xs, θ'⟩ hp ↦ ?_)
  by_cases hs : s.val = t + 1
  · simp only [liftNextCost_def, dite_eq_left hs]; rw [suppProj_def] at hp
    rcases hp with ⟨⟨zs, θ''⟩, hmem, heq⟩; rw [liftFirstStepJointProb_def] at hmem
    have hpref : tailPrefixIoc s.2.2 zs = xs := (Prod.mk.injEq .. ▸ heq).1
    have hzs := ((mem_atomSupp_diracSemidirectProb_iff θ _ (zs, θ'')).mp hmem).2
    let x := headIoc (hs ▸ Nat.lt_succ_self t) xs
    have hf : Measurable fun x' : X ↦ consIoc x' (Classical.arbitrary (TailPath X (t + 1) T)) :=
      measurable_consIoc measurable_id measurable_const
    have hx_ne : (ν : Measure X) {x} ≠ 0 := fun hx0 ↦ hzs <| by
      refine measure_mono_null (t := headIoc ht ⁻¹' {x})
        (fun ys hys ↦ by simp [Set.mem_singleton_iff.mp hys, x, ← hpref]) ?_
      rw [Kernel.const_apply, ProbabilityMeasure.map_apply' ν hf.aemeasurable
        (measurable_headIoc ht (measurableSet_singleton x))]
      rwa [show ((fun x' ↦ consIoc x' _) ⁻¹' (headIoc ht ⁻¹' {x})) = {x} by
        ext; simp [headIoc_consIoc]]
    exact (Set.indicator_of_mem ((mem_atomSupp_iff ν x).mpr hx_ne) v).symm
  · simp [hs]
private theorem condRiskFilter_liftInitCost_sliceTailProb [MeasurableSingletonClass Θ] [Nonempty X]
    {t T : ℕ} (ht : t < T) {ρ_next : CondRiskFilter X Θ (t + 1) T}
    (hnorm : IsNormalizedCondFilter ρ_next) (htrans : IsTranslationInvariantCondFilter ρ_next)
    (hsupp : HasSupportPropertyCondFilter ρ_next) (U : Θ → ℝ) (θ : Θ)
    (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] (x : X) :
    ρ_next (liftInitCost (t + 1) T U) (sliceTailProb ht (diracSemidirectProb θ κ) x) = U θ := by
  have heq : sliceTailProb ht (diracSemidirectProb θ κ) x = diracSemidirectProb θ
      (Kernel.const Θ (sliceProb ht (κ θ).toProbabilityMeasure x : Measure _)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [sliceTailProb_diracSemidirectProb_toMeasure, diracSemidirectProb_toMeasure,
      Kernel.const_apply]
  rw [heq]; exact condRiskFilter_liftInitCost_diracSemidirectProb ht hnorm htrans hsupp U θ _
section WithCountableTheta
variable [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X]
@[simp, grind =] theorem firstStepCondProb_liftFirstStepJointProb {t T : ℕ} (ht : t < T) (θ : Θ)
    (ν : ProbabilityMeasure X) : firstStepCondProb ht (liftFirstStepJointProb t T θ ν) θ = ν := by
  apply ProbabilityMeasure.toMeasure_injective; ext s hs
  have hf : Measurable fun x : X ↦ consIoc x (Classical.arbitrary (TailPath X (t + 1) T)) :=
    measurable_consIoc measurable_id measurable_const
  rw [liftFirstStepJointProb_def, firstStepCondProb_diracSemidirectProb, ProbabilityMeasure.coe_mk,
    Measure.map_apply (measurable_headIoc ht) hs, Kernel.const_apply,
    ProbabilityMeasure.map_apply' ν hf.aemeasurable (measurable_headIoc ht hs)]
  simp [Set.preimage_preimage, headIoc_consIoc]
/-- Dynamic conditional time consistency of a dynamic risk filter `ρ`. -/
def IsTimeConsistentFilter {T : ℕ} (ρ : DynamicRiskFilter X Θ T) : Prop :=
  ∀ ⦃t : ℕ⦄ (ht₁ : 1 ≤ t) (ht : t < T) (P Q : TailJointProb X Θ t T),
    (∀ θ, firstStepCondProb ht P θ = firstStepCondProb ht Q θ) → ∀ Z W,
    (∀ θ x, ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq Z x)
        (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) ≤
      ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq W x)
        (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta Q)) x)) → ∀ f_t θ,
    ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t Z) (diracSemidirectProb θ (condKernelTheta P)) ≤
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t W) (diracSemidirectProb θ (condKernelTheta Q))
@[simp, grind =] theorem isTimeConsistentFilter_iff {T : ℕ} {ρ : DynamicRiskFilter X Θ T} :
    IsTimeConsistentFilter ρ ↔ ∀ ⦃t : ℕ⦄ (ht₁ : 1 ≤ t) (ht : t < T) (P Q : TailJointProb X Θ t T),
      (∀ θ, firstStepCondProb ht P θ = firstStepCondProb ht Q θ) → ∀ Z W,
      (∀ θ x, ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq Z x)
          (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) ≤
        ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq W x)
          (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta Q)) x)) → ∀ f_t θ,
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t Z) (diracSemidirectProb θ (condKernelTheta P)) ≤
        ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t W) (diracSemidirectProb θ (condKernelTheta Q)) :=
  Iff.rfl
private theorem eq_of_isTimeConsistentFilter {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    (htc : IsTimeConsistentFilter ρ) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T)
    {P Q : TailJointProb X Θ t T} (hstep : ∀ θ, firstStepCondProb ht P θ = firstStepCondProb ht Q θ)
    {Z W : CondCostSeq X Θ t T} (hslice : ∀ θ x,
      ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq Z x)
          (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) =
        ρ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq W x)
          (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta Q)) x)) (f_t : Θ → ℝ) (θ : Θ) :
    ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t Z) (diracSemidirectProb θ (condKernelTheta P)) =
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (replaceInitCost f_t W) (diracSemidirectProb θ (condKernelTheta Q)) :=
  le_antisymm (htc ht₁ ht P Q hstep Z W (fun θ' x ↦ (hslice θ' x).le) f_t θ)
    (htc ht₁ ht Q P (fun θ' ↦ (hstep θ').symm) W Z (fun θ' x ↦ (hslice θ' x).ge) f_t θ)
/-- Fixed-`θ` reduction of `ρ_t (0, w, 0, …) (δ_θ ⊛ P_{·|Θ})` to `firstStepCondProb` and `w · θ`. -/
theorem condRiskFilter_liftNextCost_congr {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    (hnorm : IsNormalizedFilter ρ) (htrans : IsTranslationInvariantFilter ρ)
    (hsupp : HasSupportPropertyFilter ρ) (htc : IsTimeConsistentFilter ρ) {t : ℕ} (ht₁ : 1 ≤ t)
    (ht : t < T) (θ : Θ) {w₁ w₂ : X → Θ → ℝ} (hw : ∀ x : X, w₁ x θ = w₂ x θ)
    {P Q : TailJointProb X Θ t T} (hPQ : firstStepCondProb ht P θ = firstStepCondProb ht Q θ) :
    ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T w₁) (diracSemidirectProb θ (condKernelTheta P)) =
      ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T w₂) (diracSemidirectProb θ (condKernelTheta Q)) := by
  have hstep (θ' : Θ) : firstStepCondProb ht (diracSemidirectProb θ (condKernelTheta P)) θ' =
      firstStepCondProb ht (diracSemidirectProb θ (condKernelTheta Q)) θ' := by
    by_cases hθ' : θ' = θ
    · rw [hθ', firstStepCondProb_diracSemidirectProb_condKernelTheta_self,
        firstStepCondProb_diracSemidirectProb_condKernelTheta_self, hPQ]
    · have h0 (R : TailJointProb X Θ t T) :
          (marginalTheta (diracSemidirectProb θ (condKernelTheta R)) : Measure Θ) {θ'} = 0 :=
        not_not.mp fun hne ↦ hθ' (by simpa using (mem_atomSupp_iff _ θ').mpr hne)
      rw [firstStepCondProb_def, firstStepCondProb_def, condProbTheta_eq_of_eq_zero (h0 P),
        condProbTheta_eq_of_eq_zero (h0 Q)]
  let inext : Set.Icc 1 T := ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
  have h1 := eq_of_isTimeConsistentFilter htc ht₁ ht hstep
    (Z := liftNextCost t T w₁) (W := liftNextCost t T w₁) (fun θ' x ↦ by
      simp only [sliceCostSeq_liftNextCost]
      rw [condRiskFilter_liftInitCost_sliceTailProb ht (hnorm inext) (htrans inext) (hsupp inext),
        condRiskFilter_liftInitCost_sliceTailProb ht (hnorm inext) (htrans inext) (hsupp inext)])
    (headCostFun ht.le (liftNextCost t T w₁)) θ
  rw [replaceInitCost_headCostFun ht.le, diracSemidirectProb_condKernelTheta_self,
    diracSemidirectProb_condKernelTheta_self] at h1
  refine h1.trans (congr_of_hasSupportPropertyCondFilter (hsupp _) ?_)
  exact restrictSeqToSupp_diracSemidirectProb_congr_theta θ (condKernelTheta Q) fun s _ ↦ by
    by_cases hs : s.val = t + 1 <;> simp [liftNextCost_def, hs, hw]
/-- Representation of `ρ_t (0, w, 0, …, 0) (δ_θ ⊛ P_{·|Θ})` via `transitionRiskMap`. -/
theorem condRiskFilter_liftNextCost_eq_transitionRiskMap {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    (hnorm : IsNormalizedFilter ρ) (htrans : IsTranslationInvariantFilter ρ)
    (hsupp : HasSupportPropertyFilter ρ) (htc : IsTimeConsistentFilter ρ)
    {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) (w : X → Θ → ℝ) (P : TailJointProb X Θ t T) :
    ρ ⟨t, ⟨ht₁, ht.le⟩⟩ (liftNextCost t T w) (diracSemidirectProb θ (condKernelTheta P)) =
      transitionRiskMap ρ ht₁ ht θ (fun x ↦ w x θ) (firstStepCondProb ht P θ) := by
  have hQ : liftFirstStepJointProb t T θ (firstStepCondProb ht P θ) = diracSemidirectProb θ
      (condKernelTheta (liftFirstStepJointProb t T θ (firstStepCondProb ht P θ))) := by
    rw [liftFirstStepJointProb_def, diracSemidirectProb_condKernelTheta_self]
  rw [transitionRiskMap_apply, hQ]
  exact condRiskFilter_liftNextCost_congr hnorm htrans hsupp htc ht₁ ht θ
    (w₁ := w) (w₂ := fun x _ ↦ w x θ) (fun _ ↦ rfl)
    (firstStepCondProb_liftFirstStepJointProb ht θ (firstStepCondProb ht P θ)).symm
/-- Backward-recursive dynamic risk filter constructed from `ρHat` and `σ`. -/
def mkDynamicRiskFilter {T : ℕ} (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (t : Set.Icc 1 T)
    (Z : CondCostSeq X Θ t.val T) (P : TailJointProb X Θ t.val T) : ℝ :=
  if ht : t.val < T then
    ρHat t (fun θ ↦ headCostFun t.2.2 Z θ + σ ⟨t.val, ⟨t.2.1, ht⟩⟩ θ
      (fun x ↦ mkDynamicRiskFilter ρHat σ ⟨t.val + 1, ⟨Nat.le_add_left 1 t.val, ht⟩⟩
        (sliceCostSeq Z x) (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x))
      (firstStepCondProb ht P θ)) (marginalTheta P)
  else ρHat t (headCostFun t.2.2 Z) (marginalTheta P)
termination_by T - t.val
@[simp, grind =] theorem mkDynamicRiskFilter_terminal {T : ℕ} (h : T ∈ Set.Icc 1 T)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (Z : CondCostSeq X Θ T T) (P : TailJointProb X Θ T T) :
    mkDynamicRiskFilter ρHat σ ⟨T, h⟩ Z P =
      ρHat ⟨T, h⟩ (headCostFun le_rfl Z) (marginalTheta P) := by
  rw [mkDynamicRiskFilter, dite_eq_right (lt_irrefl T)]
@[simp, grind =] theorem mkDynamicRiskFilter_lt {t T : ℕ} (h : t ∈ Set.Icc 1 T) (ht : t < T)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (Z : CondCostSeq X Θ t T) (P : TailJointProb X Θ t T) :
    mkDynamicRiskFilter ρHat σ ⟨t, h⟩ Z P =
      ρHat ⟨t, h⟩ (fun θ ↦ headCostFun h.2 Z θ + σ ⟨t, ⟨h.1, ht⟩⟩ θ
        (fun x ↦ mkDynamicRiskFilter ρHat σ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
          (sliceCostSeq Z x) (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x))
        (firstStepCondProb ht P θ)) (marginalTheta P) := by
  conv_lhs => rw [mkDynamicRiskFilter]
  exact dite_eq_left ht
/-- Evaluation of `mkDynamicRiskFilter` on `diracSemidirectProb θ κ` for `1 ≤ t < T`. -/
theorem mkDynamicRiskFilter_lt_diracSemidirectProb {t T : ℕ} (h : t ∈ Set.Icc 1 T) (ht : t < T)
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (hρHat_norm : IsNormalizedMap (ρHat ⟨t, h⟩))
    (hρHat_trans : IsTranslationInvariantMap (ρHat ⟨t, h⟩))
    (hρHat_supp : HasSupportPropertyMap (ρHat ⟨t, h⟩))
    (Z : CondCostSeq X Θ t T) (θ : Θ) (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] :
    mkDynamicRiskFilter ρHat σ ⟨t, h⟩ Z (diracSemidirectProb θ κ) =
      headCostFun h.2 Z θ + σ ⟨t, ⟨h.1, ht⟩⟩ θ
        (fun x ↦ mkDynamicRiskFilter ρHat σ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
          (sliceCostSeq Z x) (sliceTailProb ht (diracSemidirectProb θ κ) x))
        (firstStepCondProb ht (diracSemidirectProb θ κ) θ) := by
  rw [mkDynamicRiskFilter_lt h ht, marginalTheta_diracSemidirectProb,
    apply_diracProb_of_regularMap hρHat_norm hρHat_trans hρHat_supp,
    diracSemidirectProb_condKernelTheta_self]
private theorem isNormalizedCondFilter_mkDynamicRiskFilter_of_ge {T : ℕ}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    (hρHat : ∀ i, IsNormalizedMap (ρHat i)) {t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (hσ : ∀ (j : Set.Ico 1 T) (θ : Θ), t ≤ j.val → IsNormalizedMap (σ j θ)) :
    IsNormalizedCondFilter (mkDynamicRiskFilter ρHat σ ⟨t, ⟨ht₁, htT⟩⟩) := by
  induction hk : T - t generalizing t with
  | zero =>
    obtain rfl : t = T := by omega
    intro P; rw [mkDynamicRiskFilter_terminal ⟨ht₁, htT⟩, headCostFun_zero]; exact hρHat _ _
  | succ k ih =>
    have ht : t < T := by omega
    intro P; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht, ← hρHat ⟨t, ⟨ht₁, htT⟩⟩ (marginalTheta P)]
    have hn_next := ih (Nat.le_add_left 1 t) ht (fun j θ hj ↦ hσ j θ (by omega)) (by omega)
    congr 1; ext θ; rw [headCostFun_zero, Pi.zero_apply, zero_add,
      ← hσ ⟨t, ⟨ht₁, ht⟩⟩ θ le_rfl (firstStepCondProb ht P θ)]
    congr 1; ext x; rw [sliceCostSeq_zero]; exact hn_next _
private theorem isTranslationInvariantFilter_mkDynamicRiskFilter {T : ℕ}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (hρHat : ∀ i, IsTranslationInvariantMap (ρHat i)) :
    IsTranslationInvariantFilter (mkDynamicRiskFilter ρHat σ) := by
  rintro ⟨t, ht₁, htT⟩; by_cases ht : t < T
  · intro V Z P; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht, mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht]
    simpa [add_assoc] using hρHat ⟨t, ⟨ht₁, htT⟩⟩ V _ _
  · obtain rfl : t = T := by omega
    intro V Z P; rw [mkDynamicRiskFilter_terminal ⟨ht₁, htT⟩,
      mkDynamicRiskFilter_terminal ⟨ht₁, htT⟩, headCostFun_addInitConst]
    exact hρHat ⟨t, ⟨ht₁, htT⟩⟩ V _ _
/-- Sufficiency direction of the recursive structure theorem for `mkDynamicRiskFilter`. -/
theorem isRegular_mkDynamicRiskFilter [Countable X] [MeasurableSingletonClass X] {T : ℕ}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    (hρHat : ∀ i, IsNormalizedMap (ρHat i) ∧ IsMonotonicMap (ρHat i) ∧
      IsTranslationInvariantMap (ρHat i) ∧ HasSupportPropertyMap (ρHat i))
    (hσ : ∀ j θ, IsNormalizedMap (σ j θ) ∧ IsMonotonicMap (σ j θ) ∧ HasSupportPropertyMap (σ j θ)) :
    IsNormalizedFilter (mkDynamicRiskFilter ρHat σ) ∧
      IsMonotonicFilter (mkDynamicRiskFilter ρHat σ) ∧
      IsTranslationInvariantFilter (mkDynamicRiskFilter ρHat σ) ∧
      HasSupportPropertyFilter (mkDynamicRiskFilter ρHat σ) ∧
      IsParameterConsistentFilter (mkDynamicRiskFilter ρHat σ) ∧
      IsTimeConsistentFilter (mkDynamicRiskFilter ρHat σ) := by
  let ρ := mkDynamicRiskFilter ρHat σ
  have hstage {t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T) : IsMonotonicCondFilter (ρ ⟨t, ⟨ht₁, htT⟩⟩) ∧
      HasSupportPropertyCondFilter (ρ ⟨t, ⟨ht₁, htT⟩⟩) ∧
      IsParameterConsistentCondFilter (ρ ⟨t, ⟨ht₁, htT⟩⟩) := by
    induction hk : T - t generalizing t with
    | zero =>
      obtain rfl : t = T := by omega
      rw [show ρ ⟨t, ⟨ht₁, htT⟩⟩ = terminalCondFilterOfMarginal (X := X) t (ρHat ⟨t, ⟨ht₁, htT⟩⟩)
        by ext Z P; exact mkDynamicRiskFilter_terminal ⟨ht₁, htT⟩ ρHat σ Z P]
      obtain ⟨hn, hm, htr, hs⟩ := hρHat ⟨t, ⟨ht₁, htT⟩⟩
      have hreg := isRegular_terminalCondFilterOfMarginal (X := X) t hn hm htr hs
      exact ⟨hreg.2.1, hreg.2.2.2.1, hreg.2.2.2.2⟩
    | succ k ih =>
      have ht : t < T := by omega
      obtain ⟨hm_next, hs_next, _⟩ := ih (Nat.le_add_left 1 t) ht (by omega)
      obtain ⟨hn_hat, hm_hat, htr_hat, hs_hat⟩ := hρHat ⟨t, ⟨ht₁, htT⟩⟩
      refine ⟨fun Z W hZW P ↦ ?_, fun Z P ↦ ?_, fun Z W P Q hmarg hθ ↦ ?_⟩
      · dsimp only [ρ]; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht,
          mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht]
        exact hm_hat (fun θ ↦ add_le_add (headCostFun_mono htT hZW θ)
          ((hσ ⟨t, ⟨ht₁, ht⟩⟩ θ).2.1 (fun x ↦ hm_next (sliceCostSeq_mono hZW x) _) _)) _
      · dsimp only [ρ]; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht,
          mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht]
        refine congr_of_hasSupportPropertyMap hs_hat fun θ hθ ↦ ?_
        have hhead : headCostFun htT Z θ = headCostFun htT (restrictSeqToSupp P Z) θ := by
          rw [headCostFun_apply, headCostFun_apply, restrictSeqToSupp_apply,
            Set.indicator_of_mem ((mem_suppProj_self_iff htT P θ).mpr hθ)]
        rw [hhead]; exact congrArg (headCostFun htT (restrictSeqToSupp P Z) θ + ·)
          (congr_of_hasSupportPropertyMap (hσ ⟨t, ⟨ht₁, ht⟩⟩ θ).2.2 fun x hx ↦
            (congr_of_hasSupportPropertyCondFilter hs_next
              (restrictSeqToSupp_sliceCostSeq_restrictSeqToSupp ht hθ hx Z)).symm)
      · dsimp only [ρ]; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht,
          mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht, hmarg]
        refine hm_hat (fun θ ↦ ?_) (marginalTheta Q)
        simpa only [ρ, mkDynamicRiskFilter_lt_diracSemidirectProb ⟨ht₁, htT⟩ ht σ
            hn_hat htr_hat hs_hat,
          firstStepCondProb_diracSemidirectProb_condKernelTheta_self] using hθ θ
  refine ⟨fun i ↦ isNormalizedCondFilter_mkDynamicRiskFilter_of_ge (fun i ↦ (hρHat i).1)
      i.2.1 i.2.2 (fun j θ _ ↦ (hσ j θ).1), fun i ↦ (hstage i.2.1 i.2.2).1,
    isTranslationInvariantFilter_mkDynamicRiskFilter σ (fun i ↦ (hρHat i).2.2.1),
    fun i ↦ (hstage i.2.1 i.2.2).2.1, fun i ↦ (hstage i.2.1 i.2.2).2.2, ?_⟩
  intro t ht₁ ht P Q hstep Z W hslice f_t θ
  obtain ⟨hn_hat, _, htr_hat, hs_hat⟩ := hρHat ⟨t, ⟨ht₁, ht.le⟩⟩
  rw [mkDynamicRiskFilter_lt_diracSemidirectProb ⟨ht₁, ht.le⟩ ht σ hn_hat htr_hat hs_hat,
    mkDynamicRiskFilter_lt_diracSemidirectProb ⟨ht₁, ht.le⟩ ht σ hn_hat htr_hat hs_hat]
  simp only [headCostFun_replaceInitCost ht.le, sliceCostSeq_replaceInitCost,
    firstStepCondProb_diracSemidirectProb_condKernelTheta_self, hstep θ]
  exact add_le_add le_rfl ((hσ ⟨t, ⟨ht₁, ht⟩⟩ θ).2.1 (fun x ↦ hslice θ x) _)
/-- `transitionRiskMap` of `mkDynamicRiskFilter ρHat σ` recovers `σ` at stage `t`. -/
theorem transitionRiskMap_mkDynamicRiskFilter {T : ℕ} {ρHat : Set.Icc 1 T → MarginalRiskMap Θ}
    {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    (hρHat : ∀ i, IsNormalizedMap (ρHat i) ∧ IsTranslationInvariantMap (ρHat i) ∧
      HasSupportPropertyMap (ρHat i)) {t : ℕ} (ht₁ : 1 ≤ t) (ht : t < T)
    (hσ : ∀ (j : Set.Ico 1 T) (θ : Θ), t < j.val → IsNormalizedMap (σ j θ)) (θ : Θ) :
    transitionRiskMap (mkDynamicRiskFilter ρHat σ) ht₁ ht θ = σ ⟨t, ⟨ht₁, ht⟩⟩ θ := by
  have hn_next := isNormalizedCondFilter_mkDynamicRiskFilter_of_ge (σ := σ)
    (fun i ↦ (hρHat i).1) (Nat.le_add_left 1 t) ht fun j θ' hj ↦ hσ j θ' (by omega)
  have htrans := isTranslationInvariantFilter_mkDynamicRiskFilter σ (fun i ↦ (hρHat i).2.1)
  obtain ⟨hn_hat, htr_hat, hs_hat⟩ := hρHat ⟨t, ⟨ht₁, ht.le⟩⟩
  ext v ν; rw [transitionRiskMap_apply, liftFirstStepJointProb_def,
    mkDynamicRiskFilter_lt_diracSemidirectProb ⟨ht₁, ht.le⟩ ht σ hn_hat htr_hat hs_hat,
    headCostFun_liftNextCost ht.le, Pi.zero_apply, zero_add, ← liftFirstStepJointProb_def,
    firstStepCondProb_liftFirstStepJointProb]
  congr 1; ext x; rw [sliceCostSeq_liftNextCost]
  exact condRiskFilter_liftInitCost_const ht hn_next (htrans _) (v x) _
/-- Complete recursive structure characterization of dynamic risk filters. -/
theorem dynamicRiskFilter_structure_iff [Countable X] [MeasurableSingletonClass X] {T : ℕ}
    (ρ : DynamicRiskFilter X Θ T) :
    (IsNormalizedFilter ρ ∧ IsMonotonicFilter ρ ∧ IsTranslationInvariantFilter ρ ∧
      HasSupportPropertyFilter ρ ∧ IsParameterConsistentFilter ρ ∧ IsTimeConsistentFilter ρ) ↔
      ∃ (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X),
        (∀ i, IsNormalizedMap (ρHat i) ∧ IsMonotonicMap (ρHat i) ∧
          IsTranslationInvariantMap (ρHat i) ∧ HasSupportPropertyMap (ρHat i)) ∧
        (∀ j : Set.Ico 1 T, σ j = transitionRiskMap ρ j.2.1 j.2.2) ∧
        (∀ j θ, IsNormalizedMap (σ j θ) ∧ IsMonotonicMap (σ j θ) ∧
          HasSupportPropertyMap (σ j θ)) ∧
        ρ = mkDynamicRiskFilter ρHat σ := by
  constructor
  · rintro ⟨hnorm, hmono, htrans, hsupp, hparam, htc⟩
    let ρHat : Set.Icc 1 T → MarginalRiskMap Θ := fun i ↦ marginalRiskMap i.val T (ρ i)
    let σ : Set.Ico 1 T → Θ → TransitionRiskMap X := fun j ↦ transitionRiskMap ρ j.2.1 j.2.2
    refine ⟨ρHat, σ, fun i ↦ ⟨isNormalizedMap_marginalRiskMap (hnorm i),
        isMonotonicMap_marginalRiskMap (hmono i),
        isTranslationInvariantMap_marginalRiskMap i.2.2 (htrans i),
        hasSupportPropertyMap_marginalRiskMap i.2.2 (hsupp i)⟩, fun _ ↦ rfl,
      fun j θ ↦ ⟨isNormalizedMap_transitionRiskMap j.2.1 j.2.2 (hnorm _) θ,
        isMonotonicMap_transitionRiskMap j.2.1 j.2.2 (hmono _) θ,
        hasSupportPropertyMap_transitionRiskMap j.2.1 j.2.2 (hsupp _) θ⟩, ?_⟩
    have hrec {t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T) :
        ρ ⟨t, ⟨ht₁, htT⟩⟩ = mkDynamicRiskFilter ρHat σ ⟨t, ⟨ht₁, htT⟩⟩ := by
      induction hk : T - t generalizing t with
      | zero =>
        obtain rfl : t = T := by omega
        ext Z P; rw [mkDynamicRiskFilter_terminal ⟨ht₁, htT⟩]
        simpa [ρHat] using (marginalRiskMap_terminal_eq (ρ ⟨t, ⟨ht₁, htT⟩⟩) Z P).symm
      | succ k ih =>
        have ht : t < T := by omega
        let it : Set.Icc 1 T := ⟨t, ⟨ht₁, htT⟩⟩
        let inext : Set.Icc 1 T := ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩
        ext Z P; rw [mkDynamicRiskFilter_lt ⟨ht₁, htT⟩ ht,
          ← ih (Nat.le_add_left 1 t) ht (by omega),
          marginalRiskMap_disintegration htT (hparam it) (hnorm it) (htrans it) (hsupp it) Z P]
        dsimp only [ρHat, σ, it]; congr 1; ext θ
        let w : X → Θ → ℝ := fun x θ' ↦ ρ inext (sliceCostSeq Z x)
          (sliceTailProb ht (diracSemidirectProb θ' (condKernelTheta P)) x)
        have htc_eq := eq_of_isTimeConsistentFilter htc ht₁ ht (P := P) (Q := P) (fun _ ↦ rfl)
          (Z := Z) (W := liftNextCost t T w) (fun θ' x ↦ by
            rw [sliceCostSeq_liftNextCost,
              condRiskFilter_liftInitCost_sliceTailProb ht (hnorm inext) (htrans inext)
                (hsupp inext)]) (headCostFun ht.le Z) θ
        rw [replaceInitCost_headCostFun ht.le Z] at htc_eq; refine htc_eq.trans ?_
        rw [congr_of_hasSupportPropertyCondFilter (hsupp it)
          (restrictSeqToSupp_diracSemidirectProb_congr_theta θ (condKernelTheta P)
            (W := addInitConst (headCostFun ht.le Z θ) (liftNextCost t T w)) fun s _ ↦ by
              dsimp only [it]; by_cases hs : s.val = t
              · simp [replaceInitCost_def, addInitConst_def, liftNextCost_def, hs]
              · simp [hs]), htrans it,
          condRiskFilter_liftNextCost_eq_transitionRiskMap hnorm htrans hsupp htc ht₁ ht θ w P]
    ext i Z P; exact congrFun (congrFun (hrec i.2.1 i.2.2) Z) P
  · rintro ⟨ρHat, σ, hρHat, _, hσ, rfl⟩; exact isRegular_mkDynamicRiskFilter hρHat hσ
end WithCountableTheta
end TimeConsistencyAndStructure

/-! ### 5. Structure Theorem Errata Counterexamples -/

section Counterexamples
private def IsRegularSingleMap {α : Type*} [MeasurableSpace α]
    (r : (α → ℝ) → ProbabilityMeasure α → ℝ) : Prop :=
  IsNormalizedMap r ∧ IsMonotonicMap r ∧ IsTranslationInvariantMap r ∧ HasSupportPropertyMap r
private theorem indicator_atomSupp_ae_eq {α : Type*} [Countable α] [MeasurableSpace α]
    (μ : ProbabilityMeasure α) (f : α → ℝ) :
    (atomSupp μ).indicator f =ᵐ[(μ : Measure α)] f :=
  ae_iff_of_countable.mpr fun a ha ↦ Set.indicator_of_mem ((mem_atomSupp_iff μ a).mpr ha) f
private theorem exists_abs_le_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ M : ℝ, ∀ a : α, |f a| ≤ M :=
  let ⟨M, hM⟩ := (Set.toFinite (Set.range fun a ↦ |f a|)).bddAbove; ⟨M, fun a ↦ hM ⟨a, rfl⟩⟩
private theorem isRegularMap_integral_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    IsRegularSingleMap (fun f (μ : ProbabilityMeasure α) ↦ ∫ a, f a ∂(μ : Measure α)) :=
  ⟨fun _ ↦ by simp, fun _ _ hfg _ ↦ integral_mono .of_finite .of_finite hfg,
    fun V _ _ ↦ by dsimp only; rw [integral_add (integrable_const V) .of_finite, integral_const,
      probReal_univ, one_smul],
    fun f μ ↦ (integral_congr_ae (indicator_atomSupp_ae_eq μ f)).symm⟩
private theorem isRegularMap_entropicRisk_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {γ : ℝ} (hγ : 0 < γ) :
    IsRegularSingleMap (fun f (μ : ProbabilityMeasure α) ↦ entropicRisk (μ : Measure α) γ f) :=
  ⟨fun μ ↦ entropicRisk_zero (μ : Measure α) γ,
    fun f g hfg _ ↦ entropicRisk_mono hγ .of_discrete (exists_abs_le_of_finite f)
      .of_discrete (exists_abs_le_of_finite g) hfg,
    fun V f _ ↦ by dsimp only; rw [show (fun a : α ↦ V + f a) = fun a ↦ f a + V from
      funext fun _ ↦ add_comm _ _, entropicRisk_add_const hγ .of_discrete
      (exists_abs_le_of_finite f) V, add_comm],
    fun f μ ↦ (entropicRisk_congr_ae (indicator_atomSupp_ae_eq μ f)).symm⟩
private theorem transitionRiskMap_mkTwoStage {ρHat : Set.Icc 1 2 → MarginalRiskMap (Fin 2)}
    {σ : Set.Ico 1 2 → Fin 2 → TransitionRiskMap (Fin 2)}
    (hρHat : ∀ i, IsNormalizedMap (ρHat i) ∧ IsTranslationInvariantMap (ρHat i) ∧
      HasSupportPropertyMap (ρHat i)) (θ : Fin 2) :
    transitionRiskMap (mkDynamicRiskFilter ρHat σ) le_rfl (by decide) θ =
      σ ⟨1, by decide⟩ θ :=
  transitionRiskMap_mkDynamicRiskFilter hρHat le_rfl (by decide)
    (fun j _ hj ↦ by have := j.2.2; omega) θ
/-- Counterexample to `θ`-independence of transition risk mappings (`T = 2`, `X = Θ = Fin 2`). -/
theorem exists_regularFilter_no_thetaIndep_transitionRiskMap :
    ∃ ρ : DynamicRiskFilter (Fin 2) (Fin 2) 2,
      IsNormalizedFilter ρ ∧ IsMonotonicFilter ρ ∧ IsTranslationInvariantFilter ρ ∧
      HasSupportPropertyFilter ρ ∧ IsParameterConsistentFilter ρ ∧ IsTimeConsistentFilter ρ ∧
      (∀ θ, IsTranslationInvariantMap (transitionRiskMap ρ le_rfl (by decide) θ)) ∧
      (¬ ∃ σ₀, ∀ θ : Fin 2, transitionRiskMap ρ le_rfl (by decide) θ = σ₀) ∧
      (¬ ∃ ρHat σ₀, (∀ i, IsNormalizedMap (ρHat i) ∧ IsTranslationInvariantMap (ρHat i) ∧
          HasSupportPropertyMap (ρHat i)) ∧ ρ = mkDynamicRiskFilter ρHat (fun _ _ ↦ σ₀)) := by
  let ρHat : Set.Icc 1 2 → MarginalRiskMap (Fin 2) := fun _ f ξ ↦ ∫ θ, f θ ∂(ξ : Measure (Fin 2))
  let σ : Set.Ico 1 2 → Fin 2 → TransitionRiskMap (Fin 2) :=
    fun _ θ v ν ↦ entropicRisk (ν : Measure (Fin 2)) (if θ = 0 then 1 else 2) v
  let ρ := mkDynamicRiskFilter ρHat σ
  have hρHat (_ : Set.Icc 1 2) := isRegularMap_integral_of_finite (α := Fin 2)
  have hσ_full (j : Set.Ico 1 2) (θ : Fin 2) : IsRegularSingleMap (σ j θ) :=
    isRegularMap_entropicRisk_of_finite (by split_ifs <;> norm_num)
  obtain ⟨hn, hm, htr, hs, hp, htc⟩ := isRegular_mkDynamicRiskFilter hρHat
    (fun j θ ↦ ⟨(hσ_full j θ).1, (hσ_full j θ).2.1, (hσ_full j θ).2.2.2⟩)
  have hrec (θ : Fin 2) := transitionRiskMap_mkTwoStage (σ := σ)
    (fun i ↦ ⟨(hρHat i).1, (hρHat i).2.2.1, (hρHat i).2.2.2⟩) θ
  have hne : transitionRiskMap ρ le_rfl (by decide) 0 ≠
      transitionRiskMap ρ le_rfl (by decide) 1 := by
    rw [hrec 0, hrec 1]; intro heq
    have hv := congrFun (congrFun heq (fun i : Fin 2 ↦ (i.val : ℝ)))
      ⟨uniformOn (Set.univ : Set (Fin 2)), inferInstance⟩
    dsimp only [σ] at hv; simp only [↓reduceIte, one_ne_zero, ProbabilityMeasure.coe_mk] at hv
    have h2 : entropicRisk (uniformOn (Set.univ : Set (Fin 2))) 1
        ((2 : ℝ) • fun i : Fin 2 ↦ (i.val : ℝ)) =
        2 * entropicRisk (uniformOn (Set.univ : Set (Fin 2))) 2 (fun i : Fin 2 ↦ (i.val : ℝ)) := by
      rw [entropicRisk_apply, entropicRisk_apply, show (fun ω : Fin 2 ↦
        Real.exp (1 * (((2 : ℝ) • fun i : Fin 2 ↦ (i.val : ℝ)) ω))) =
        fun ω ↦ Real.exp (2 * (ω.val : ℝ)) by ext; simp]; ring
    have hlt := two_mul_entropicRisk_lt_entropicRisk_two_smul; dsimp only at hlt; linarith
  refine ⟨ρ, hn, hm, htr, hs, hp, htc, fun θ ↦ (hrec θ).symm ▸ (hσ_full ⟨1, by decide⟩ θ).2.2.1,
    fun ⟨σ₀, hσ₀⟩ ↦ hne ((hσ₀ 0).trans (hσ₀ 1).symm), fun ⟨ρHat', σ₀, hρHat', h⟩ ↦ ?_⟩
  have hrec' (θ : Fin 2) : transitionRiskMap ρ le_rfl (by decide) θ = σ₀ :=
    h ▸ transitionRiskMap_mkTwoStage hρHat' θ
  exact hne ((hrec' 0).trans (hrec' 1).symm)
/-- Counterexample to translation invariance of transition risk mappings (`T = 2`, `Fin 2`). -/
theorem exists_regularFilter_not_translationInvariant_transitionRiskMap :
    ∃ (ρ : DynamicRiskFilter (Fin 2) (Fin 2) 2) (σ₀ : TransitionRiskMap (Fin 2)),
      IsNormalizedFilter ρ ∧ IsMonotonicFilter ρ ∧ IsTranslationInvariantFilter ρ ∧
      HasSupportPropertyFilter ρ ∧ IsParameterConsistentFilter ρ ∧ IsTimeConsistentFilter ρ ∧
      (∀ θ : Fin 2, transitionRiskMap ρ le_rfl (by decide) θ = σ₀) ∧
      ¬ IsTranslationInvariantMap σ₀ := by
  let ρHat : Set.Icc 1 2 → MarginalRiskMap (Fin 2) := fun _ f ξ ↦ ∫ θ, f θ ∂(ξ : Measure (Fin 2))
  let σ₀ : TransitionRiskMap (Fin 2) := fun v ν ↦ (1 / 2 : ℝ) * ∫ x, v x ∂(ν : Measure (Fin 2))
  have hρHat (_ : Set.Icc 1 2) := isRegularMap_integral_of_finite (α := Fin 2)
  obtain ⟨_, hm_int, _, hs_int⟩ := isRegularMap_integral_of_finite (α := Fin 2)
  have hσ₀ : IsNormalizedMap σ₀ ∧ IsMonotonicMap σ₀ ∧ HasSupportPropertyMap σ₀ :=
    ⟨fun _ ↦ by simp [σ₀], fun _ _ hv ν ↦ mul_le_mul_of_nonneg_left (hm_int hv ν) (by norm_num),
      fun v ν ↦ congrArg ((1 / 2 : ℝ) * ·) (hs_int v ν)⟩
  obtain ⟨hn, hm, htr, hs, hp, htc⟩ := isRegular_mkDynamicRiskFilter hρHat (fun _ _ ↦ hσ₀)
  refine ⟨_, σ₀, hn, hm, htr, hs, hp, htc, fun θ ↦ transitionRiskMap_mkTwoStage
    (fun i ↦ ⟨(hρHat i).1, (hρHat i).2.2.1, (hρHat i).2.2.2⟩) θ, fun htrans_σ ↦ ?_⟩
  have h1 := htrans_σ 1 0 (diracProb 0)
  simp only [σ₀, Pi.zero_apply, add_zero, diracProb_toMeasure, integral_const, probReal_univ,
    one_smul, mul_one, mul_zero] at h1
  norm_num at h1
end Counterexamples
end Papers.arxiv_2206_09235
