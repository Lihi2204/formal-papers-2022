module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Infanger, Peter W. Glynn, "On
   Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous
   State Space Markov Chains and Processes", arXiv:2206.11738, https://arxiv.org/abs/2206.11738.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.HittingTime
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for Fixed-State Truncation-Augmentation Convergence

Core definitions, assumptions (A1--A4), truncated-augmented and sub-Markov kernels, path-space
hitting times, and weighted total variation norm bounds for Alex Infanger and Peter W. Glynn,
*On Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous
State Space Markov Chains and Processes* (`arXiv:2206.11738`).

## Main declarations

- `Papers.arxiv_2206_11738.truncAugKernel`: Truncated-augmented transition kernel
  $P_n(x, B) = P(x, B \cap A_n) + P(x, A_n^c)\,\nu(B)$ (eqs. (2.7) and (2.11)).
- `Papers.arxiv_2206_11738.killedKernel`: Sub-Markov kernel killed on exiting a set $A$.
- `Papers.arxiv_2206_11738.splitSubKernel`, `Papers.arxiv_2206_11738.truncSplitSubKernel`:
  Nummelin pre-regeneration sub-Markov kernels $P(x, \cdot) - \lambda I_C(x)\phi$ and its
  truncation to $A_n$.
- `Papers.arxiv_2206_11738.StrongMinorizationLyapunov`: Assumption A1 (Lyapunov drift with
  1-step strong minorization on $C$).
- `Papers.arxiv_2206_11738.IsRRegular`: Assumption A2 ($r$-regularity of a distribution $\nu$).
- `Papers.arxiv_2206_11738.MStepMinorizationLyapunov`: Assumption A3 ($m$-step minorization
  staying inside $A_1$).
- `Papers.arxiv_2206_11738.IsJumpProcessStationary`,
  `Papers.arxiv_2206_11738.IsNonExplosiveJump`,
  `Papers.arxiv_2206_11738.JumpProcessLyapunovLiteral`,
  `Papers.arxiv_2206_11738.JumpProcessLyapunov`: Continuous-time Markov jump process
  stationarity, non-explosiveness, literal Assumption A4, and repaired Assumption A4.
- `Papers.arxiv_2206_11738.weightedTVDist_ratio_add_le`,
  `Papers.arxiv_2206_11738.tendsto_weightedTVDist_ratio_add`: Ratio-representation weighted
  total variation error bounds matching the estimates in Theorems 1--4.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section PathTimes

variable {S : Type u}

/-- First hitting time $T(C) = \inf\{k \ge 0 : X_k \in C\}$ on path space `ℕ → S`. -/
noncomputable def firstHitTime (C : Set S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) C 0 ω

/-- Definitional unfolding of `firstHitTime`. -/
theorem firstHitTime_def (C : Set S) (ω : ℕ → S) :
    firstHitTime C ω = hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) C 0 ω := by rfl

/-- First return time $S(C) = \inf\{k \ge 1 : X_k \in C\}$ on path space `ℕ → S`. -/
noncomputable def firstReturnTime (C : Set S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) C 1 ω

/-- Definitional unfolding of `firstReturnTime`. -/
theorem firstReturnTime_def (C : Set S) (ω : ℕ → S) :
    firstReturnTime C ω = hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) C 1 ω := by rfl

/-- First exit time $T_A = \inf\{k \ge 0 : X_k \in A^c\}$ from a set `A` on path space `ℕ → S`. -/
noncomputable def exitTime (A : Set S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) Aᶜ 0 ω

/-- Definitional unfolding of `exitTime`. -/
theorem exitTime_def (A : Set S) (ω : ℕ → S) :
    exitTime A ω = hittingAfter (fun k (ω' : ℕ → S) ↦ ω' k) Aᶜ 0 ω := by rfl

/-- Cumulative non-negative reward $\sum_{j=0}^{\tau - 1} r(X_j)$ in `ℝ≥0∞` until a random time
`τ : (ℕ → S) → WithTop ℕ`. -/
noncomputable def rewardSumUntil (r : S → ℝ) (τ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' j : ℕ, ({ω' : ℕ → S | (j : WithTop ℕ) < τ ω'}.indicator
    (fun ω' ↦ ENNReal.ofReal (r (ω' j)))) ω

/-- Definitional unfolding of `rewardSumUntil`. -/
theorem rewardSumUntil_def (r : S → ℝ) (τ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) :
    rewardSumUntil r τ ω =
      ∑' j : ℕ, ({ω' : ℕ → S | (j : WithTop ℕ) < τ ω'}.indicator
        (fun ω' ↦ ENNReal.ofReal (r (ω' j)))) ω := by rfl

/-- Characterization of `j < firstHitTime C ω`: none of `ω 0, ..., ω j` belong to `C`. -/
theorem coe_lt_firstHitTime_iff {C : Set S} {ω : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstHitTime C ω ↔ ∀ i ≤ j, ω i ∉ C := by
  rw [firstHitTime_def, ← not_le]
  have h := hittingAfter_le_iff (u := fun k (ω' : ℕ → S) ↦ ω' k) (s := C) (n := 0) (i := j)
    (ω := ω)
  simpa using not_congr h

/-- Characterization of `j < exitTime A ω`: all of `ω 0, ..., ω j` belong to `A`. -/
theorem coe_lt_exitTime_iff {A : Set S} {ω : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < exitTime A ω ↔ ∀ i ≤ j, ω i ∈ A := by
  rw [exitTime_def, ← not_le]
  have h := hittingAfter_le_iff (u := fun k (ω' : ℕ → S) ↦ ω' k) (s := Aᶜ) (n := 0) (i := j)
    (ω := ω)
  simpa using not_congr h

/-- Characterization of `j < firstReturnTime C ω`: none of `ω 1, ..., ω j` belong to `C`. -/
theorem coe_lt_firstReturnTime_iff {C : Set S} {ω : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstReturnTime C ω ↔ ∀ i, 1 ≤ i → i ≤ j → ω i ∉ C := by
  rw [firstReturnTime_def, ← not_le]
  have h := hittingAfter_le_iff (u := fun k (ω' : ℕ → S) ↦ ω' k) (s := C) (n := 1) (i := j)
    (ω := ω)
  simpa using not_congr h

end PathTimes

variable {S : Type u} [MeasurableSpace S]

/-! ### Truncation Sequences and Measurability of Path-Space Times -/

/-- A monotone exhausting sequence of measurable truncation sets containing `C`.
Using 0-based indexing `A : ℕ → Set S`, `A 0` corresponds to $A_1$ in the paper. -/
def IsTruncationSeq (C : Set S) (A : ℕ → Set S) : Prop :=
  (∀ n, MeasurableSet (A n)) ∧ C ⊆ A 0 ∧ Monotone A ∧ (⋃ n, A n) = univ

/-- Definitional unfolding of `IsTruncationSeq`. -/
theorem isTruncationSeq_def (C : Set S) (A : ℕ → Set S) :
    IsTruncationSeq C A =
      ((∀ n, MeasurableSet (A n)) ∧ C ⊆ A 0 ∧ Monotone A ∧ (⋃ n, A n) = univ) := by rfl

/-- Characterization of `IsTruncationSeq`. -/
@[simp] theorem isTruncationSeq_iff {C : Set S} {A : ℕ → Set S} :
    IsTruncationSeq C A ↔
      (∀ n, MeasurableSet (A n)) ∧ C ⊆ A 0 ∧ Monotone A ∧ (⋃ n, A n) = univ := by rfl

/-- Every set in a truncation sequence contains `C`. -/
theorem IsTruncationSeq.subset {C : Set S} {A : ℕ → Set S} (hA : IsTruncationSeq C A) (n : ℕ) :
    C ⊆ A n := hA.2.1.trans (hA.2.2.1 (Nat.zero_le n))

/-- Every set in a truncation sequence is measurable. -/
theorem IsTruncationSeq.measurableSet {C : Set S} {A : ℕ → Set S}
    (hA : IsTruncationSeq C A) (n : ℕ) : MeasurableSet (A n) := hA.1 n

/-- Monotonicity of a truncation sequence. -/
theorem IsTruncationSeq.mono {C : Set S} {A : ℕ → Set S} (hA : IsTruncationSeq C A) :
    Monotone A := hA.2.2.1

/-- Exhaustion of the state space by a truncation sequence. -/
theorem IsTruncationSeq.iUnion_eq_univ {C : Set S} {A : ℕ → Set S} (hA : IsTruncationSeq C A) :
    (⋃ n, A n) = univ := hA.2.2.2

/-- Measurability of `{ω | (j : WithTop ℕ) < firstHitTime C ω}`. -/
theorem measurableSet_coe_lt_firstHitTime {C : Set S} (hC : MeasurableSet C) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω} := by
  have heq : {ω : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω} =
      ⋂ i ∈ Finset.range (j + 1), {ω : ℕ → S | ω i ∈ Cᶜ} := by
    ext ω; simp [coe_lt_firstHitTime_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ ↦ (measurable_pi_apply i) hC.compl

/-- Measurability of `{ω | (j : WithTop ℕ) < exitTime A ω}`. -/
theorem measurableSet_coe_lt_exitTime {A : Set S} (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < exitTime A ω} := by
  have heq : {ω : ℕ → S | (j : WithTop ℕ) < exitTime A ω} =
      ⋂ i ∈ Finset.range (j + 1), {ω : ℕ → S | ω i ∈ A} := by
    ext ω; simp [coe_lt_exitTime_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ ↦ (measurable_pi_apply i) hA

/-- Measurability of `{ω | (j : WithTop ℕ) < firstReturnTime C ω}`. -/
theorem measurableSet_coe_lt_firstReturnTime {C : Set S} (hC : MeasurableSet C) (j : ℕ) :
    MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < firstReturnTime C ω} := by
  have heq : {ω : ℕ → S | (j : WithTop ℕ) < firstReturnTime C ω} =
      ⋂ i ∈ Finset.Icc 1 j, {ω : ℕ → S | ω i ∈ Cᶜ} := by
    ext ω; simp [coe_lt_firstReturnTime_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ ↦ (measurable_pi_apply i) hC.compl

/-- Measurability of `rewardSumUntil r (firstHitTime C)`. -/
theorem measurable_rewardSumUntil_firstHitTime {C : Set S} (hC : MeasurableSet C)
    {r : S → ℝ} (hr : Measurable r) : Measurable (rewardSumUntil r (firstHitTime C)) := by
  refine Measurable.tsum fun j ↦ Measurable.indicator ?_
    (measurableSet_coe_lt_firstHitTime hC j)
  exact ENNReal.measurable_ofReal.comp (hr.comp (measurable_pi_apply j))

/-- Measurability of `rewardSumUntil r (firstReturnTime C)`. -/
theorem measurable_rewardSumUntil_firstReturnTime {C : Set S} (hC : MeasurableSet C)
    {r : S → ℝ} (hr : Measurable r) : Measurable (rewardSumUntil r (firstReturnTime C)) := by
  refine Measurable.tsum fun j ↦ Measurable.indicator ?_
    (measurableSet_coe_lt_firstReturnTime hC j)
  exact ENNReal.measurable_ofReal.comp (hr.comp (measurable_pi_apply j))

/-! ### Truncated-Augmented, Killed, and Nummelin Split Sub-Markov Kernels -/

/-- **Truncated-augmented transition kernel** (eqs. (2.7) and (2.11)):
$P_n(x, B) = P(x, B \cap A) + P(x, A^c)\,\nu(B)$. -/
noncomputable def truncAugKernel (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    (ν : Measure S) : Kernel S S where
  toFun x := (P x).restrict A + P x Aᶜ • ν
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun x : S ↦ ((P x).restrict A + P x Aᶜ • ν) B) =
        fun x : S ↦ P x (B ∩ A) + P x Aᶜ * ν B := by
      funext x
      rw [add_apply, Measure.restrict_apply hB, smul_apply, smul_eq_mul]
    rw [heq]
    exact (P.measurable_coe (hB.inter hA)).add ((P.measurable_coe hA.compl).mul measurable_const)

/-- Pointwise evaluation of `truncAugKernel`. -/
theorem truncAugKernel_def (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    (ν : Measure S) (x : S) :
    truncAugKernel P hA ν x = (P x).restrict A + P x Aᶜ • ν := by rfl

/-- Evaluation of `truncAugKernel` on a measurable set. -/
@[simp] theorem truncAugKernel_apply (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    (ν : Measure S) (x : S) {B : Set S} (hB : MeasurableSet B) :
    truncAugKernel P hA ν x B = P x (B ∩ A) + P x Aᶜ * ν B := by
  rw [truncAugKernel_def, add_apply, Measure.restrict_apply hB, smul_apply, smul_eq_mul]

/-- When `P` is a Markov kernel and `ν` is a probability measure, `truncAugKernel P hA ν` is a
Markov kernel. -/
theorem isMarkovKernel_truncAugKernel (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsMarkovKernel (truncAugKernel P hA ν) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [truncAugKernel_apply P hA ν x MeasurableSet.univ, univ_inter, measure_univ, mul_one,
    measure_add_measure_compl hA, measure_univ]

/-- When `ν Aᶜ = 0`, `truncAugKernel P hA ν` places zero mass on `Aᶜ` from every state. -/
theorem truncAugKernel_apply_compl (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    {ν : Measure S} (hν : ν Aᶜ = 0) (x : S) :
    truncAugKernel P hA ν x Aᶜ = 0 := by
  rw [truncAugKernel_apply P hA ν x hA.compl, compl_inter_self, measure_empty, hν, mul_zero,
    add_zero]

/-- Any invariant measure of `truncAugKernel P hA ν` is supported on `A` whenever `ν Aᶜ = 0`. -/
theorem invariant_truncAugKernel_compl_eq_zero {P : Kernel S S} {A : Set S} (hA : MeasurableSet A)
    {ν π : Measure S} (hν : ν Aᶜ = 0) (hπ : (truncAugKernel P hA ν).Invariant π) :
    π Aᶜ = 0 := by
  have h1 := congrArg (fun μ : Measure S ↦ μ Aᶜ) hπ.def.symm
  rw [Measure.bind_apply hA.compl (truncAugKernel P hA ν).aemeasurable] at h1
  simpa [truncAugKernel_apply_compl P hA hν] using h1

/-- **Killed sub-Markov kernel** on `A`: transitions inside `A` according to `P`, killed upon
starting outside or exiting `A`. -/
noncomputable def killedKernel (P : Kernel S S) {A : Set S} (hA : MeasurableSet A) :
    Kernel S S where
  toFun x := by classical exact if x ∈ A then (P x).restrict A else 0
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun x : S ↦ (if x ∈ A then (P x).restrict A else 0) B) =
        fun x : S ↦ if x ∈ A then P x (B ∩ A) else 0 := by
      funext x; by_cases hx : x ∈ A
      · simp [hx, Measure.restrict_apply hB]
      · simp [hx]
    rw [heq]
    exact Measurable.ite hA (P.measurable_coe (hB.inter hA)) measurable_const

/-- Definitional unfolding of `killedKernel`. -/
theorem killedKernel_def (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    (x : S) [Decidable (x ∈ A)] :
    killedKernel P hA x = if x ∈ A then (P x).restrict A else 0 := by
  by_cases hx : x ∈ A <;> simp [killedKernel, hx]

/-- Evaluation of `killedKernel` on `x ∈ A`. -/
@[simp] theorem killedKernel_apply_of_mem (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    {x : S} (hx : x ∈ A) : killedKernel P hA x = (P x).restrict A := by
  classical rw [killedKernel_def, ite_eq_left hx]

/-- Evaluation of `killedKernel` on `x ∉ A`. -/
@[simp] theorem killedKernel_apply_of_notMem (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    {x : S} (hx : x ∉ A) : killedKernel P hA x = 0 := by
  classical rw [killedKernel_def, ite_eq_right hx]

/-- Evaluation of `killedKernel` on a measurable set `B`. -/
theorem killedKernel_apply_set (P : Kernel S S) {A : Set S} (hA : MeasurableSet A) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    killedKernel P hA x B = A.indicator (fun y ↦ P y (B ∩ A)) x := by
  by_cases hx : x ∈ A
  · simp [hx, Measure.restrict_apply hB]
  · simp [hx]

/-- Pointwise upper bound `killedKernel P hA x ≤ P x`. -/
theorem killedKernel_le (P : Kernel S S) {A : Set S} (hA : MeasurableSet A) (x : S) :
    killedKernel P hA x ≤ P x := by
  by_cases hx : x ∈ A
  · rw [killedKernel_apply_of_mem P hA hx]; exact Measure.restrict_le_self
  · rw [killedKernel_apply_of_notMem P hA hx]; exact bot_le

/-- Monotonicity of `killedKernel` in the set `A`. -/
theorem killedKernel_mono (P : Kernel S S) {A B : Set S} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (x : S) :
    killedKernel P hA x ≤ killedKernel P hB x := by
  by_cases hx : x ∈ A
  · rw [killedKernel_apply_of_mem P hA hx, killedKernel_apply_of_mem P hB (hAB hx)]
    exact Measure.restrict_mono hAB le_rfl
  · rw [killedKernel_apply_of_notMem P hA hx]; exact bot_le

/-- `killedKernel` is a finite kernel whenever `P` is a Markov kernel. -/
theorem isFiniteKernel_killedKernel (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) : IsFiniteKernel (killedKernel P hA) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  calc killedKernel P hA x univ ≤ P x univ := killedKernel_le P hA x univ
    _ = 1 := measure_univ

/-- `killedKernel` is an s-finite kernel whenever `P` is a Markov kernel. -/
theorem isSFiniteKernel_killedKernel (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) : IsSFiniteKernel (killedKernel P hA) :=
  have := isFiniteKernel_killedKernel P hA
  inferInstance

/-- **Nummelin pre-regeneration sub-Markov kernel** $K(x, \cdot) = P(x, \cdot) - \lambda I_C(x)\phi$
for a strongly minorized kernel `P`. -/
noncomputable def splitSubKernel (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    (lam : ℝ) (φ : Measure S) (hmin : IsSmallSetDoeblinMinorized P C lam φ) : Kernel S S where
  toFun x := by
    classical
    exact if x ∈ C then P x - ENNReal.ofReal lam • φ else P x
  measurable' := by
    classical
    have := hmin.isProbabilityMeasure
    have : IsFiniteMeasure (ENNReal.ofReal lam • φ) :=
      ⟨by simp [smul_eq_mul, measure_univ]⟩
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun x : S ↦ (if x ∈ C then P x - ENNReal.ofReal lam • φ else P x) B) =
        fun x : S ↦ if x ∈ C then P x B - ENNReal.ofReal lam * φ B else P x B := by
      funext x; by_cases hx : x ∈ C
      · simp only [ite_eq_left hx, Measure.sub_apply hB (hmin.smul_le hx), smul_apply,
          smul_eq_mul]
      · simp only [ite_eq_right hx]
    rw [heq]
    exact Measurable.ite hC ((P.measurable_coe hB).sub measurable_const) (P.measurable_coe hB)

/-- Evaluation of `splitSubKernel` on `x ∈ C`. -/
@[simp] theorem splitSubKernel_apply_of_mem (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    {x : S} (hx : x ∈ C) :
    splitSubKernel P hC lam φ hmin x = P x - ENNReal.ofReal lam • φ := by
  classical simp [splitSubKernel, hx]

/-- Evaluation of `splitSubKernel` on `x ∉ C`. -/
@[simp] theorem splitSubKernel_apply_of_notMem (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    {x : S} (hx : x ∉ C) :
    splitSubKernel P hC lam φ hmin x = P x := by
  classical simp [splitSubKernel, hx]

/-- Fundamental decomposition $P(x, \cdot) = K(x, \cdot) + \lambda I_C(x) \phi$. -/
theorem splitSubKernel_add_eq (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) :
    splitSubKernel P hC lam φ hmin x +
      C.indicator (fun _ ↦ ENNReal.ofReal lam • φ) x = P x := by
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal lam • φ) :=
    ⟨by simp [smul_eq_mul, measure_univ]⟩
  by_cases hx : x ∈ C
  · rw [splitSubKernel_apply_of_mem P hC hmin hx, indicator_of_mem hx,
      Measure.sub_add_cancel_of_le (hmin.smul_le hx)]
  · rw [splitSubKernel_apply_of_notMem P hC hmin hx, indicator_of_notMem hx, add_zero]

/-- Pointwise upper bound `splitSubKernel ≤ P`. -/
theorem splitSubKernel_le (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) :
    splitSubKernel P hC lam φ hmin x ≤ P x := by
  rw [← splitSubKernel_add_eq P hC hmin x]
  exact Measure.le_add_right le_rfl

/-- `splitSubKernel` is a finite kernel whenever `P` is a Markov kernel. -/
theorem isFiniteKernel_splitSubKernel (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) :
    IsFiniteKernel (splitSubKernel P hC lam φ hmin) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  calc splitSubKernel P hC lam φ hmin x univ ≤ P x univ := splitSubKernel_le P hC hmin x univ
    _ = 1 := measure_univ

/-- **Truncated pre-regeneration sub-Markov kernel**
$K_n(x, \cdot) = I_A(x)(P(x, \cdot \cap A) - \lambda I_C(x)\phi)$
governing trajectories before both regeneration ($\tau$) and exit from $A$ ($T_n$). -/
noncomputable def truncSplitSubKernel (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) : Kernel S S :=
  killedKernel (splitSubKernel P hC lam φ hmin) hA

/-- Definitional unfolding of `truncSplitSubKernel`. -/
theorem truncSplitSubKernel_def (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) :
    truncSplitSubKernel P hC hA lam φ hmin =
      killedKernel (splitSubKernel P hC lam φ hmin) hA := by rfl

/-- When `φ Cᶜ = 0` and `C ⊆ A`, restricting `splitSubKernel` to `A` satisfies the exact
decomposition `P_n(x, ·) = K_n(x, ·) + λ I_C(x) φ + P(x, Aᶜ) ν` for `x ∈ A`. -/
theorem truncSplitSubKernel_add_eq (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} {φ ν : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hφC : φ Cᶜ = 0) {x : S} (hx : x ∈ A) :
    truncSplitSubKernel P hC hA lam φ hmin x +
      C.indicator (fun _ ↦ ENNReal.ofReal lam • φ) x +
      P x Aᶜ • ν = truncAugKernel P hA ν x := by
  have := hmin.isProbabilityMeasure
  have hφA : φ Aᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hCA) hφC
  have hφ_res : φ.restrict A = φ := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr hφA)
  have hsub : (splitSubKernel P hC lam φ hmin x).restrict A +
      C.indicator (fun _ ↦ ENNReal.ofReal lam • φ) x = (P x).restrict A := by
    have h1 := congrArg (fun μ : Measure S ↦ μ.restrict A) (splitSubKernel_add_eq P hC hmin x)
    rw [Measure.restrict_add] at h1
    by_cases hxC : x ∈ C
    · simpa [hxC, Measure.restrict_smul, hφ_res] using h1
    · simp only [indicator_of_notMem hxC, Measure.restrict_zero, add_zero] at h1 ⊢; exact h1
  rw [truncSplitSubKernel_def, killedKernel_apply_of_mem _ hA hx, hsub, truncAugKernel_def]

/-- Pointwise upper bound `truncSplitSubKernel ≤ splitSubKernel`. -/
theorem truncSplitSubKernel_le_splitSubKernel (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) :
    truncSplitSubKernel P hC hA lam φ hmin x ≤ splitSubKernel P hC lam φ hmin x :=
  killedKernel_le _ hA x

/-- Monotonicity of `truncSplitSubKernel` in `A`. -/
theorem truncSplitSubKernel_mono (P : Kernel S S) {C A B : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) :
    truncSplitSubKernel P hC hA lam φ hmin x ≤ truncSplitSubKernel P hC hB lam φ hmin x :=
  killedKernel_mono _ hA hB hAB x

/-- `truncSplitSubKernel` is a finite kernel whenever `P` is a Markov kernel. -/
theorem isFiniteKernel_truncSplitSubKernel (P : Kernel S S) [IsMarkovKernel P]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) :
    IsFiniteKernel (truncSplitSubKernel P hC hA lam φ hmin) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  calc truncSplitSubKernel P hC hA lam φ hmin x univ
      ≤ splitSubKernel P hC lam φ hmin x univ :=
        truncSplitSubKernel_le_splitSubKernel P hC hA hmin x univ
    _ ≤ P x univ := splitSubKernel_le P hC hmin x univ
    _ = 1 := measure_univ

/-! ### Assumptions A1, A2, A3, and A4 -/

/-- **Assumption A1** (`assumption::Lyapunov-with-strong-minorization`, Section 2):
Lyapunov drift $(Pg)(x) \le g(x) - r(x) + b I_C(x)$ with 1-step strong minorization
$P(x, \cdot) \ge \lambda \phi(\cdot)$ on a non-empty measurable small set $C$. -/
structure StrongMinorizationLyapunov (P : Kernel S S) (C : Set S)
    (g r : S → ℝ) (lam b : ℝ) (φ : Measure S) : Prop where
  /-- $C$ is non-empty. -/
  nonempty_C : C.Nonempty
  /-- $C$ is measurable. -/
  measurableSet_C : MeasurableSet C
  /-- $g$ is measurable. -/
  measurable_g : Measurable g
  /-- $g \ge 0$. -/
  nonneg_g : ∀ x, 0 ≤ g x
  /-- $r$ is measurable. -/
  measurable_r : Measurable r
  /-- $r \ge 1$. -/
  one_le_r : ∀ x, 1 ≤ r x
  /-- $\lambda > 0$. -/
  pos_lam : 0 < lam
  /-- $b \ge 0$. -/
  nonneg_b : 0 ≤ b
  /-- $\phi$ is a probability measure. -/
  prob_φ : IsProbabilityMeasure φ
  /-- $\phi$ is supported on $C$. -/
  support_φ : φ Cᶜ = 0
  /-- Condition (i): $\sup_{x \in C} g(x) < \infty$. -/
  bdd_g_on_C : ∃ M : ℝ, ∀ x ∈ C, g x ≤ M
  /-- Condition (ii): $(Pg)(x) \le g(x) - r(x) + b I_C(x)$ for all $x \in S$. -/
  drift : ∀ x : S,
    ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (g x) + ENNReal.ofReal (b * C.indicator 1 x)
  /-- Condition (iii): $P(x, \cdot) \ge \lambda \phi(\cdot)$ for all $x \in C$. -/
  minorization : IsSmallSetDoeblinMinorized P C lam φ

/-- **Assumption A2** (`assumption::r-regularity-of-nu`, Section 2):
$E_\nu \sum_{j=0}^{T(C)-1} r(X_j) < \infty$. -/
def IsRRegular (P : Kernel S S) [IsMarkovKernel P] (C : Set S) (r : S → ℝ)
    (ν : Measure S) : Prop :=
  ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂TauCeti.Probability.markovChainLaw ν P < ⊤

/-- Definitional unfolding of `IsRRegular`. -/
theorem isRRegular_def (P : Kernel S S) [IsMarkovKernel P] (C : Set S) (r : S → ℝ)
    (ν : Measure S) :
    IsRRegular P C r ν =
      (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂TauCeti.Probability.markovChainLaw ν P < ⊤) := by
  rfl

/-- Characterization of `IsRRegular`. -/
@[simp] theorem isRRegular_iff {P : Kernel S S} [IsMarkovKernel P] {C : Set S} {r : S → ℝ}
    {ν : Measure S} :
    IsRRegular P C r ν ↔
      ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂TauCeti.Probability.markovChainLaw ν P < ⊤ := by
  rfl

/-- **Assumption A3** (`assumption::Lyapunov-with-m-step-minorization`, Section 3):
Lyapunov drift $(Pg)(x) \le g(x) - r(x) + b I_C(x)$ with $m$-step minorization
$P_x(X_m \in dy, T_1 > m) \ge \lambda \phi(dy)$ on $C \subseteq A_1$. -/
structure MStepMinorizationLyapunov (P : Kernel S S) (A₁ C : Set S)
    (g r : S → ℝ) (lam b : ℝ) (m : ℕ) (φ : Measure S) : Prop where
  /-- $C$ is non-empty. -/
  nonempty_C : C.Nonempty
  /-- $C$ is measurable. -/
  measurableSet_C : MeasurableSet C
  /-- $A_1$ is measurable. -/
  measurableSet_A₁ : MeasurableSet A₁
  /-- $C \subseteq A_1$. -/
  subset_A₁ : C ⊆ A₁
  /-- $m \ge 1$. -/
  pos_m : 0 < m
  /-- $g$ is measurable. -/
  measurable_g : Measurable g
  /-- $g \ge 0$. -/
  nonneg_g : ∀ x, 0 ≤ g x
  /-- $r$ is measurable. -/
  measurable_r : Measurable r
  /-- $r \ge 1$. -/
  one_le_r : ∀ x, 1 ≤ r x
  /-- $\lambda > 0$. -/
  pos_lam : 0 < lam
  /-- $b \ge 0$. -/
  nonneg_b : 0 ≤ b
  /-- $\phi$ is a probability measure. -/
  prob_φ : IsProbabilityMeasure φ
  /-- $\phi$ is supported on $C$. -/
  support_φ : φ Cᶜ = 0
  /-- Condition (i): $\sup_{x \in C} g(x) < \infty$. -/
  bdd_g_on_C : ∃ M : ℝ, ∀ x ∈ C, g x ≤ M
  /-- Condition (ii): $(Pg)(x) \le g(x) - r(x) + b I_C(x)$ for all $x \in S$. -/
  drift : ∀ x : S,
    ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (g x) + ENNReal.ofReal (b * C.indicator 1 x)
  /-- Condition (iii): $P_x(X_m \in \cdot, T_1 > m) \ge \lambda \phi(\cdot)$ for all $x \in C$. -/
  minorization :
    IsSmallSetDoeblinMinorized ((killedKernel P measurableSet_A₁) ^ m) C lam φ

/-! ### Continuous-Time Markov Jump Processes (Section 4) -/

/-- Stationary probability distribution of a Markov jump process with jump rate $\beta > 0$ and
embedded jump kernel $R$: $\pi$ is a probability measure whose rate-weighted measure
$\beta \cdot \pi$ is $R$-invariant, i.e. $\int_S \beta(x) R(x, B)\,\pi(dx) =
\int_B \beta(x)\,\pi(dx)$ for every measurable $B$ (the global balance equation $\pi Q = 0$). -/
def IsJumpProcessStationary (β : S → ℝ) (R : Kernel S S) (π : Measure S) : Prop :=
  IsProbabilityMeasure π ∧ R.Invariant (π.withDensity (fun x ↦ ENNReal.ofReal (β x)))

/-- Definitional unfolding of `IsJumpProcessStationary`. -/
theorem isJumpProcessStationary_def (β : S → ℝ) (R : Kernel S S) (π : Measure S) :
    IsJumpProcessStationary β R π =
      (IsProbabilityMeasure π ∧ R.Invariant (π.withDensity (fun x ↦ ENNReal.ofReal (β x)))) := by
  rfl

/-- Characterization of `IsJumpProcessStationary`. -/
@[simp] theorem isJumpProcessStationary_iff {β : S → ℝ} {R : Kernel S S} {π : Measure S} :
    IsJumpProcessStationary β R π ↔
      IsProbabilityMeasure π ∧ R.Invariant (π.withDensity (fun x ↦ ENNReal.ofReal (β x))) := by
  rfl

/-- Non-explosiveness of a Markov jump process with jump rate $\beta > 0$ and embedded chain $R$:
$\sum_{j=0}^\infty \beta(Y_j)^{-1} = \infty$ $P_x^R$-almost surely for every initial state $x$. -/
def IsNonExplosiveJump (β : S → ℝ) (R : Kernel S S) [IsMarkovKernel R] : Prop :=
  ∀ x : S, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) R,
    (∑' j : ℕ, ENNReal.ofReal ((β (ω j))⁻¹)) = ⊤

/-- Definitional unfolding of `IsNonExplosiveJump`. -/
theorem isNonExplosiveJump_def (β : S → ℝ) (R : Kernel S S) [IsMarkovKernel R] :
    IsNonExplosiveJump β R =
      (∀ x : S, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) R,
        (∑' j : ℕ, ENNReal.ofReal ((β (ω j))⁻¹)) = ⊤) := by rfl

/-- Characterization of `IsNonExplosiveJump`. -/
@[simp] theorem isNonExplosiveJump_iff {β : S → ℝ} {R : Kernel S S} [IsMarkovKernel R] :
    IsNonExplosiveJump β R ↔
      ∀ x : S, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) R,
        (∑' j : ℕ, ENNReal.ofReal ((β (ω j))⁻¹)) = ⊤ := by rfl

/-- **Literal Assumption A4** (`assumption::Markov-jump-process-Lyapunov-assumption`,
`FixedStateConvergence-input.tex:361-367`), which omits an upper bound on $r$ over $C$. -/
structure JumpProcessLyapunovLiteral (β : S → ℝ) (R : Kernel S S) (A₁ C : Set S)
    (g r : S → ℝ) (lam : ℝ) (φ : Measure S) : Prop where
  /-- $C$ is non-empty. -/
  nonempty_C : C.Nonempty
  /-- $C$ is measurable. -/
  measurableSet_C : MeasurableSet C
  /-- $A_1$ is measurable. -/
  measurableSet_A₁ : MeasurableSet A₁
  /-- $C \subsetneq A_1$. -/
  ssubset_A₁ : C ⊂ A₁
  /-- $\beta$ is measurable and strictly positive. -/
  measurable_β : Measurable β
  /-- $\beta(x) > 0$ for all $x \in S$. -/
  pos_β : ∀ x, 0 < β x
  /-- $R(x, \{x\}) = 0$ for all $x \in S$. -/
  no_self_jump : ∀ x, R x {x} = 0
  /-- $g$ is measurable and non-negative. -/
  measurable_g : Measurable g
  /-- $g \ge 0$. -/
  nonneg_g : ∀ x, 0 ≤ g x
  /-- $r$ is measurable and $\ge 1$. -/
  measurable_r : Measurable r
  /-- $r \ge 1$. -/
  one_le_r : ∀ x, 1 ≤ r x
  /-- $\lambda > 0$. -/
  pos_lam : 0 < lam
  /-- $\phi$ is a probability measure supported on $C$. -/
  prob_φ : IsProbabilityMeasure φ
  /-- $\phi(C^c) = 0$. -/
  support_φ : φ Cᶜ = 0
  /-- Condition (i):
  $\sup_{x \in C} [\beta(x)g(x) + \beta^{-1}(x) + g(x) + \beta(x)(Rg)(x)] < \infty$. -/
  bdd_on_C : ∃ M : ℝ, ∀ x ∈ C,
    ENNReal.ofReal (β x * g x + (β x)⁻¹ + g x) +
      ENNReal.ofReal (β x) * ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) ≤ ENNReal.ofReal M
  /-- Condition (ii): $(Qg)(x) = \beta(x)((Rg)(x) - g(x)) \le -r(x)$ for $x \in C^c$. -/
  drift_compl : ∀ x, x ∉ C →
    ENNReal.ofReal (β x) * ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (β x * g x)
  /-- Condition (iii): $R(x, \cdot) \ge \lambda \phi(\cdot)$ for all $x \in C$. -/
  minorization : IsSmallSetDoeblinMinorized R C lam φ

/-- **Repaired Assumption A4** (repair of
`assumption::Markov-jump-process-Lyapunov-assumption`):
adds $\sup_{x \in C} r(x) < \infty$ so that $r$ is bounded on $C$ and eq. (4.2) is a local
supermartingale. (Also allows $C \subseteq A_1$ and does not require $R(x, \{x\}) = 0$.) -/
structure JumpProcessLyapunov (β : S → ℝ) (R : Kernel S S) (A₁ C : Set S)
    (g r : S → ℝ) (lam : ℝ) (φ : Measure S) : Prop where
  /-- $C$ is non-empty. -/
  nonempty_C : C.Nonempty
  /-- $C$ is measurable. -/
  measurableSet_C : MeasurableSet C
  /-- $A_1$ is measurable. -/
  measurableSet_A₁ : MeasurableSet A₁
  /-- $C \subseteq A_1$. -/
  subset_A₁ : C ⊆ A₁
  /-- $\beta$ is measurable and strictly positive. -/
  measurable_β : Measurable β
  /-- $\beta(x) > 0$ for all $x \in S$. -/
  pos_β : ∀ x, 0 < β x
  /-- $g$ is measurable and non-negative. -/
  measurable_g : Measurable g
  /-- $g \ge 0$. -/
  nonneg_g : ∀ x, 0 ≤ g x
  /-- $r$ is measurable and $\ge 1$. -/
  measurable_r : Measurable r
  /-- $r \ge 1$. -/
  one_le_r : ∀ x, 1 ≤ r x
  /-- $\lambda > 0$. -/
  pos_lam : 0 < lam
  /-- $\phi$ is a probability measure supported on $C$. -/
  prob_φ : IsProbabilityMeasure φ
  /-- $\phi(C^c) = 0$. -/
  support_φ : φ Cᶜ = 0
  /-- Condition (i):
  $\sup_{x \in C} [\beta(x)g(x) + \beta^{-1}(x) + g(x) + \beta(x)(Rg)(x)] < \infty$. -/
  bdd_on_C : ∃ M : ℝ, ∀ x ∈ C,
    ENNReal.ofReal (β x * g x + (β x)⁻¹ + g x) +
      ENNReal.ofReal (β x) * ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) ≤ ENNReal.ofReal M
  /-- Sharp repair to Condition (i): $\sup_{x \in C} r(x) < \infty$. -/
  bdd_r_on_C : ∃ M_r : ℝ, ∀ x ∈ C, r x ≤ M_r
  /-- Condition (ii): $(Qg)(x) = \beta(x)((Rg)(x) - g(x)) \le -r(x)$ for $x \in C^c$. -/
  drift_compl : ∀ x, x ∉ C →
    ENNReal.ofReal (β x) * ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (β x * g x)
  /-- Condition (iii): $R(x, \cdot) \ge \lambda \phi(\cdot)$ for all $x \in C$. -/
  minorization : IsSmallSetDoeblinMinorized R C lam φ

/-! ### Weighted Total Variation Ratio Bounds -/

/-- Auxiliary integrability of `r` under a measure from finite `lintegral`. -/
theorem integrable_of_lintegral_lt_top {μ : Measure S} {r : S → ℝ}
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hfin : ∫⁻ x, ENNReal.ofReal (r x) ∂μ < ⊤) : Integrable r μ := by
  refine ⟨hr.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  convert hfin using 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (hr0 x)]

/-- Core ratio-representation bound on `weightedTVDist` (matching lines 189--192 of the paper):
if `μ₁ ≤ μ` and `μ_n = μ₁ + μ₂` are finite measures with `0 < μ₁ univ` and finite `r`-integrals,
then the `r`-weighted total variation distance between `(μ_n univ)⁻¹ • μ_n` and `(μ univ)⁻¹ • μ`
is controlled by `(∫ r dμ - ∫ r dμ₁) + ∫ r dμ₂`. -/
theorem weightedTVDist_ratio_add_le {r : S → ℝ} (hr : Measurable r) (hr1 : ∀ x, 1 ≤ r x)
    {μ μ₁ μ₂ : Measure S} (hμ₁_le : μ₁ ≤ μ)
    (hμ₁_pos : 0 < μ₁ univ) (hμ_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ < ⊤)
    (hμ₂_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ₂ < ⊤) :
    weightedTVDist r (((μ₁ + μ₂) univ)⁻¹ • (μ₁ + μ₂)) ((μ univ)⁻¹ • μ) ≤
      (2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (r x) ∂μ₁).toReal +
            (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal) *
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal) /
        ((μ₁ univ).toReal * (μ univ).toReal) := by
  have hr0 : ∀ x, 0 ≤ r x := fun x ↦ le_trans zero_le_one (hr1 x)
  have h1_le_r : ∀ x, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r x) := fun x ↦ by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hr1 x)
  have hμ_fin : μ univ < ⊤ := by
    calc μ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂μ := lintegral_mono h1_le_r
      _ < ⊤ := hμ_r
  have hμ₁_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ₁ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono' hμ₁_le le_rfl) hμ_r
  have hμ₁_fin : μ₁ univ < ⊤ := lt_of_le_of_lt (hμ₁_le univ) hμ_fin
  have : IsFiniteMeasure μ₁ := ⟨hμ₁_fin⟩
  have hμ₂_fin : μ₂ univ < ⊤ := by
    calc μ₂ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ₂ := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂μ₂ := lintegral_mono h1_le_r
      _ < ⊤ := hμ₂_r
  have hμn_pos : 0 < (μ₁ + μ₂) univ := by
    rw [add_apply]; exact lt_of_lt_of_le hμ₁_pos le_self_add
  have hμn_fin : (μ₁ + μ₂) univ < ⊤ := by
    rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hμ₁_fin, hμ₂_fin⟩
  have hμ_pos : 0 < μ univ := lt_of_lt_of_le hμ₁_pos (hμ₁_le univ)
  set c_n : ℝ := ((μ₁ + μ₂) univ).toReal
  set c : ℝ := (μ univ).toReal
  set c₁ : ℝ := (μ₁ univ).toReal
  set c₂ : ℝ := (μ₂ univ).toReal
  have hc₁_pos : 0 < c₁ := ENNReal.toReal_pos hμ₁_pos.ne' hμ₁_fin.ne
  have hc_pos : 0 < c := ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have hcn_pos : 0 < c_n := ENNReal.toReal_pos hμn_pos.ne' hμn_fin.ne
  have hc₁_le_cn : c₁ ≤ c_n :=
    ENNReal.toReal_mono hμn_fin.ne (by rw [add_apply]; exact le_self_add)
  have hcn_eq : c_n = c₁ + c₂ := by
    simp only [c_n, c₁, c₂, add_apply]
    exact ENNReal.toReal_add hμ₁_fin.ne hμ₂_fin.ne
  have hμ_int : Integrable r μ := integrable_of_lintegral_lt_top hr hr0 hμ_r
  have hμ₁_int : Integrable r μ₁ := integrable_of_lintegral_lt_top hr hr0 hμ₁_r
  have hμ₂_int : Integrable r μ₂ := integrable_of_lintegral_lt_top hr hr0 hμ₂_r
  have hμn_int : Integrable r (μ₁ + μ₂) := hμ₁_int.add_measure hμ₂_int
  have hπn_int : Integrable r (((μ₁ + μ₂) univ)⁻¹ • (μ₁ + μ₂)) :=
    hμn_int.smul_measure (ENNReal.inv_ne_top.mpr hμn_pos.ne')
  have hπ_int : Integrable r ((μ univ)⁻¹ • μ) :=
    hμ_int.smul_measure (ENNReal.inv_ne_top.mpr hμ_pos.ne')
  have hR_le : (∫⁻ x, ENNReal.ofReal (r x) ∂μ₁).toReal ≤
      (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal :=
    ENNReal.toReal_mono hμ_r.ne (lintegral_mono' hμ₁_le le_rfl)
  have hR_nonneg : 0 ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal := ENNReal.toReal_nonneg
  have hR₂_nonneg : 0 ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal := ENNReal.toReal_nonneg
  have hrhs_nonneg : 0 ≤
      (2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (r x) ∂μ₁).toReal +
            (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal) *
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal) / (c₁ * c) := by
    positivity
  rw [weightedTVDist_le_iff hπn_int hπ_int hrhs_nonneg]
  intro f hf hfr
  have hf_μ : Integrable f μ := hμ_int.mono' hf.aestronglyMeasurable (ae_of_all _ hfr)
  have hf_μ₁ : Integrable f μ₁ := hμ₁_int.mono' hf.aestronglyMeasurable (ae_of_all _ hfr)
  have hf_μ₂ : Integrable f μ₂ := hμ₂_int.mono' hf.aestronglyMeasurable (ae_of_all _ hfr)
  have hμ_sub_eq : μ = μ₁ + (μ - μ₁) := by
    rw [add_comm, Measure.sub_add_cancel_of_le hμ₁_le]
  have hμ_diff_r : ∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono' Measure.sub_le le_rfl) hμ_r
  have hμ_diff_int : Integrable r (μ - μ₁) := integrable_of_lintegral_lt_top hr hr0 hμ_diff_r
  have hf_diff : Integrable f (μ - μ₁) :=
    hμ_diff_int.mono' hf.aestronglyMeasurable (ae_of_all _ hfr)
  have hμ_diff_fin : (μ - μ₁) univ < ⊤ := lt_of_le_of_lt (Measure.sub_le univ) hμ_fin
  have hI_diff : ∫ x, f x ∂μ = ∫ x, f x ∂μ₁ + ∫ x, f x ∂(μ - μ₁) := by
    conv_lhs => rw [hμ_sub_eq]
    exact integral_add_measure hf_μ₁ hf_diff
  have hR_diff_eq : (∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁)).toReal =
      (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (r x) ∂μ₁).toReal := by
    have hadd : ∫⁻ x, ENNReal.ofReal (r x) ∂μ =
        ∫⁻ x, ENNReal.ofReal (r x) ∂μ₁ + ∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁) := by
      conv_lhs => rw [hμ_sub_eq]; rw [lintegral_add_measure]
    rw [hadd, ENNReal.toReal_add hμ₁_r.ne hμ_diff_r.ne, add_sub_cancel_left]
  have hc_diff_eq : ((μ - μ₁) univ).toReal = c - c₁ := by
    have hadd : μ univ = μ₁ univ + (μ - μ₁) univ := by
      conv_lhs => rw [hμ_sub_eq]; rw [add_apply]
    simp only [c, c₁, hadd, ENNReal.toReal_add hμ₁_fin.ne hμ_diff_fin.ne, add_sub_cancel_left]
  have hc_diff_le : c - c₁ ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁)).toReal := by
    rw [← hc_diff_eq]
    refine ENNReal.toReal_mono hμ_diff_r.ne ?_
    calc (μ - μ₁) univ = ∫⁻ _, (1 : ℝ≥0∞) ∂(μ - μ₁) := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁) := lintegral_mono h1_le_r
  have hc₂_le : c₂ ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal := by
    refine ENNReal.toReal_mono hμ₂_r.ne ?_
    calc μ₂ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ₂ := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂μ₂ := lintegral_mono h1_le_r
  have hc_le_R : c ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal := by
    refine ENNReal.toReal_mono hμ_r.ne ?_
    calc μ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂μ := lintegral_mono h1_le_r
  have habs_le : ∀ {ν : Measure S} {g : S → ℝ}, Integrable g ν → Integrable r ν →
      (∀ x, |g x| ≤ r x) → ∫⁻ x, ENNReal.ofReal (r x) ∂ν < ⊤ →
      |∫ x, g x ∂ν| ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂ν).toReal := by
    intro ν g hg hrv hgr hνr
    calc |∫ x, g x ∂ν| ≤ ∫ x, |g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, r x ∂ν := integral_mono hg.abs hrv hgr
      _ = (∫⁻ x, ENNReal.ofReal (r x) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr0) hr.aestronglyMeasurable
  have hF₁ : |∫ x, f x ∂μ₁| ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal :=
    (habs_le hf_μ₁ hμ₁_int hfr hμ₁_r).trans hR_le
  have hF_diff : |∫ x, f x ∂(μ - μ₁)| ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂(μ - μ₁)).toReal :=
    habs_le hf_diff hμ_diff_int hfr hμ_diff_r
  have hF₂ : |∫ x, f x ∂μ₂| ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal :=
    habs_le hf_μ₂ hμ₂_int hfr hμ₂_r
  have hF_μ : |∫ x, f x ∂μ| ≤ (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal :=
    habs_le hf_μ hμ_int hfr hμ_r
  have hsmul_n : ∫ x, f x ∂(((μ₁ + μ₂) univ)⁻¹ • (μ₁ + μ₂)) =
      c_n⁻¹ * (∫ x, f x ∂μ₁ + ∫ x, f x ∂μ₂) := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      integral_add_measure hf_μ₁ hf_μ₂]
  have hsmul : ∫ x, f x ∂((μ univ)⁻¹ • μ) = c⁻¹ * ∫ x, f x ∂μ := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rw [hsmul_n, hsmul]
  have hdiff_id : c_n⁻¹ * (∫ x, f x ∂μ₁ + ∫ x, f x ∂μ₂) - c⁻¹ * ∫ x, f x ∂μ =
      (((c - c₁) * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ) +
        (c * ∫ x, f x ∂μ₂ - c₁ * ∫ x, f x ∂(μ - μ₁))) / (c_n * c) := by
    have hcn0 : c_n ≠ 0 := hcn_pos.ne'
    have hc0 : c ≠ 0 := hc_pos.ne'
    rw [hcn_eq]
    have hc12 : c₁ + c₂ ≠ 0 := by linarith
    field_simp [hcn0, hc0, hc12]
    rw [hI_diff]; ring
  rw [hdiff_id, abs_div, abs_of_pos (mul_pos hcn_pos hc_pos)]
  set Δ₁ := (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (r x) ∂μ₁).toReal
  set Δ₂ := (∫⁻ x, ENNReal.ofReal (r x) ∂μ₂).toReal
  set R := (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal
  have hc₁_le_c : c₁ ≤ c := ENNReal.toReal_mono hμ_fin.ne (hμ₁_le univ)
  have hc₂_nonneg : 0 ≤ c₂ := ENNReal.toReal_nonneg
  have hnum : |((c - c₁) * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ) +
      (c * ∫ x, f x ∂μ₂ - c₁ * ∫ x, f x ∂(μ - μ₁))| ≤ 2 * (Δ₁ + Δ₂) * R := by
    calc |((c - c₁) * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ) +
            (c * ∫ x, f x ∂μ₂ - c₁ * ∫ x, f x ∂(μ - μ₁))|
        ≤ |(c - c₁) * ∫ x, f x ∂μ₁| + |c₂ * ∫ x, f x ∂μ| +
            (|c * ∫ x, f x ∂μ₂| + |c₁ * ∫ x, f x ∂(μ - μ₁)|) := by
          linarith [abs_add_le ((c - c₁) * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ)
            (c * ∫ x, f x ∂μ₂ - c₁ * ∫ x, f x ∂(μ - μ₁)),
            abs_sub ((c - c₁) * ∫ x, f x ∂μ₁) (c₂ * ∫ x, f x ∂μ),
            abs_sub (c * ∫ x, f x ∂μ₂) (c₁ * ∫ x, f x ∂(μ - μ₁))]
      _ = (c - c₁) * |∫ x, f x ∂μ₁| + c₂ * |∫ x, f x ∂μ| +
            (c * |∫ x, f x ∂μ₂| + c₁ * |∫ x, f x ∂(μ - μ₁)|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc₁_le_c),
            abs_of_nonneg hc₂_nonneg, abs_of_pos hc_pos, abs_of_pos hc₁_pos]
      _ ≤ Δ₁ * R + Δ₂ * R + (R * Δ₂ + R * Δ₁) := by
          have h1 : (c - c₁) * |∫ x, f x ∂μ₁| ≤ Δ₁ * R := by
            refine mul_le_mul ?_ hF₁ (abs_nonneg _) (sub_nonneg.mpr hR_le)
            simpa [Δ₁, hR_diff_eq] using hc_diff_le
          have h2 : c₂ * |∫ x, f x ∂μ| ≤ Δ₂ * R :=
            mul_le_mul hc₂_le hF_μ (abs_nonneg _) hR₂_nonneg
          have h3 : c * |∫ x, f x ∂μ₂| ≤ R * Δ₂ :=
            mul_le_mul hc_le_R hF₂ (abs_nonneg _) hR_nonneg
          have h4 : c₁ * |∫ x, f x ∂(μ - μ₁)| ≤ R * Δ₁ := by
            refine mul_le_mul (hc₁_le_c.trans hc_le_R) ?_ (abs_nonneg _) hR_nonneg
            simpa [Δ₁, hR_diff_eq] using hF_diff
          linarith
      _ = 2 * (Δ₁ + Δ₂) * R := by ring
  calc |((c - c₁) * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ) +
          (c * ∫ x, f x ∂μ₂ - c₁ * ∫ x, f x ∂(μ - μ₁))| / (c_n * c)
      ≤ (2 * (Δ₁ + Δ₂) * R) / (c_n * c) :=
        div_le_div_of_nonneg_right hnum (mul_pos hcn_pos hc_pos).le
    _ ≤ (2 * (Δ₁ + Δ₂) * R) / (c₁ * c) := by
        refine div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁_pos hc_pos)
          (mul_le_mul_of_nonneg_right hc₁_le_cn hc_pos.le)

/-- General convergence of `weightedTVDist` for normalized excursion measures
`π_n = ((μ₁ n + μ₂ n) univ)⁻¹ • (μ₁ n + μ₂ n)` toward `π = (μ univ)⁻¹ • μ`
whenever `μ₁ n ≤ μ`, `∫⁻ r d(μ₁ n) → ∫⁻ r dμ < ∞`, and `∫⁻ r d(μ₂ n) → 0`. -/
theorem tendsto_weightedTVDist_ratio_add {r : S → ℝ} (hr : Measurable r) (hr1 : ∀ x, 1 ≤ r x)
    {μ : Measure S} {μ₁ μ₂ : ℕ → Measure S}
    (hμ₁_le : ∀ n, μ₁ n ≤ μ)
    (hμ₁_pos : ∀ᶠ n in atTop, 0 < μ₁ n univ)
    (hμ_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ < ⊤)
    (hμ₁_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (r x) ∂μ)))
    (hμ₁_univ_tendsto : Tendsto (fun n ↦ μ₁ n univ) atTop (𝓝 (μ univ)))
    (hμ₂_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ weightedTVDist r
        (((μ₁ n + μ₂ n) univ)⁻¹ • (μ₁ n + μ₂ n)) ((μ univ)⁻¹ • μ))
      atTop (𝓝 0) := by
  have h1_le_r : ∀ x, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r x) := fun x ↦ by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hr1 x)
  have hμ_fin : μ univ < ⊤ := by
    calc μ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂μ := lintegral_mono h1_le_r
      _ < ⊤ := hμ_r
  have hμ_pos : 0 < μ univ := by
    obtain ⟨n, hn⟩ := hμ₁_pos.exists
    exact lt_of_lt_of_le hn (hμ₁_le n univ)
  have hμ₂_lt_top : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n) < ⊤ := by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hμ₂_tendsto 1 one_pos
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ lt_of_le_of_lt (hN n hn) ENNReal.one_lt_top⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun n ↦
    (2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)).toReal +
          (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)).toReal) *
        (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal) /
      ((μ₁ n univ).toReal * (μ univ).toReal)) ?_ ?_ ?_
  · have hR₁ : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)).toReal) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal) :=
      (ENNReal.continuousAt_toReal hμ_r.ne).tendsto.comp hμ₁_tendsto
    have hR₂ : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)).toReal) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hμ₂_tendsto
      simpa [Function.comp_def] using h
    have hU₁ : Tendsto (fun n ↦ (μ₁ n univ).toReal) atTop (𝓝 (μ univ).toReal) :=
      (ENNReal.continuousAt_toReal hμ_fin.ne).tendsto.comp hμ₁_univ_tendsto
    have hnum : Tendsto (fun n ↦
        2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
             (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)).toReal +
             (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)).toReal) *
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal) atTop (𝓝 0) := by
      have h0 : (2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal + 0) *
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal : ℝ) = 0 := by ring
      rw [← h0]
      exact ((tendsto_const_nhds.sub hR₁).add hR₂).const_mul 2 |>.mul_const _
    have hden : Tendsto (fun n ↦ (μ₁ n univ).toReal * (μ univ).toReal) atTop
        (𝓝 ((μ univ).toReal * (μ univ).toReal)) := hU₁.mul_const _
    have hden_ne : (μ univ).toReal * (μ univ).toReal ≠ 0 := by
      have hp : 0 < (μ univ).toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
      positivity
    have hdiv : Tendsto (fun n ↦
        2 * ((∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal -
             (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)).toReal +
             (∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)).toReal) *
          (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal /
        ((μ₁ n univ).toReal * (μ univ).toReal)) atTop
        (𝓝 (0 / ((μ univ).toReal * (μ univ).toReal))) := hnum.div hden hden_ne
    rwa [zero_div] at hdiv
  · exact Eventually.of_forall fun n ↦ weightedTVDist_nonneg _ _ _
  · filter_upwards [hμ₁_pos, hμ₂_lt_top] with n hn_pos hn₂_fin
    exact weightedTVDist_ratio_add_le hr hr1 (hμ₁_le n) hn_pos hμ_r hn₂_fin

end Papers.arxiv_2206_11738
