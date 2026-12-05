/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2204_12814.Basic

import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.Probability.Kernel.PMF

/-!
# Path Probability Measure for Markov Decision Processes

This module constructs the canonical Borel probability measure `M.pathMeasure d₀ σ` on infinite
paths `ℕ → Q × A` induced by an MDP `M`, initial distribution `d₀`, and strategy `σ`, using
Mathlib's Ionescu–Tulcea trajectory theorem (`ProbabilityTheory.Kernel.trajMeasure`) and TauCeti's
PMF-to-kernel bridge (`ProbabilityTheory.Kernel.ofPMF`).

## Main definitions

* `MDP.pathMeasure`: the Borel probability measure on `(ℕ → Q × A, pathMeasurableSpace Q A)`.
* `MDP.pathProb`: real-valued path probability `Pr_{d₀}^σ(Ω)`.
* `MDP.IsAlmostSureWinningEvent`, `MDP.IsLimitSureWinningEvent`: path-event winning predicates.
* `History.allStatesIn`, `History.anyStateIn`: finite-horizon safety and reachability predicates.

## Main results

* `MDP.isProbabilityMeasure_pathMeasure`: `M.pathMeasure d₀ σ` is a probability measure.
* `MDP.pathProb_ofPath_mem`: finite-horizon prefix probabilities agree with `M.historyDist`.
* `MDP.pathProb_atStepEvent`: exact-step probabilities `Pr_{d₀}^σ(◇^k T) = M_k^σ(T)`.
* `MDP.pathProb_alwaysEvent_eq_iInf`, `MDP.pathProb_reachEvent_eq_iSup`: continuity from above
  and below for safety and reachability events.
* `MDP.pathProb_init_sum`: linearity of path probabilities in the initial distribution `d₀`.
-/

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section HistoryCountableAndPredicates

variable {Q A : Type*}

private def History.toList : History Q A → Q × List (A × Q)
  | .start q => (q, [])
  | .step ρ a q => (ρ.toList.1, (a, q) :: ρ.toList.2)

private theorem History.toList_injective :
    Function.Injective (History.toList (Q := Q) (A := A)) := by
  intro ρ₁ ρ₂ h
  induction ρ₁ generalizing ρ₂ with
  | start q₁ =>
    cases ρ₂ with
    | start q₂ =>
      simp only [History.toList, Prod.mk.injEq, and_true] at h
      rw [h]
    | step ρ₂ a₂ q₂ =>
      simp only [History.toList, Prod.mk.injEq, reduceCtorEq, and_false] at h
  | step ρ₁ a₁ q₁ ih =>
    cases ρ₂ with
    | start q₂ =>
      simp only [History.toList, Prod.mk.injEq, reduceCtorEq, and_false] at h
    | step ρ₂ a₂ q₂ =>
      simp only [History.toList, Prod.mk.injEq, List.cons.injEq] at h
      rcases h with ⟨hq₀, ⟨ha, hq⟩, htail⟩
      have hρ : ρ₁ = ρ₂ := ih (Prod.ext hq₀ htail)
      rw [hρ, ha, hq]

/-- `History Q A` is countable whenever `Q` and `A` are countable. -/
instance History.instCountable [Countable Q] [Countable A] : Countable (History Q A) :=
  History.toList_injective.countable

/-- Every state along a finite history `ρ` lies in `T`. -/
def History.allStatesIn (T : Set Q) : History Q A → Prop
  | .start q => q ∈ T
  | .step ρ _ q => ρ.allStatesIn T ∧ q ∈ T

/-- Characterization of `History.allStatesIn` on `start`. -/
@[simp] theorem History.allStatesIn_start (T : Set Q) (q : Q) :
    (History.start (A := A) q).allStatesIn T ↔ q ∈ T := Iff.rfl

/-- Characterization of `History.allStatesIn` on `step`. -/
@[simp] theorem History.allStatesIn_step (T : Set Q) (ρ : History Q A) (a : A) (q : Q) :
    (History.step ρ a q).allStatesIn T ↔ ρ.allStatesIn T ∧ q ∈ T := Iff.rfl

/-- `History.ofPath π m` satisfies `allStatesIn T` iff every state at steps `0, …, m` lies in
`T`. -/
theorem History.ofPath_allStatesIn_iff (π : ℕ → Q × A) (m : ℕ) (T : Set Q) :
    (History.ofPath π m).allStatesIn T ↔ ∀ j ≤ m, (π j).1 ∈ T := by
  induction m with
  | zero =>
    simp [History.ofPath_zero]
  | succ m ih =>
    simp only [History.ofPath_succ, History.allStatesIn_step, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.of_le_succ hj with hle | rfl
      · exact h1 j hle
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (m + 1) le_rfl⟩

/-- At least one state along a finite history `ρ` lies in `T`. -/
def History.anyStateIn (T : Set Q) : History Q A → Prop
  | .start q => q ∈ T
  | .step ρ _ q => ρ.anyStateIn T ∨ q ∈ T

/-- Characterization of `History.anyStateIn` on `start`. -/
@[simp] theorem History.anyStateIn_start (T : Set Q) (q : Q) :
    (History.start (A := A) q).anyStateIn T ↔ q ∈ T := Iff.rfl

/-- Characterization of `History.anyStateIn` on `step`. -/
@[simp] theorem History.anyStateIn_step (T : Set Q) (ρ : History Q A) (a : A) (q : Q) :
    (History.step ρ a q).anyStateIn T ↔ ρ.anyStateIn T ∨ q ∈ T := Iff.rfl

/-- `History.ofPath π m` satisfies `anyStateIn T` iff some state at steps `0, …, m` lies in
`T`. -/
theorem History.ofPath_anyStateIn_iff (π : ℕ → Q × A) (m : ℕ) (T : Set Q) :
    (History.ofPath π m).anyStateIn T ↔ ∃ j ≤ m, (π j).1 ∈ T := by
  induction m with
  | zero =>
    simp [History.ofPath_zero]
  | succ m ih =>
    simp only [History.ofPath_succ, History.anyStateIn_step, ih]
    constructor
    · rintro (⟨j, hj, hT⟩ | hT)
      · exact ⟨j, Nat.le_succ_of_le hj, hT⟩
      · exact ⟨m + 1, le_rfl, hT⟩
    · rintro ⟨j, hj, hT⟩
      rcases Nat.of_le_succ hj with hle | rfl
      · exact Or.inl ⟨j, hle, hT⟩
      · exact Or.inr hT

/-- Complement duality between `allStatesIn Tᶜ` and `¬ anyStateIn T`. -/
theorem History.allStatesIn_compl_iff (ρ : History Q A) (T : Set Q) :
    ρ.allStatesIn Tᶜ ↔ ¬ ρ.anyStateIn T := by
  induction ρ with
  | start q => simp
  | step ρ a q ih =>
    simp only [History.allStatesIn_step, History.anyStateIn_step, ih, Set.mem_compl_iff, not_or]

end HistoryCountableAndPredicates

section Construction

variable {Q A : Type*}

private def History.ofIicAux (n : ℕ) (x : (i : Finset.Iic n) → Q × A) :
    (k : ℕ) → k ≤ n → History Q A
  | 0, h => .start (x ⟨0, Finset.mem_Iic.mpr h⟩).1
  | k + 1, h =>
      .step (ofIicAux n x k (Nat.le_of_succ_le h))
        (x ⟨k, Finset.mem_Iic.mpr (Nat.le_of_succ_le h)⟩).2
        (x ⟨k + 1, Finset.mem_Iic.mpr h⟩).1

private def History.ofIic (n : ℕ) (x : (i : Finset.Iic n) → Q × A) : History Q A :=
  History.ofIicAux n x n le_rfl

private theorem History.ofIicAux_frestrictLe (π : ℕ → Q × A) (n k : ℕ) (h : k ≤ n) :
    History.ofIicAux n (frestrictLe n π) k h = History.ofPath π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [History.ofIicAux, History.ofPath_succ, frestrictLe_apply]
    rw [ih (Nat.le_of_succ_le h)]

private theorem History.ofIic_frestrictLe (π : ℕ → Q × A) (n : ℕ) :
    History.ofIic n (frestrictLe n π) = History.ofPath π n :=
  History.ofIicAux_frestrictLe π n n le_rfl

private noncomputable def stepPairPMFOfPair (M : MDP Q A) (σ : Strategy Q A)
    (u : History Q A × A) : PMF (Q × A) :=
  (M.delta u.1.last u.2).bind fun q' => (σ (.step u.1 u.2 q')).map fun a' => (q', a')

private noncomputable def stepPairPMF (M : MDP Q A) (σ : Strategy Q A) (n : ℕ)
    (x : (i : Finset.Iic n) → Q × A) : PMF (Q × A) :=
  stepPairPMFOfPair M σ (History.ofIic n x, (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)

private noncomputable def historyPairDist (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (n : ℕ) : PMF (History Q A × A) :=
  (M.historyDist d₀ σ n).bind fun ρ => (σ ρ).map fun a => (ρ, a)

private theorem historyPairDist_zero (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    historyPairDist M d₀ σ 0 =
      (MDP.initPairPMF d₀ σ).map fun qa => (History.start qa.1, qa.2) := by
  unfold historyPairDist
  rw [MDP.historyDist_zero, MDP.initPairPMF_eq, PMF.bind_map, PMF.map_bind]
  congr 1
  funext q
  rw [PMF.map_comp]
  rfl

private theorem historyPairDist_succ (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (n : ℕ) :
    historyPairDist M d₀ σ (n + 1) =
      (historyPairDist M d₀ σ n).bind fun u =>
        (stepPairPMFOfPair M σ u).map fun qa => (History.step u.1 u.2 qa.1, qa.2) := by
  unfold historyPairDist stepPairPMFOfPair
  rw [MDP.historyDist_succ, PMF.bind_bind, PMF.bind_bind]
  congr 1
  funext ρ
  rw [PMF.bind_bind, PMF.bind_map]
  congr 1
  funext a
  rw [PMF.bind_map]
  dsimp only [Function.comp_apply]
  rw [PMF.map_bind]
  congr 1
  funext q'
  rw [PMF.map_comp]
  rfl

private theorem historyPairDist_map_fst (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (n : ℕ) :
    (historyPairDist M d₀ σ n).map Prod.fst = M.historyDist d₀ σ n := by
  unfold historyPairDist
  rw [PMF.map_bind]
  ext ρ
  simp only [PMF.bind_apply]
  have h1 : ∀ ρ' : History Q A,
      ((σ ρ').map fun a => (ρ', a)).map Prod.fst = PMF.pure ρ' := by
    intro ρ'
    rw [PMF.map_comp]
    ext ρ''
    simp only [PMF.map_apply, Function.comp_apply, PMF.pure_apply]
    by_cases h : ρ'' = ρ'
    · subst h
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [h]
  simp_rw [h1, PMF.pure_apply]
  rw [tsum_eq_single ρ]
  · simp
  · intro ρ' hρ'; simp [hρ'.symm]

/-- The canonical Borel probability measure on infinite paths `ℕ → Q × A` generated by MDP `M`,
initial distribution `d₀`, and strategy `σ`. -/
noncomputable def MDP.pathMeasure [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    @MeasureTheory.Measure (ℕ → Q × A) (pathMeasurableSpace Q A) :=
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  ProbabilityTheory.Kernel.trajMeasure (MDP.initPairPMF d₀ σ).toMeasure
    (fun n => ProbabilityTheory.Kernel.ofPMF (stepPairPMF M σ n))

/-- `M.pathMeasure d₀ σ` is a probability measure. -/
instance MDP.isProbabilityMeasure_pathMeasure [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    @IsProbabilityMeasure (ℕ → Q × A) (pathMeasurableSpace Q A) (M.pathMeasure d₀ σ) := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  unfold MDP.pathMeasure
  infer_instance

/-- Real-valued path probability `Pr_{d₀}^σ(Ω)`. -/
noncomputable def MDP.pathProb [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (Ω : Set (ℕ → Q × A)) : ℝ :=
  (M.pathMeasure d₀ σ Ω).toReal

/-- Formula for `M.pathProb`. -/
theorem MDP.pathProb_eq [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (Ω : Set (ℕ → Q × A)) :
    M.pathProb d₀ σ Ω = (M.pathMeasure d₀ σ Ω).toReal := by rfl

/-- `d₀` is almost-sure winning for path event `Ω` if some strategy achieves probability `1`. -/
def MDP.IsAlmostSureWinningEvent [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) : Prop :=
  ∃ σ : Strategy Q A, M.pathProb d₀ σ Ω = 1

/-- Characterization of `M.IsAlmostSureWinningEvent`. -/
theorem MDP.isAlmostSureWinningEvent_iff [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) :
    M.IsAlmostSureWinningEvent d₀ Ω ↔ ∃ σ : Strategy Q A, M.pathProb d₀ σ Ω = 1 :=
  Iff.rfl

/-- `d₀` is limit-sure winning for path event `Ω` if strategies achieve probability arbitrarily
close to `1`. -/
def MDP.IsLimitSureWinningEvent [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ : Strategy Q A, 1 - ε ≤ M.pathProb d₀ σ Ω

/-- Characterization of `M.IsLimitSureWinningEvent`. -/
theorem MDP.isLimitSureWinningEvent_iff [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) :
    M.IsLimitSureWinningEvent d₀ Ω ↔
      ∀ ε : ℝ, 0 < ε → ∃ σ : Strategy Q A, 1 - ε ≤ M.pathProb d₀ σ Ω :=
  Iff.rfl

end Construction

section MeasurabilityAndBasicProperties

variable {Q A : Type*}

/-- Every exact-step event `◇^k T` is measurable in `pathMeasurableSpace Q A`. -/
theorem measurableSet_atStepEvent (k : ℕ) (T : Set Q) :
    @MeasurableSet (ℕ → Q × A) (pathMeasurableSpace Q A) (atStepEvent k T) := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  have heq : atStepEvent (A := A) k T = (fun π : ℕ → Q × A => (π k).1) ⁻¹' T := by
    ext π; exact mem_atStepEvent_iff
  rw [heq]
  have hm : Measurable (fun π : ℕ → Q × A => (π k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  exact hm (by trivial)

/-- Every safety event `□ T` is measurable in `pathMeasurableSpace Q A`. -/
theorem measurableSet_alwaysEvent (T : Set Q) :
    @MeasurableSet (ℕ → Q × A) (pathMeasurableSpace Q A) (alwaysEvent T) := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  have heq : alwaysEvent (A := A) T = ⋂ k : ℕ, atStepEvent k T := by
    ext π; simp [mem_alwaysEvent_iff, mem_atStepEvent_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k => measurableSet_atStepEvent k T

/-- Every reachability event `◇ T` is measurable in `pathMeasurableSpace Q A`. -/
theorem measurableSet_reachEvent (T : Set Q) :
    @MeasurableSet (ℕ → Q × A) (pathMeasurableSpace Q A) (reachEvent T) := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  have heq : reachEvent (A := A) T = ⋃ k : ℕ, atStepEvent k T := by
    ext π; simp [mem_reachEvent_iff, mem_atStepEvent_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun k => measurableSet_atStepEvent k T

/-- Every finite-prefix event `{π | History.ofPath π k ∈ S}` is measurable when `Q, A` are
countable. -/
theorem measurableSet_ofPath_mem [Countable Q] [Countable A] (k : ℕ) (S : Set (History Q A)) :
    @MeasurableSet (ℕ → Q × A) (pathMeasurableSpace Q A) {π | History.ofPath π k ∈ S} := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace (History Q A) := ⊤
  have hmeas : Measurable (fun π : ℕ → Q × A => History.ofPath π k) := by
    have hcomp : (fun π : ℕ → Q × A => History.ofPath π k) =
        History.ofIic k ∘ frestrictLe k := by
      funext π; exact (History.ofIic_frestrictLe π k).symm
    rw [hcomp]
    exact (measurable_of_countable _).comp (measurable_frestrictLe k)
  exact hmeas (by trivial)

/-- The event `{π | Inf(π) = S}` that the set of infinitely-often visited states equals `S` is
measurable when `Q` is countable. -/
theorem measurableSet_infStatesEq [Countable Q] (S : Set Q) :
    @MeasurableSet (ℕ → Q × A) (pathMeasurableSpace Q A)
      {π | {q : Q | ∀ N : ℕ, ∃ i ≥ N, (π i).1 = q} = S} := by
  classical
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  have heq : {π : ℕ → Q × A | {q : Q | ∀ N : ℕ, ∃ i ≥ N, (π i).1 = q} = S} =
      ⋂ q : Q, if q ∈ S then (⋂ N : ℕ, ⋃ i ≥ N, atStepEvent i {q})
        else (⋂ N : ℕ, ⋃ i ≥ N, atStepEvent i {q})ᶜ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff]
    refine forall_congr' fun q => ?_
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceIte, iff_true, Set.mem_iInter, Set.mem_iUnion, mem_atStepEvent_iff,
        Set.mem_singleton_iff, exists_prop]
    · simp only [hq, ↓reduceIte, iff_false, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
        mem_atStepEvent_iff, Set.mem_singleton_iff, exists_prop]
  rw [heq]
  refine MeasurableSet.iInter fun q => ?_
  have hio : MeasurableSet (⋂ N : ℕ, ⋃ i ≥ N, atStepEvent (A := A) i {q}) :=
    MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun i =>
        MeasurableSet.iUnion fun _ => measurableSet_atStepEvent i {q}
  by_cases hq : q ∈ S
  · simpa [hq] using hio
  · simpa [hq] using hio.compl

/-- `0 ≤ M.pathProb d₀ σ Ω`. -/
theorem MDP.pathProb_nonneg [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (Ω : Set (ℕ → Q × A)) :
    0 ≤ M.pathProb d₀ σ Ω :=
  ENNReal.toReal_nonneg

/-- `M.pathProb d₀ σ Ω ≤ 1`. -/
theorem MDP.pathProb_le_one [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (Ω : Set (ℕ → Q × A)) :
    M.pathProb d₀ σ Ω ≤ 1 := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := M.pathMeasure d₀ σ))

/-- `M.pathProb d₀ σ Set.univ = 1`. -/
@[simp] theorem MDP.pathProb_univ [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    M.pathProb d₀ σ Set.univ = 1 := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  simp [MDP.pathProb]

/-- `M.pathProb d₀ σ ∅ = 0`. -/
@[simp] theorem MDP.pathProb_empty [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    M.pathProb d₀ σ ∅ = 0 := by
  simp [MDP.pathProb]

/-- Monotonicity of `M.pathProb`. -/
theorem MDP.pathProb_mono [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω₁ Ω₂ : Set (ℕ → Q × A)}
    (h : Ω₁ ⊆ Ω₂) :
    M.pathProb d₀ σ Ω₁ ≤ M.pathProb d₀ σ Ω₂ := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

/-- Complement formula for measurable path events. -/
theorem MDP.pathProb_compl [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω : Set (ℕ → Q × A)}
    (hΩ : @MeasurableSet _ (pathMeasurableSpace Q A) Ω) :
    M.pathProb d₀ σ Ωᶜ = 1 - M.pathProb d₀ σ Ω := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb
  rw [prob_compl_eq_one_sub hΩ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Additivity of `M.pathProb` for disjoint measurable events. -/
theorem MDP.pathProb_union_disjoint [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω₁ Ω₂ : Set (ℕ → Q × A)}
    (hdisj : Disjoint Ω₁ Ω₂) (hΩ₂ : @MeasurableSet _ (pathMeasurableSpace Q A) Ω₂) :
    M.pathProb d₀ σ (Ω₁ ∪ Ω₂) = M.pathProb d₀ σ Ω₁ + M.pathProb d₀ σ Ω₂ := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb
  rw [measure_union hdisj hΩ₂, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- A countable union of probability-zero events has probability zero. -/
theorem MDP.pathProb_iUnion_eq_zero [Countable Q] [Countable A] {ι : Sort*} [Countable ι]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (E : ι → Set (ℕ → Q × A))
    (h0 : ∀ i, M.pathProb d₀ σ (E i) = 0) :
    M.pathProb d₀ σ (⋃ i, E i) = 0 := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb at h0 ⊢
  have hmeas0 : ∀ i, M.pathMeasure d₀ σ (E i) = 0 := fun i =>
    (ENNReal.toReal_eq_zero_iff _).mp (h0 i) |>.resolve_right (measure_ne_top _ _)
  rw [measure_iUnion_null hmeas0, ENNReal.toReal_zero]

/-- Continuity from above for antitone sequences of measurable path events. -/
theorem MDP.pathProb_iInter_antitone [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {E : ℕ → Set (ℕ → Q × A)}
    (hm : ∀ k, @MeasurableSet _ (pathMeasurableSpace Q A) (E k)) (hanti : Antitone E) :
    M.pathProb d₀ σ (⋂ k, E k) = ⨅ k : ℕ, M.pathProb d₀ σ (E k) := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  have hlim : Filter.Tendsto (fun k => M.pathMeasure d₀ σ (E k)) Filter.atTop
      (nhds (M.pathMeasure d₀ σ (⋂ k, E k))) :=
    tendsto_measure_iInter_atTop (fun k => (hm k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hlimR : Filter.Tendsto (fun k => M.pathProb d₀ σ (E k)) Filter.atTop
      (nhds (M.pathProb d₀ σ (⋂ k, E k))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
  have hantiR : Antitone (fun k => M.pathProb d₀ σ (E k)) :=
    fun i j hij => M.pathProb_mono d₀ σ (hanti hij)
  have hbd : BddBelow (Set.range fun k => M.pathProb d₀ σ (E k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact M.pathProb_nonneg d₀ σ (E k)⟩
  exact tendsto_nhds_unique hlimR (tendsto_atTop_ciInf hantiR hbd)

/-- Continuity from below for monotone sequences of measurable path events. -/
theorem MDP.pathProb_iUnion_monotone [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {E : ℕ → Set (ℕ → Q × A)}
    (hmono : Monotone E) :
    M.pathProb d₀ σ (⋃ k, E k) = ⨆ k : ℕ, M.pathProb d₀ σ (E k) := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  have hlim : Filter.Tendsto (fun k => M.pathMeasure d₀ σ (E k)) Filter.atTop
      (nhds (M.pathMeasure d₀ σ (⋃ k, E k))) :=
    tendsto_measure_iUnion_atTop hmono
  have hlimR : Filter.Tendsto (fun k => M.pathProb d₀ σ (E k)) Filter.atTop
      (nhds (M.pathProb d₀ σ (⋃ k, E k))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
  have hmonoR : Monotone (fun k => M.pathProb d₀ σ (E k)) :=
    fun i j hij => M.pathProb_mono d₀ σ (hmono hij)
  have hbd : BddAbove (Set.range fun k => M.pathProb d₀ σ (E k)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact M.pathProb_le_one d₀ σ (E k)⟩
  exact tendsto_nhds_unique hlimR (tendsto_atTop_ciSup hmonoR hbd)

end MeasurabilityAndBasicProperties

section MarginalsAndLinearity

variable {Q A : Type*}

private theorem map_pathMeasure_ofPath_pair [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (n : ℕ) :
    let _ : MeasurableSpace Q := ⊤
    let _ : MeasurableSpace A := ⊤
    let _ : MeasurableSpace (History Q A) := ⊤
    (M.pathMeasure d₀ σ).map (fun π => (History.ofPath π n, (π n).2)) =
      (historyPairDist M d₀ σ n).toMeasure := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace (History Q A) := ⊤
  let μ₀ : Measure (Q × A) := (MDP.initPairPMF d₀ σ).toMeasure
  let κ : (k : ℕ) → Kernel (Π i : Finset.Iic k, Q × A) (Q × A) :=
    fun k => Kernel.ofPMF (stepPairPMF M σ k)
  let Φ : (k : ℕ) → (Π i : Finset.Iic k, Q × A) → History Q A × A :=
    fun k x => (History.ofIic k x, (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2)
  have hΦ : ∀ k (π : ℕ → Q × A),
      Φ k (frestrictLe k π) = (History.ofPath π k, (π k).2) := by
    intro k π
    simp [Φ, History.ofIic_frestrictLe]
  have hmain : ∀ k, ((Kernel.trajMeasure (X := fun _ => Q × A) μ₀ κ).map (frestrictLe k)).map
      (Φ k) = (historyPairDist M d₀ σ k).toMeasure := by
    intro k
    induction k with
    | zero =>
      have h0 : (Kernel.trajMeasure (X := fun _ => Q × A) μ₀ κ).map (frestrictLe 0) =
          μ₀.map (MeasurableEquiv.piUnique _).symm := by
        rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
      rw [h0, Measure.map_map (measurable_of_countable _) (MeasurableEquiv.measurable _)]
      have hf : Φ 0 ∘ (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Q × A)).symm =
          fun qa : Q × A => (History.start qa.1, qa.2) := by
        funext qa
        simp [Φ, History.ofIic, History.ofIicAux, MeasurableEquiv.piUnique]
      rw [hf, historyPairDist_zero]
      exact (PMF.toMeasure_map (fun qa : Q × A => (History.start qa.1, qa.2))
        (MDP.initPairPMF d₀ σ) (measurable_of_countable _))
    | succ k ih =>
      let stepMap : (History Q A × A) × (Q × A) → History Q A × A :=
        fun p => (History.step p.1.1 p.1.2 p.2.1, p.2.2)
      have hcomp : (fun π : ℕ → Q × A => Φ (k + 1) (frestrictLe (k + 1) π)) =
          (fun p : (Π i : Finset.Iic k, Q × A) × (Q × A) => stepMap (Φ k p.1, p.2)) ∘
            (fun π : ℕ → Q × A => (frestrictLe k π, π (k + 1))) := by
        funext π
        simp [Φ, stepMap, History.ofIic_frestrictLe, History.ofPath_succ]
      have hfm : Measurable (frestrictLe (π := fun _ : ℕ => Q × A) (k + 1)) :=
        measurable_frestrictLe (k + 1)
      have hfm₁ : Measurable (fun π : ℕ → Q × A => (frestrictLe k π, π (k + 1))) :=
        (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      rw [Measure.map_map (measurable_of_countable (Φ (k + 1))) hfm]
      change (Kernel.trajMeasure (X := fun _ => Q × A) μ₀ κ).map
          (fun π => Φ (k + 1) (frestrictLe (k + 1) π)) = _
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) hfm₁,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      refine Measure.ext_of_singleton fun z => ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z),
        Measure.compProd_apply
          ((measurable_of_countable _) (measurableSet_singleton z))]
      have hslice : ∀ x : Π i : Finset.Iic k, Q × A,
          κ k x (Prod.mk x ⁻¹' ((fun p => stepMap (Φ k p.1, p.2)) ⁻¹' {z})) =
            ((stepPairPMFOfPair M σ (Φ k x)).map
              fun qa => (History.step (Φ k x).1 (Φ k x).2 qa.1, qa.2)) z := by
        intro x
        simp only [κ, Kernel.ofPMF_apply]
        rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
          PMF.toOuterMeasure_apply, PMF.map_apply]
        refine tsum_congr fun y => ?_
        by_cases hy : z = (History.step (Φ k x).1 (Φ k x).2 y.1, y.2)
        · have hy' : stepMap (Φ k x, y) = z := hy.symm
          simp [stepPairPMF, Φ, hy, hy']
        · have hy' : stepMap (Φ k x, y) ≠ z := fun h => hy h.symm
          simp [stepPairPMF, Φ, hy, hy']
      simp_rw [hslice]
      let f : History Q A × A → ℝ≥0∞ := fun u =>
        ((stepPairPMFOfPair M σ u).map fun qa => (History.step u.1 u.2 qa.1, qa.2)) z
      have hlin := lintegral_map
        (μ := (Kernel.trajMeasure (X := fun _ => Q × A) μ₀ κ).map (frestrictLe k))
        (measurable_of_countable f) (measurable_of_countable (Φ k))
      rw [← hlin, ih,
        lintegral_countable', PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
        historyPairDist_succ, PMF.bind_apply]
      refine tsum_congr fun u => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), mul_comm]
  dsimp only
  have heq : (fun π : ℕ → Q × A => (History.ofPath π n, (π n).2)) =
      Φ n ∘ frestrictLe n := by
    funext π; exact (hΦ n π).symm
  have hfn : Measurable (frestrictLe (π := fun _ : ℕ => Q × A) n) := measurable_frestrictLe n
  rw [heq, ← Measure.map_map (measurable_of_countable (Φ n)) hfn]
  exact hmain n

/-- Finite-horizon prefix events have probability equal to `probMass (M.historyDist d₀ σ k) S`. -/
theorem MDP.pathProb_ofPath_mem [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) (S : Set (History Q A)) :
    M.pathProb d₀ σ {π | History.ofPath π k ∈ S} = probMass (M.historyDist d₀ σ k) S := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace (History Q A) := ⊤
  have hofPath_meas : Measurable (fun π : ℕ → Q × A => History.ofPath π k) := by
    have hc : (fun π : ℕ → Q × A => History.ofPath π k) =
        History.ofIic k ∘ frestrictLe k := by
      funext π; exact (History.ofIic_frestrictLe π k).symm
    rw [hc]
    exact (measurable_of_countable _).comp (measurable_frestrictLe k)
  have hmap : (M.pathMeasure d₀ σ).map (fun π => History.ofPath π k) =
      (M.historyDist d₀ σ k).toMeasure := by
    have hcomp : (fun π : ℕ → Q × A => History.ofPath π k) =
        Prod.fst ∘ (fun π => (History.ofPath π k, (π k).2)) := rfl
    have hpair_meas : Measurable (fun π : ℕ → Q × A => (History.ofPath π k, (π k).2)) :=
      hofPath_meas.prodMk (measurable_snd.comp (measurable_pi_apply k))
    rw [hcomp, ← Measure.map_map measurable_fst hpair_meas,
      map_pathMeasure_ofPath_pair M d₀ σ k,
      PMF.toMeasure_map Prod.fst (historyPairDist M d₀ σ k) measurable_fst,
      historyPairDist_map_fst]
  rw [MDP.pathProb_eq, probMass_eq_toOuterMeasure]
  have hpre : {π : ℕ → Q × A | History.ofPath π k ∈ S} =
      (fun π => History.ofPath π k) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply hofPath_meas trivial, hmap,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply (s := S) _ trivial]

/-- The cylinder event of a finite history `ρ` has probability `M.historyProb d₀ σ ρ`. -/
theorem MDP.pathProb_cylinder [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (ρ : History Q A) :
    M.pathProb d₀ σ {π | History.ofPath π ρ.len = ρ} = M.historyProb d₀ σ ρ := by
  have h := M.pathProb_ofPath_mem d₀ σ ρ.len {ρ}
  simpa only [Set.mem_singleton_iff, probMass_singleton, MDP.historyDist_apply_toReal,
    ↓reduceIte] using h

/-- Exact-step reachability probability equals the step-`k` state distribution mass:
`Pr_{d₀}^σ(◇^k T) = M_k^σ(T)`. -/
theorem MDP.pathProb_atStepEvent [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) (T : Set Q) :
    M.pathProb d₀ σ (atStepEvent k T) = probMass (M.dist d₀ σ k) T := by
  have heq : atStepEvent (A := A) k T = {π | History.ofPath π k ∈ History.last ⁻¹' T} := by
    ext π
    simp [mem_atStepEvent_iff, History.last_ofPath]
  rw [heq, M.pathProb_ofPath_mem d₀ σ k (History.last ⁻¹' T), MDP.dist_eq_map_last, probMass_map]

/-- Finite-horizon safety probability equals
`probMass (M.historyDist d₀ σ m) {ρ | ρ.allStatesIn T}`. -/
theorem MDP.pathProb_alwaysUpTo [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m : ℕ) (T : Set Q) :
    M.pathProb d₀ σ {π | ∀ j ≤ m, (π j).1 ∈ T} =
      probMass (M.historyDist d₀ σ m) {ρ | ρ.allStatesIn T} := by
  have heq : {π : ℕ → Q × A | ∀ j ≤ m, (π j).1 ∈ T} =
      {π | History.ofPath π m ∈ {ρ | ρ.allStatesIn T}} := by
    ext π; exact (History.ofPath_allStatesIn_iff π m T).symm
  rw [heq, M.pathProb_ofPath_mem]

/-- Finite-horizon reachability probability equals
`probMass (M.historyDist d₀ σ m) {ρ | ρ.anyStateIn T}`. -/
theorem MDP.pathProb_reachUpTo [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m : ℕ) (T : Set Q) :
    M.pathProb d₀ σ {π | ∃ j ≤ m, (π j).1 ∈ T} =
      probMass (M.historyDist d₀ σ m) {ρ | ρ.anyStateIn T} := by
  have heq : {π : ℕ → Q × A | ∃ j ≤ m, (π j).1 ∈ T} =
      {π | History.ofPath π m ∈ {ρ | ρ.anyStateIn T}} := by
    ext π; exact (History.ofPath_anyStateIn_iff π m T).symm
  rw [heq, M.pathProb_ofPath_mem]

/-- Continuity from above for `□ T`. -/
theorem MDP.pathProb_alwaysEvent_eq_iInf [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (T : Set Q) :
    M.pathProb d₀ σ (alwaysEvent T) =
      ⨅ m : ℕ, M.pathProb d₀ σ {π | ∀ j ≤ m, (π j).1 ∈ T} := by
  have heq : alwaysEvent (A := A) T = ⋂ m : ℕ, {π : ℕ → Q × A | ∀ j ≤ m, (π j).1 ∈ T} := by
    ext π
    simp only [mem_alwaysEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h _ j _ => h j, fun h m => h m m le_rfl⟩
  rw [heq]
  refine M.pathProb_iInter_antitone d₀ σ (fun m => ?_)
    (fun m₁ m₂ hle π h j hj => h j (hj.trans hle))
  have hmem : {π : ℕ → Q × A | ∀ j ≤ m, (π j).1 ∈ T} =
      {π | History.ofPath π m ∈ {ρ | ρ.allStatesIn T}} := by
    ext π; exact (History.ofPath_allStatesIn_iff π m T).symm
  rw [hmem]
  exact measurableSet_ofPath_mem m _

/-- Continuity from below for `◇ T`. -/
theorem MDP.pathProb_reachEvent_eq_iSup [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (T : Set Q) :
    M.pathProb d₀ σ (reachEvent T) =
      ⨆ m : ℕ, M.pathProb d₀ σ {π | ∃ j ≤ m, (π j).1 ∈ T} := by
  have heq : reachEvent (A := A) T = ⋃ m : ℕ, {π : ℕ → Q × A | ∃ j ≤ m, (π j).1 ∈ T} := by
    ext π
    simp only [mem_reachEvent_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩
  rw [heq]
  exact M.pathProb_iUnion_monotone d₀ σ fun m₁ m₂ hle π ⟨j, hj, hT⟩ => ⟨j, hj.trans hle, hT⟩

/-- Complement identity `Pr_{d₀}^σ(◇ T) + Pr_{d₀}^σ(□ Tᶜ) = 1`. -/
theorem MDP.pathProb_reachEvent_add_alwaysEvent_compl [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (T : Set Q) :
    M.pathProb d₀ σ (reachEvent T) + M.pathProb d₀ σ (alwaysEvent Tᶜ) = 1 := by
  have hcompl : alwaysEvent (A := A) Tᶜ = (reachEvent T)ᶜ := by
    ext π; simp [mem_alwaysEvent_iff, mem_reachEvent_iff]
  rw [hcompl, M.pathProb_compl d₀ σ (measurableSet_reachEvent T)]
  ring

/-- `M_k^σ(T) ≤ Pr_{d₀}^σ(◇ T)` for every step `k`. -/
theorem MDP.probMass_dist_le_pathProb_reachEvent [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) (T : Set Q) :
    probMass (M.dist d₀ σ k) T ≤ M.pathProb d₀ σ (reachEvent T) := by
  rw [← M.pathProb_atStepEvent d₀ σ k T]
  exact M.pathProb_mono d₀ σ fun π h => mem_reachEvent_iff.mpr ⟨k, mem_atStepEvent_iff.mp h⟩

/-- `M.pathMeasure` decomposes linearly over the initial distribution `d₀`. -/
theorem MDP.pathMeasure_apply_eq_tsum [Countable Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω : Set (ℕ → Q × A)}
    (hΩ : @MeasurableSet _ (pathMeasurableSpace Q A) Ω) :
    M.pathMeasure d₀ σ Ω = ∑' q : Q, d₀ q * M.pathMeasure (PMF.pure q) σ Ω := by
  let _ : MeasurableSpace Q := ⊤
  let _ : MeasurableSpace A := ⊤
  have hinit : MDP.initPairPMF d₀ σ = d₀.bind fun q => MDP.initPairPMF (PMF.pure q) σ := by
    simp only [MDP.initPairPMF_eq, PMF.pure_bind]
  have hmeas : M.pathMeasure d₀ σ =
      Kernel.ofFunOfCountable (fun q => M.pathMeasure (PMF.pure q) σ) ∘ₘ d₀.toMeasure := by
    unfold MDP.pathMeasure
    dsimp only
    rw [hinit, PMF.toMeasure_bind]
    simp only [Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (MeasurableEquiv.measurable _), Measure.comp_assoc]
    congr 1
    ext q : 1
    rw [Kernel.comp_apply, Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.ofPMF_apply]
    rfl
  rw [hmeas, Measure.bind_apply hΩ (Kernel.aemeasurable _), lintegral_countable']
  refine tsum_congr fun q => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), mul_comm]
  rfl

/-- For finite state spaces, `M.pathProb d₀ σ Ω` is the `d₀`-weighted sum of pure-state
probabilities. -/
theorem MDP.pathProb_init_sum [Fintype Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω : Set (ℕ → Q × A)}
    (hΩ : @MeasurableSet _ (pathMeasurableSpace Q A) Ω) :
    M.pathProb d₀ σ Ω = ∑ q : Q, (d₀ q).toReal * M.pathProb (PMF.pure q) σ Ω := by
  let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
  unfold MDP.pathProb
  rw [M.pathMeasure_apply_eq_tsum d₀ σ hΩ, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun q _ => ENNReal.toReal_mul
  · intro q _
    exact ENNReal.mul_ne_top (pmf_apply_ne_top d₀ q) (measure_ne_top _ _)

/-- A strategy achieves probability `1` from `d₀` iff it achieves probability `1` from every state
in `Supp(d₀)`. -/
theorem MDP.pathProb_eq_one_iff_forall_support [Finite Q] [Countable A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {Ω : Set (ℕ → Q × A)}
    (hΩ : @MeasurableSet _ (pathMeasurableSpace Q A) Ω) :
    M.pathProb d₀ σ Ω = 1 ↔ ∀ q ∈ d₀.support, M.pathProb (PMF.pure q) σ Ω = 1 := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [M.pathProb_init_sum d₀ σ hΩ]
  have hsum1 : ∑ q : Q, (d₀ q).toReal = 1 := by
    have := probMass_univ d₀
    rw [probMass_eq_sum] at this
    simpa using this
  constructor
  · intro h1 q hq
    by_contra hne
    have hlt : M.pathProb (PMF.pure q) σ Ω < 1 :=
      lt_of_le_of_ne (M.pathProb_le_one (PMF.pure q) σ Ω) hne
    have hpos : 0 < (d₀ q).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff d₀ q).mp hq) (pmf_apply_ne_top d₀ q)
    have hstrict :
        ∑ x : Q, (d₀ x).toReal * M.pathProb (PMF.pure x) σ Ω < ∑ x : Q, (d₀ x).toReal := by
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (M.pathProb_le_one (PMF.pure x) σ Ω)
      · exact mul_lt_of_lt_one_right hpos hlt
    linarith
  · intro hall
    calc ∑ q : Q, (d₀ q).toReal * M.pathProb (PMF.pure q) σ Ω
        = ∑ q : Q, (d₀ q).toReal := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : q ∈ d₀.support
          · rw [hall q hq, mul_one]
          · rw [PMF.mem_support_iff, not_not] at hq
            simp [hq]
      _ = 1 := hsum1

end MarginalsAndLinearity

end Papers.arxiv_2204_12814
