module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07006.Model
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Simulation

/-!
# Stochastic Ring Network: Multiclass Queueing Network Formulation and Coupling

Formalization of Section 4 (`\label{sec: multiclass network description}`) and the sample-path
coupling of Appendix A (`\label{Lemma: coupling}`) of *Stability of a Stochastic Ring Network*
(`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager, Michel Mandjes, Sem Borst).

## Main declarations

* `NetworkClass`, `MulticlassUnitVec`,
  `MulticlassState`, `emptyMulticlassState`,
  `multiclassQueue`, `multiclassNorm`,
  `multiclassNorm_eq_zero_iff`, `finite_multiclassState_norm_le`:
  customer classes `𝒦`, on-ring occupancy vectors `𝒱`, multiclass network state space `𝒮²`,
  queue-length norm `‖x‖`, and finiteness of norm balls.
* `routingMatrix`, `incidenceMatrix`: routing matrix `P` and
  station-class incidence matrix `C`, with entrywise bounds and row/column sums.
* `multiclassStep`, `multiclassKernel`: deterministic one-step
  multiclass network transition map and Markov kernel `X²(·)`.
* `cellEquivUnitVec`, `stateEquiv`, `stateEquiv_empty`,
  `stateEquiv_roundaboutStep`,
  `roundaboutKernel_apply_singleton_eq_multiclassKernel`,
  `isStable_iff_multiclassKernel_isPositiveRecurrent`: canonical bijection
  `f : 𝒮¹ ≃ 𝒮²`, preservation of one-step dynamics and transition probabilities, and transfer of
  stability (positive recurrence at the empty state).
* `CouplingSpace`, `couplingMeasure`,
  `couplingStepNoise`, `coupledRoundabout`,
  `coupledMulticlass`, `hasLaw_coupledRoundabout`,
  `hasLaw_coupledMulticlass`, `coupling_roundabout_multiclass`,
  `coupling_roundabout_multiclass_eq`: simultaneous realization of `X¹(·)` and
  `X²(·)` on `(ℤ_+ × 𝒦) → [0, 1]` and sample-path coupling `f(X¹(ω, t)) = X²(ω, t)`.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec4.tex` (`\label{sec: multiclass network description}`,
  `\label{Eqn: routing matrix}`, `\label{Lemma: coupling}`): `NetworkClass`, `MulticlassUnitVec`,
  `MulticlassState`, `routingMatrix`, `incidenceMatrix`, `multiclassKernel`, `stateEquiv`,
  `coupling_roundabout_multiclass`.
* `Stability1_9_secA.tex` (`\label{sec: appendix equality markov chains}`,
  `\label{eq: CA update queue}`–`\label{eq: QN update cell}`,
  `\label{Eqn: bijective property coupling (proof)}`): `coupledRoundabout`, `coupledMulticlass`,
  `hasLaw_coupledRoundabout`, `hasLaw_coupledMulticlass`, `coupling_roundabout_multiclass`,
  `coupling_roundabout_multiclass_eq`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology Fin.NatCast unitInterval

namespace Papers.arxiv_2206_07006

/-! ### 1. Customer classes, multiclass state space, and norm balls -/

/-- Set of customer classes `𝒦 = { (i, j) : i ∈ {0, ..., L - 1}, j ∈ {0, ..., L} }`:
`(i, 0)` represents external arrivals at station `i`, and `(i, j.succ)` represents type-`j`
vehicles at station `i`. -/
abbrev NetworkClass (L : ℕ) : Type := Fin L × Fin (L + 1)

/-- Indicator unit-or-zero vector space `𝒱 = { v ∈ {0, 1}^L : ∑_j v_j ≤ 1 }` encoding at most
one on-ring vehicle at a single station. -/
abbrev MulticlassUnitVec (L : ℕ) : Type :=
  { v : Fin L → ℕ // (∀ j, v j ≤ 1) ∧ ∑ j : Fin L, v j ≤ 1 }

/-- State space `𝒮² = (ℤ_+ × 𝒱)^L` of the multiclass queueing network Markov chain `X²(·)`. -/
abbrev MulticlassState (L : ℕ) : Type := Fin L → ℕ × MulticlassUnitVec L

/-- The completely empty state in `MulticlassState L` with all queue lengths equal to `0`. -/
def emptyMulticlassState (L : ℕ) : MulticlassState L :=
  fun _ ↦ (0, ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le 1, by simp⟩)

/-- Coordinate evaluation of `emptyMulticlassState L` at station `i`. -/
@[simp, grind =]
theorem emptyMulticlassState_apply (L : ℕ) (i : Fin L) :
    emptyMulticlassState L i = (0, ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le 1, by simp⟩) := rfl

/-- Queue length `Q^2_{ij}` for customer class `c = (i, j) : NetworkClass L` in state
`x : MulticlassState L`. -/
def multiclassQueue {L : ℕ} (x : MulticlassState L) (c : NetworkClass L) : ℕ :=
  Fin.cases (x c.1).1 (fun j ↦ (x c.1).2.1 j) c.2

/-- Unfolding identity for `multiclassQueue`. -/
theorem multiclassQueue_def {L : ℕ} (x : MulticlassState L) (c : NetworkClass L) :
    multiclassQueue x c = Fin.cases (x c.1).1 (fun j ↦ (x c.1).2.1 j) c.2 := rfl

/-- Evaluation of `multiclassQueue` at external queue `(i, 0)`. -/
@[simp, grind =]
theorem multiclassQueue_zero {L : ℕ} (x : MulticlassState L) (i : Fin L) :
    multiclassQueue x (i, 0) = (x i).1 := rfl

/-- Evaluation of `multiclassQueue` at on-ring class `(i, j.succ)`. -/
@[simp, grind =]
theorem multiclassQueue_succ {L : ℕ} (x : MulticlassState L) (i j : Fin L) :
    multiclassQueue x (i, j.succ) = (x i).2.1 j := rfl

/-- Every class queue is `0` in `emptyMulticlassState L`. -/
@[simp, grind =]
theorem multiclassQueue_empty (L : ℕ) (c : NetworkClass L) :
    multiclassQueue (emptyMulticlassState L) c = 0 := by
  rcases c with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Every on-ring class queue `(i, j.succ)` has occupancy at most `1`. -/
theorem multiclassQueue_succ_le_one {L : ℕ} (x : MulticlassState L) (i j : Fin L) :
    multiclassQueue x (i, j.succ) ≤ 1 :=
  (x i).2.2.1 j

/-- At every station `i`, the total number of on-ring customers across classes `(i, j.succ)` is
at most `1`. -/
theorem sum_multiclassQueue_succ_le_one {L : ℕ} (x : MulticlassState L) (i : Fin L) :
    ∑ j : Fin L, multiclassQueue x (i, j.succ) ≤ 1 :=
  (x i).2.2.2

/-- Two states in `MulticlassState L` are equal if and only if all their class queue lengths
agree. -/
theorem ext_multiclassQueue {L : ℕ} {x y : MulticlassState L}
    (h : ∀ c : NetworkClass L, multiclassQueue x c = multiclassQueue y c) : x = y := by
  funext i
  exact Prod.ext (h (i, 0)) (Subtype.ext (funext fun j ↦ h (i, j.succ)))

/-- Total queue-length norm `‖x‖ = ∑_{c ∈ 𝒦} Q^2_c` on `MulticlassState L`. -/
def multiclassNorm {L : ℕ} (x : MulticlassState L) : ℕ :=
  ∑ c : NetworkClass L, multiclassQueue x c

/-- Unfolding identity for `multiclassNorm`. -/
theorem multiclassNorm_def {L : ℕ} (x : MulticlassState L) :
    multiclassNorm x = ∑ c : NetworkClass L, multiclassQueue x c := rfl

/-- Decomposition of `multiclassNorm x` by station `i : Fin L`. -/
theorem multiclassNorm_eq_sum_station {L : ℕ} (x : MulticlassState L) :
    multiclassNorm x = ∑ i : Fin L, ((x i).1 + ∑ j : Fin L, (x i).2.1 j) := by
  rw [multiclassNorm_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp

/-- `emptyMulticlassState L` has total queue-length norm `0`. -/
@[simp, grind =]
theorem multiclassNorm_empty (L : ℕ) : multiclassNorm (emptyMulticlassState L) = 0 := by
  simp [multiclassNorm_def]

/-- A multiclass network state has norm zero if and only if it is `emptyMulticlassState L`. -/
@[simp, grind =]
theorem multiclassNorm_eq_zero_iff {L : ℕ} (x : MulticlassState L) :
    multiclassNorm x = 0 ↔ x = emptyMulticlassState L := by
  refine ⟨fun h ↦ ext_multiclassQueue fun c ↦ ?_, fun h ↦ by simp [h]⟩
  rw [multiclassQueue_empty]
  exact Finset.sum_eq_zero_iff.mp h c (Finset.mem_univ c)

/-- For every `K : ℕ`, the norm ball `{x : MulticlassState L | multiclassNorm x ≤ K}` is
finite. -/
theorem finite_multiclassState_norm_le (L K : ℕ) :
    {x : MulticlassState L | multiclassNorm x ≤ K}.Finite := by
  let f : {x : MulticlassState L // multiclassNorm x ≤ K} → NetworkClass L → Fin (K + 1) :=
    fun x c ↦ ⟨multiclassQueue x.1 c, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans x.2)⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply ext_multiclassQueue
    intro c
    exact congrArg Fin.val (congrFun hxy c)
  have : Finite {x : MulticlassState L // multiclassNorm x ≤ K} := Finite.of_injective f hfinj
  exact Set.toFinite _

/-! ### 2. Routing matrix `P` and station-class incidence matrix `C` -/

section Matrices

-- `\eqref{Eqn: routing matrix}` (`Stability1_9_sec4.tex:66-76`).
/-- Substochastic routing matrix `P` on `NetworkClass L`: a class-`(i, 0)` customer routes
deterministically to `(i + 1, i.succ)`, and a class-`(i, j.succ)` customer routes to
`(i + 1, j.succ)` with probability `1 - q_{ij}` (and departs otherwise). -/
noncomputable def routingMatrix {L : ℕ} [NeZero L] (net : RingNetwork L) :
    Matrix (NetworkClass L) (NetworkClass L) ℝ :=
  Matrix.of fun ij kl ↦
    Fin.cases
      (if kl = (ij.1 + 1, ij.1.succ) then (1 : ℝ) else 0)
      (fun j ↦ if kl = (ij.1 + 1, j.succ) then 1 - net.q ij.1 j else 0)
      ij.2

/-- Entrywise unfolding of `routingMatrix`. -/
theorem routingMatrix_def {L : ℕ} [NeZero L] (net : RingNetwork L) (ij kl : NetworkClass L) :
    routingMatrix net ij kl =
      Fin.cases
        (if kl = (ij.1 + 1, ij.1.succ) then (1 : ℝ) else 0)
        (fun j ↦ if kl = (ij.1 + 1, j.succ) then 1 - net.q ij.1 j else 0)
        ij.2 := rfl

/-- Routing transition probabilities from external queue `(i, 0)`. -/
@[simp, grind =]
theorem routingMatrix_zero_apply {L : ℕ} [NeZero L] (net : RingNetwork L) (i : Fin L)
    (kl : NetworkClass L) :
    routingMatrix net (i, 0) kl = if kl = (i + 1, i.succ) then 1 else 0 := rfl

/-- Routing transition probabilities from on-ring class `(i, j.succ)`. -/
@[simp, grind =]
theorem routingMatrix_succ_apply {L : ℕ} [NeZero L] (net : RingNetwork L) (i j : Fin L)
    (kl : NetworkClass L) :
    routingMatrix net (i, j.succ) kl = if kl = (i + 1, j.succ) then 1 - net.q i j else 0 := rfl

private lemma fin_zero_ne_succ {L : ℕ} (j : Fin L) : (0 : Fin (L + 1)) ≠ j.succ :=
  (Fin.succ_ne_zero j).symm

/-- Exogenous arrival classes `(k, 0)` receive zero internal routing from every class. -/
theorem routingMatrix_apply_zero {L : ℕ} [NeZero L] (net : RingNetwork L) (ij : NetworkClass L)
    (k : Fin L) :
    routingMatrix net ij (k, 0) = 0 := by
  rcases ij with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => simp [fin_zero_ne_succ]
  | succ j => simp [fin_zero_ne_succ]

/-- Every entry of the routing matrix `P` is nonnegative. -/
theorem routingMatrix_nonneg {L : ℕ} [NeZero L] (net : RingNetwork L)
    (ij kl : NetworkClass L) : 0 ≤ routingMatrix net ij kl := by
  rcases ij with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => rw [routingMatrix_zero_apply]; split_ifs <;> norm_num
  | succ j =>
    rw [routingMatrix_succ_apply]
    split_ifs
    · exact net.one_sub_q_nonneg i j
    · exact le_rfl

/-- Every entry of the routing matrix `P` is at most `1`. -/
theorem routingMatrix_le_one {L : ℕ} [NeZero L] (net : RingNetwork L)
    (ij kl : NetworkClass L) : routingMatrix net ij kl ≤ 1 := by
  rcases ij with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => rw [routingMatrix_zero_apply]; split_ifs <;> norm_num
  | succ j =>
    rw [routingMatrix_succ_apply]
    split_ifs
    · exact net.one_sub_q_le_one i j
    · exact zero_le_one

/-- Row sum of `routingMatrix net` at an exogenous arrival class `(i, 0)` equals `1`. -/
@[grind =]
theorem sum_routingMatrix_zero {L : ℕ} [NeZero L] (net : RingNetwork L) (i : Fin L) :
    ∑ kl : NetworkClass L, routingMatrix net (i, 0) kl = 1 := by
  simp [routingMatrix_zero_apply]

/-- Row sum of `routingMatrix net` at an on-ring class `(i, j.succ)` equals `1 - q_{ij}`. -/
@[grind =]
theorem sum_routingMatrix_succ {L : ℕ} [NeZero L] (net : RingNetwork L) (i j : Fin L) :
    ∑ kl : NetworkClass L, routingMatrix net (i, j.succ) kl = 1 - net.q i j := by
  simp [routingMatrix_succ_apply]

/-- Row sum of `routingMatrix net` at an arbitrary class `c : NetworkClass L`. -/
theorem sum_routingMatrix_row {L : ℕ} [NeZero L] (net : RingNetwork L) (c : NetworkClass L) :
    ∑ kl : NetworkClass L, routingMatrix net c kl =
      Fin.cases (1 : ℝ) (fun j ↦ 1 - net.q c.1 j) c.2 := by
  rcases c with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => exact sum_routingMatrix_zero net i
  | succ j => exact sum_routingMatrix_succ net i j

/-- Every row sum of `routingMatrix net` is nonnegative. -/
theorem sum_routingMatrix_row_nonneg {L : ℕ} [NeZero L] (net : RingNetwork L)
    (c : NetworkClass L) : 0 ≤ ∑ kl : NetworkClass L, routingMatrix net c kl :=
  Finset.sum_nonneg fun kl _ ↦ routingMatrix_nonneg net c kl

/-- Every row sum of `routingMatrix net` is at most `1` (substochastic routing matrix). -/
theorem sum_routingMatrix_row_le_one {L : ℕ} [NeZero L] (net : RingNetwork L)
    (c : NetworkClass L) : ∑ kl : NetworkClass L, routingMatrix net c kl ≤ 1 := by
  rw [sum_routingMatrix_row]
  induction c.2 using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact net.one_sub_q_le_one c.1 j

/-- Station-class incidence matrix `C` of dimension `L × (L² + L)`: `C_{i, (j, k)} = 1` if
`j = i` and `0` otherwise. -/
def incidenceMatrix (L : ℕ) : Matrix (Fin L) (NetworkClass L) ℝ :=
  Matrix.of fun i c ↦ if c.1 = i then 1 else 0

/-- Entrywise evaluation of `incidenceMatrix L`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (L : ℕ) (i : Fin L) (c : NetworkClass L) :
    incidenceMatrix L i c = if c.1 = i then 1 else 0 := rfl

/-- Every entry of the incidence matrix `C` is nonnegative. -/
theorem incidenceMatrix_nonneg (L : ℕ) (i : Fin L) (c : NetworkClass L) :
    0 ≤ incidenceMatrix L i c := by
  rw [incidenceMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of the incidence matrix `C` is at most `1`. -/
theorem incidenceMatrix_le_one (L : ℕ) (i : Fin L) (c : NetworkClass L) :
    incidenceMatrix L i c ≤ 1 := by
  rw [incidenceMatrix_apply]; split_ifs <;> norm_num

/-- Each row `i` of `incidenceMatrix L` sums to `L + 1` (the `L + 1` customer classes served at
station `i`). -/
theorem sum_incidenceMatrix_row (L : ℕ) (i : Fin L) :
    ∑ c : NetworkClass L, incidenceMatrix L i c = (L + 1 : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hrow (j : Fin L) :
      (∑ _k : Fin (L + 1), incidenceMatrix L i (j, _k)) = if j = i then (L + 1 : ℝ) else 0 := by
    by_cases hj : j = i <;> simp [incidenceMatrix_apply, hj]
  simp_rw [hrow]
  simp

/-- Each column `c` of `incidenceMatrix L` sums to `1` (each class belongs to a unique
station). -/
theorem sum_incidenceMatrix_col (L : ℕ) (c : NetworkClass L) :
    ∑ i : Fin L, incidenceMatrix L i c = 1 := by
  simp [incidenceMatrix_apply, eq_comm]

end Matrices

/-! ### 3. Multiclass network dynamics and Markov transition kernel `X²` -/

section MulticlassDynamics

variable {L : ℕ} [NeZero L]

/-- Admissibility proof for the on-ring vector produced by `multiclassStep`. -/
theorem multiclassStep_vec_mem (x : MulticlassState L) (η : StepNoise L) (i : Fin L) :
    let k := i - 1
    let v : Fin L → ℕ := fun j ↦
      (if k = j then 1 else 0) * (if 0 < (x k).1 ∧ ∑ l : Fin L, (x k).2.1 l = 0 then 1 else 0) +
        (x k).2.1 j * (if η.2 k j then 1 else 0)
    (∀ j, v j ≤ 1) ∧ ∑ j : Fin L, v j ≤ 1 := by
  intro k v
  by_cases hserve : 0 < (x k).1 ∧ ∑ l : Fin L, (x k).2.1 l = 0
  · have hzero : ∀ j : Fin L, (x k).2.1 j = 0 := fun j ↦
      Finset.sum_eq_zero_iff.mp hserve.2 j (Finset.mem_univ j)
    have hv : ∀ j, v j = if k = j then 1 else 0 := fun j ↦ by
      simp [v, hserve.1, hserve.2, hzero j]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hv j]; split_ifs <;> omega
    · simp_rw [hv]; simp
  · have hv : ∀ j, v j = (x k).2.1 j * (if η.2 k j then 1 else 0) := fun j ↦ by
      simp only [v, hserve, ↓reduceIte, mul_zero, zero_add]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hv j]
      have hj := (x k).2.2.1 j
      split_ifs <;> omega
    · simp_rw [hv]
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (x k).2.2.2
      split_ifs <;> omega

-- `Stability1_9_secA.tex` (`\eqref{eq: QN update queue}`–`\eqref{eq: QN update cell}`).
/-- Deterministic one-step update `(x, η) ↦ x'` of the multiclass queueing network. -/
def multiclassStep (x : MulticlassState L) (η : StepNoise L) : MulticlassState L :=
  fun i ↦
    let q'_i :=
      (x i).1 - (if 0 < (x i).1 ∧ ∑ j : Fin L, (x i).2.1 j = 0 then 1 else 0) +
        (if η.1 i then 1 else 0)
    let k := i - 1
    let v'_i : MulticlassUnitVec L :=
      ⟨fun j ↦
        (if k = j then 1 else 0) *
            (if 0 < (x k).1 ∧ ∑ l : Fin L, (x k).2.1 l = 0 then 1 else 0) +
          (x k).2.1 j * (if η.2 k j then 1 else 0),
        multiclassStep_vec_mem x η i⟩
    (q'_i, v'_i)

/-- Coordinatewise unfolding of `multiclassStep`. -/
theorem multiclassStep_def (x : MulticlassState L) (η : StepNoise L) (i : Fin L) :
    multiclassStep x η i =
      ((x i).1 - (if 0 < (x i).1 ∧ ∑ j : Fin L, (x i).2.1 j = 0 then 1 else 0) +
          (if η.1 i then 1 else 0),
        ⟨fun j ↦
          (if i - 1 = j then 1 else 0) *
              (if 0 < (x (i - 1)).1 ∧ ∑ l : Fin L, (x (i - 1)).2.1 l = 0 then 1 else 0) +
            (x (i - 1)).2.1 j * (if η.2 (i - 1) j then 1 else 0),
          multiclassStep_vec_mem x η i⟩) := rfl

/-- First-coordinate (external queue) evolution under `multiclassStep`. -/
@[simp, grind =]
theorem multiclassStep_fst (x : MulticlassState L) (η : StepNoise L) (i : Fin L) :
    (multiclassStep x η i).1 =
      (x i).1 - (if 0 < (x i).1 ∧ ∑ j : Fin L, (x i).2.1 j = 0 then 1 else 0) +
        (if η.1 i then 1 else 0) := rfl

/-- Second-coordinate (on-ring class vector) evolution at station `k + 1` under `multiclassStep`. -/
@[simp, grind =]
theorem multiclassStep_snd_add_one (x : MulticlassState L) (η : StepNoise L) (k j : Fin L) :
    (multiclassStep x η (k + 1)).2.1 j =
      (if k = j then 1 else 0) *
          (if 0 < (x k).1 ∧ ∑ l : Fin L, (x k).2.1 l = 0 then 1 else 0) +
        (x k).2.1 j * (if η.2 k j then 1 else 0) := by
  simp only [multiclassStep_def, add_sub_cancel_right]

/-- External queue update equation in `multiclassQueue` notation. -/
theorem multiclassQueue_multiclassStep_zero (x : MulticlassState L) (η : StepNoise L)
    (i : Fin L) :
    multiclassQueue (multiclassStep x η) (i, 0) =
      multiclassQueue x (i, 0) -
        (if 0 < multiclassQueue x (i, 0) ∧ ∑ j : Fin L, multiclassQueue x (i, j.succ) = 0
          then 1 else 0) +
        (if η.1 i then 1 else 0) := rfl

/-- On-ring queue update equation in `multiclassQueue` notation. -/
theorem multiclassQueue_multiclassStep_add_one_succ (x : MulticlassState L) (η : StepNoise L)
    (k j : Fin L) :
    multiclassQueue (multiclassStep x η) (k + 1, j.succ) =
      (if k = j then 1 else 0) *
          (if 0 < multiclassQueue x (k, 0) ∧ ∑ l : Fin L, multiclassQueue x (k, l.succ) = 0
            then 1 else 0) +
        multiclassQueue x (k, j.succ) * (if η.2 k j then 1 else 0) := by
  simp

/-- Markov transition kernel `X²` of the multiclass queueing network on `MulticlassState L`. -/
noncomputable def multiclassKernel (net : RingNetwork L) :
    Kernel (MulticlassState L) (MulticlassState L) :=
  innovationKernel multiclassStep (stepNoiseWeight net)
    ⟨stepNoiseWeight_nonneg net, sum_stepNoiseWeight_eq_one net⟩

/-- `multiclassKernel net` is a Markov kernel on `MulticlassState L`. -/
instance instIsMarkovKernelMulticlassKernel (net : RingNetwork L) :
    IsMarkovKernel (multiclassKernel net) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel multiclassStep (stepNoiseWeight net) _))

/-- Singleton transition probability of `multiclassKernel` via `innovationTransition`. -/
@[simp, grind =]
theorem multiclassKernel_apply_singleton (net : RingNetwork L) (x x' : MulticlassState L) :
    multiclassKernel net x {x'} =
      ENNReal.ofReal (innovationTransition multiclassStep (stepNoiseWeight net) x x') :=
  innovationKernel_apply_singleton multiclassStep (stepNoiseWeight net) _ x x'

end MulticlassDynamics

/-! ### 4. Bijection `f : 𝒮¹ ≃ 𝒮²`, transition equivalence, and stability transfer -/

section StateEquiv

/-- Admissibility proof for the unit-or-zero vector corresponding to a cell state `c`. -/
theorem cellEquivUnitVec_mem {L : ℕ} (c : Fin (L + 1)) :
    let v : Fin L → ℕ := fun j ↦ if c = j.succ then 1 else 0
    (∀ j, v j ≤ 1) ∧ ∑ j : Fin L, v j ≤ 1 := by
  refine ⟨fun j ↦ by dsimp; split_ifs <;> omega, ?_⟩
  induction c using Fin.cases with
  | zero => simp [fin_zero_ne_succ]
  | succ k => simp [Fin.succ_inj]

/-- Bound ensuring the inverse index sum `∑ j, (j + 1) * v_j` fits in `Fin (L + 1)`. -/
theorem cellEquivUnitVec_sum_lt {L : ℕ} (v : MulticlassUnitVec L) :
    ∑ j : Fin L, (j.val + 1) * v.1 j < L + 1 := by
  have hle : ∑ j : Fin L, (j.val + 1) * v.1 j ≤ ∑ j : Fin L, L * v.1 j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  rw [← Finset.mul_sum] at hle
  have hsum : L * ∑ j : Fin L, v.1 j ≤ L := by
    simpa only [mul_one] using Nat.mul_le_mul_left L v.2.2
  omega

/-- Canonical bijection `{0, ..., L} ≃ 𝒱` sending `0` to the zero vector and `j.succ` to the
`j`-th standard basis vector, with inverse `v ↦ ∑ j, (j + 1) * v_j`. -/
def cellEquivUnitVec (L : ℕ) : Fin (L + 1) ≃ MulticlassUnitVec L where
  toFun c := ⟨fun j ↦ if c = j.succ then 1 else 0, cellEquivUnitVec_mem c⟩
  invFun v := ⟨∑ j : Fin L, (j.val + 1) * v.1 j, cellEquivUnitVec_sum_lt v⟩
  left_inv c := by
    induction c using Fin.cases with
    | zero =>
      apply Fin.ext
      simp [fin_zero_ne_succ]
    | succ k =>
      apply Fin.ext
      simp [Fin.succ_inj]
  right_inv v := by
    apply Subtype.ext
    funext k
    dsimp only
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v.2.2 with h0 | h1
    · have hv : ∀ j : Fin L, v.1 j = 0 := fun j ↦
        Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
      have hc0 : (⟨∑ j : Fin L, (j.val + 1) * v.1 j, cellEquivUnitVec_sum_lt v⟩ :
          Fin (L + 1)) = 0 := by
        apply Fin.ext
        simp [hv]
      simp [hc0, hv k, fin_zero_ne_succ]
    · have hex : ∃ j₀ : Fin L, v.1 j₀ = 1 := by
        by_contra hnone
        push Not at hnone
        have hv0 : ∀ j : Fin L, v.1 j = 0 := fun j ↦ by
          have hj1 := v.2.1 j
          have hjne := hnone j
          omega
        simp [hv0] at h1
      obtain ⟨j₀, hj₀⟩ := hex
      have hother : ∀ j : Fin L, j ≠ j₀ → v.1 j = 0 := by
        intro j hne
        have hsum_split : ∑ l ∈ Finset.univ.erase j₀, v.1 l + v.1 j₀ = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ j₀), h1]
        have hsum0 : ∑ l ∈ Finset.univ.erase j₀, v.1 l = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      have hsum_eq : ∑ j : Fin L, (j.val + 1) * v.1 j = j₀.val + 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          simp [hother j hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      have hceq : (⟨∑ j : Fin L, (j.val + 1) * v.1 j, cellEquivUnitVec_sum_lt v⟩ :
          Fin (L + 1)) = j₀.succ :=
        Fin.ext (by simp [hsum_eq])
      simp only [hceq]
      by_cases hkj : k = j₀
      · subst hkj; simp [hj₀]
      · have hne : j₀.succ ≠ k.succ := fun h ↦ hkj (Fin.succ_inj.mp h).symm
        simp [hne, hother k hkj]

/-- Coordinate evaluation of `cellEquivUnitVec L c`. -/
@[simp, grind =]
theorem cellEquivUnitVec_apply_coe (L : ℕ) (c : Fin (L + 1)) (j : Fin L) :
    (cellEquivUnitVec L c).1 j = if c = j.succ then 1 else 0 := rfl

/-- Inverse evaluation of `cellEquivUnitVec L`. -/
@[simp, grind =]
theorem cellEquivUnitVec_symm_apply (L : ℕ) (v : MulticlassUnitVec L) :
    (cellEquivUnitVec L).symm v = ((∑ j : Fin L, (j.val + 1) * v.1 j : ℕ) : Fin (L + 1)) := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (cellEquivUnitVec_sum_lt v)).symm

/-- Canonical bijection `f : 𝒮¹ ≃ 𝒮²` between `RoundaboutState L` and `MulticlassState L`,
mapping `(Q^1_i, C^1_i)` to `(Q^1_i, 1_{C^1_i = 1}, ..., 1_{C^1_i = L})` at each coordinate `i`.
-/
def stateEquiv (L : ℕ) : RoundaboutState L ≃ MulticlassState L where
  toFun s i := ((s i).1, cellEquivUnitVec L (s i).2)
  invFun x i := ((x i).1, (cellEquivUnitVec L).symm (x i).2)
  left_inv s := funext fun i ↦ Prod.ext rfl ((cellEquivUnitVec L).left_inv (s i).2)
  right_inv x := funext fun i ↦ Prod.ext rfl ((cellEquivUnitVec L).right_inv (x i).2)

/-- Forward evaluation of `stateEquiv L`. -/
@[simp, grind =]
theorem stateEquiv_apply (L : ℕ) (s : RoundaboutState L) (i : Fin L) :
    stateEquiv L s i = ((s i).1, cellEquivUnitVec L (s i).2) := rfl

/-- Inverse evaluation of `stateEquiv L`. -/
@[simp, grind =]
theorem stateEquiv_symm_apply (L : ℕ) (x : MulticlassState L) (i : Fin L) :
    (stateEquiv L).symm x i =
      ((x i).1, ((∑ j : Fin L, (j.val + 1) * (x i).2.1 j : ℕ) : Fin (L + 1))) := by
  change ((x i).1, (cellEquivUnitVec L).symm (x i).2) = _
  rw [cellEquivUnitVec_symm_apply]

-- `Stability1_9_secA.tex` (`\eqref{Eqn: bijective property coupling (proof)}`).
/-- Componentwise characterization of `stateEquiv L s = x`: `Q^1_i = Q^2_{i0}` and
`1_{C^1_i = j} = Q^2_{ij}` for all `i, j`. -/
theorem stateEquiv_eq_iff {L : ℕ} (s : RoundaboutState L) (x : MulticlassState L) :
    stateEquiv L s = x ↔
      (∀ i : Fin L, (s i).1 = multiclassQueue x (i, 0)) ∧
        ∀ i j : Fin L, (if (s i).2 = j.succ then 1 else 0) = multiclassQueue x (i, j.succ) := by
  constructor
  · intro h
    subst h
    exact ⟨fun i ↦ rfl, fun i j ↦ rfl⟩
  · rintro ⟨hq, hc⟩
    funext i
    refine Prod.ext (hq i) (Subtype.ext (funext fun j ↦ ?_))
    simpa [multiclassQueue_succ] using hc i j

/-- `stateEquiv L` maps `emptyRoundaboutState L` to `emptyMulticlassState L`. -/
@[simp, grind =]
theorem stateEquiv_empty (L : ℕ) :
    stateEquiv L (emptyRoundaboutState L) = emptyMulticlassState L := by
  refine ext_multiclassQueue fun c ↦ ?_
  rcases c with ⟨i, jc⟩
  induction jc using Fin.cases with
  | zero => simp [emptyRoundaboutState_apply]
  | succ j => simp [emptyRoundaboutState_apply, fin_zero_ne_succ]

/-- Inverse `stateEquiv L` maps `emptyMulticlassState L` to `emptyRoundaboutState L`. -/
theorem stateEquiv_symm_empty (L : ℕ) :
    (stateEquiv L).symm (emptyMulticlassState L) = emptyRoundaboutState L := by
  rw [(stateEquiv L).symm_apply_eq]
  exact (stateEquiv_empty L).symm

private lemma sum_cellEquivUnitVec_eq_zero_iff {L : ℕ} (c : Fin (L + 1)) :
    (∑ j : Fin L, (cellEquivUnitVec L c).1 j = 0) ↔ c = 0 := by
  induction c using Fin.cases with
  | zero => simp [fin_zero_ne_succ]
  | succ k => simp [Fin.succ_inj]

/-- `stateEquiv L` intertwines the cellular automaton step `roundaboutStep` with the multiclass
network step `multiclassStep`. -/
@[simp, grind =]
theorem stateEquiv_roundaboutStep {L : ℕ} [NeZero L] (s : RoundaboutState L) (η : StepNoise L) :
    stateEquiv L (roundaboutStep s η) = multiclassStep (stateEquiv L s) η := by
  refine ext_multiclassQueue fun c ↦ ?_
  rcases c with ⟨i, jc⟩
  induction jc using Fin.cases with
  | zero =>
    simp only [multiclassQueue_zero, stateEquiv_apply, roundaboutStep_fst, multiclassStep_fst,
      sum_cellEquivUnitVec_eq_zero_iff]
  | succ j =>
    let k := i - 1
    have hik : i = k + 1 := (sub_add_cancel i 1).symm
    rw [hik]
    by_cases henter : 0 < (s k).1 ∧ (s k).2 = 0
    · have h1 : (roundaboutStep s η (k + 1)).2 = k.succ := by
        simp [roundaboutStep_snd_add_one, henter]
      have h2 : ∑ l : Fin L, (cellEquivUnitVec L (s k).2).1 l = 0 :=
        (sum_cellEquivUnitVec_eq_zero_iff (s k).2).mpr henter.2
      have h3 : (cellEquivUnitVec L (s k).2).1 j = 0 := by
        simp [henter.2, fin_zero_ne_succ]
      rw [multiclassQueue_succ, multiclassQueue_succ, stateEquiv_apply,
        multiclassStep_snd_add_one, stateEquiv_apply, h1, h2, h3]
      simp only [henter.1, and_self, ↓reduceIte, mul_one, zero_mul, add_zero,
        cellEquivUnitVec_apply_coe, Fin.succ_inj]
    · have h0 : ¬ (0 < (s k).1 ∧ ∑ l : Fin L, (cellEquivUnitVec L (s k).2).1 l = 0) := by
        rwa [sum_cellEquivUnitVec_eq_zero_iff]
      rw [multiclassQueue_succ, multiclassQueue_succ, stateEquiv_apply,
        multiclassStep_snd_add_one, stateEquiv_apply, roundaboutStep_snd_add_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h henter,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      simp only [mul_zero, zero_add, cellEquivUnitVec_apply_coe]
      rcases Fin.eq_zero_or_eq_succ (s k).2 with hzero | ⟨l, hl⟩
      · simp [hzero, fin_zero_ne_succ]
      · simp only [hl, Fin.cases_succ, Fin.succ_inj]
        by_cases hlj : l = j
        · subst hlj
          by_cases hη : η.2 k l <;> simp [hη, fin_zero_ne_succ]
        · have hne : l.succ ≠ j.succ := fun h ↦ hlj (Fin.succ_inj.mp h)
          by_cases hη : η.2 k l <;> simp [hlj, hne, hη, fin_zero_ne_succ]

/-- One-step transition probabilities of `roundaboutKernel net` and `multiclassKernel net` agree
under `stateEquiv L`. -/
theorem roundaboutKernel_apply_singleton_eq_multiclassKernel {L : ℕ} [NeZero L]
    (net : RingNetwork L) (s s' : RoundaboutState L) :
    roundaboutKernel net s {s'} =
      multiclassKernel net (stateEquiv L s) {stateEquiv L s'} := by
  classical
  rw [roundaboutKernel_apply_singleton, multiclassKernel_apply_singleton,
    innovationTransition_eq_sum_ite, innovationTransition_eq_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases h : roundaboutStep s η = s'
  · have h' : multiclassStep (stateEquiv L s) η = stateEquiv L s' := by
      rw [← stateEquiv_roundaboutStep s η, h]
    simp [h, h']
  · have h' : multiclassStep (stateEquiv L s) η ≠ stateEquiv L s' := by
      intro heq
      rw [← stateEquiv_roundaboutStep s η, (stateEquiv L).injective.eq_iff] at heq
      exact h heq
    simp [h, h']

/-- Pushing `roundaboutKernel net s` forward along `stateEquiv L` gives
`multiclassKernel net (stateEquiv L s)`. -/
theorem map_roundaboutKernel_eq_multiclassKernel {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s : RoundaboutState L) :
    (roundaboutKernel net s).map (stateEquiv L) = multiclassKernel net (stateEquiv L s) := by
  refine Measure.ext_of_singleton fun x' ↦ ?_
  obtain ⟨s', rfl⟩ := (stateEquiv L).surjective x'
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : stateEquiv L ⁻¹' {stateEquiv L s'} = {s'} := by
    ext u
    simp [(stateEquiv L).injective.eq_iff]
  rw [hpre, roundaboutKernel_apply_singleton_eq_multiclassKernel]

/-- Pushing the Markov chain path law of `roundaboutKernel net` forward coordinatewise along
`stateEquiv L` produces the path law of `multiclassKernel net`. -/
theorem markovChainLaw_roundaboutKernel_map_stateEquiv {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) :
    (markovChainLaw (Measure.dirac s₀) (roundaboutKernel net)).map
        (fun ω t ↦ stateEquiv L (ω t)) =
      markovChainLaw (Measure.dirac (stateEquiv L s₀)) (multiclassKernel net) := by
  rw [Measure.markovChainLaw_map_comp (Measure.dirac s₀) (roundaboutKernel net)
    (multiclassKernel net) (measurable_of_countable (stateEquiv L))
    (map_roundaboutKernel_eq_multiclassKernel net),
    Measure.map_dirac]

/-- Mean return times agree across the bijection `stateEquiv L`. -/
theorem meanReturnTime_multiclassKernel_stateEquiv {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) :
    (multiclassKernel net).meanReturnTime (stateEquiv L s₀) =
      (roundaboutKernel net).meanReturnTime s₀ := by
  rw [Kernel.meanReturnTime_def, Kernel.meanReturnTime_def,
    ← markovChainLaw_roundaboutKernel_map_stateEquiv net s₀]
  have hm_hit : Measurable fun ω : ℕ → MulticlassState L ↦
      ENat.toENNReal (hittingAfter (fun n ω' ↦ ω' n) {stateEquiv L s₀} 1 ω) := by
    have hs : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ MulticlassState L))
        (hittingAfter (fun n ω' ↦ ω' n) {stateEquiv L s₀} 1) :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton (stateEquiv L s₀))
    exact (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hs.measurable'
  have hm_map : Measurable (fun (ω : ℕ → RoundaboutState L) t ↦ stateEquiv L (ω t)) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_of_countable _).comp (measurable_pi_apply t)
  rw [lintegral_map hm_hit hm_map]
  refine lintegral_congr fun ω ↦ congrArg (fun t : WithTop ℕ ↦ ENat.toENNReal t) ?_
  classical
  have hmem (j : ℕ) :
      (stateEquiv L (ω j) ∈ ({stateEquiv L s₀} : Set (MulticlassState L))) ↔
        ω j ∈ ({s₀} : Set (RoundaboutState L)) := by
    simp [(stateEquiv L).injective.eq_iff]
  change hittingAfter (fun n ω' ↦ ω' n) {stateEquiv L s₀} 1 (fun t ↦ stateEquiv L (ω t)) =
    hittingAfter (fun n ω' ↦ ω' n) {s₀} 1 ω
  rw [hittingAfter_def, hittingAfter_def]
  dsimp only
  have hset : {j : ℕ | 1 ≤ j ∧ stateEquiv L (ω j) ∈ ({stateEquiv L s₀} : Set (MulticlassState L))} =
      {j : ℕ | 1 ≤ j ∧ ω j ∈ ({s₀} : Set (RoundaboutState L))} := by
    ext j; simp [hmem]
  have hex : (∃ j, 1 ≤ j ∧ stateEquiv L (ω j) ∈ ({stateEquiv L s₀} : Set (MulticlassState L))) ↔
      ∃ j, 1 ≤ j ∧ ω j ∈ ({s₀} : Set (RoundaboutState L)) := by
    simp [hmem]
  by_cases h : ∃ j, 1 ≤ j ∧ ω j ∈ ({s₀} : Set (RoundaboutState L))
  · have h' : ∃ j, 1 ≤ j ∧ stateEquiv L (ω j) ∈ ({stateEquiv L s₀} : Set (MulticlassState L)) :=
      hex.mpr h
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h' hn, ite_eq_left_iff.mpr fun hn ↦ absurd h hn, hset]
  · have h' : ¬ ∃ j, 1 ≤ j ∧ stateEquiv L (ω j) ∈ ({stateEquiv L s₀} : Set (MulticlassState L)) :=
      mt hex.mp h
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h', ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Equivalence of stability for the roundabout cellular automaton and positive recurrence of the
multiclass queueing network at the empty state. -/
theorem isStable_iff_multiclassKernel_isPositiveRecurrent {L : ℕ} [NeZero L]
    (net : RingNetwork L) :
    net.IsStable ↔ (multiclassKernel net).IsPositiveRecurrent (emptyMulticlassState L) := by
  rw [RingNetwork.isStable_iff, Kernel.isPositiveRecurrent_iff, Kernel.isPositiveRecurrent_iff,
    ← stateEquiv_empty L, meanReturnTime_multiclassKernel_stateEquiv net (emptyRoundaboutState L)]

end StateEquiv

/-! ### 5. Sample-path coupling (`\label{Lemma: coupling}`) -/

section Coupling

/-- Sample space `Ω = (ℤ_+ × 𝒦) → [0, 1]` carrying the family of independent uniform random
variables `U_{ij}(t) = ω (t, (i, j))` on `[0, 1]`. -/
abbrev CouplingSpace (L : ℕ) : Type := (ℕ × NetworkClass L) → unitInterval

/-- Product Lebesgue probability measure on `CouplingSpace L` making the coordinates
`ω ↦ ω (t, (i, j))` i.i.d. uniform on `[0, 1]`. -/
noncomputable def couplingMeasure (L : ℕ) : Measure (CouplingSpace L) :=
  Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)

/-- `couplingMeasure L` is a probability measure on `CouplingSpace L`. -/
instance instIsProbabilityMeasureCouplingMeasure (L : ℕ) :
    IsProbabilityMeasure (couplingMeasure L) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Step-`t` Bernoulli arrival/stay noise extracted from `ω : CouplingSpace L`: arrival to
queue `i` occurs when `ω (t + 1, (i, 0)) ≤ p_i`, and a type-`j` vehicle at cell `i` stays when
`q_{ij} < ω (t, (i, j.succ))`. -/
noncomputable def couplingStepNoise {L : ℕ} (net : RingNetwork L) (t : ℕ)
    (ω : CouplingSpace L) : StepNoise L :=
  (fun i ↦ decide ((ω (t + 1, (i, 0)) : ℝ) ≤ net.p i),
   fun i j ↦ decide (net.q i j < (ω (t, (i, j.succ)) : ℝ)))

/-- Coupled roundabout cellular automaton sample path `X¹(ω, t)` built recursively via
`roundaboutStep` and `couplingStepNoise`. -/
noncomputable def coupledRoundabout {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) : ℕ → CouplingSpace L → RoundaboutState L
  | 0, _ => s₀
  | t + 1, ω => roundaboutStep (coupledRoundabout net s₀ t ω) (couplingStepNoise net t ω)

/-- Initial state `coupledRoundabout net s₀ 0 ω = s₀`. -/
@[simp, grind =]
theorem coupledRoundabout_zero {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) (ω : CouplingSpace L) :
    coupledRoundabout net s₀ 0 ω = s₀ := rfl

/-- One-step recursion for `coupledRoundabout`. -/
@[simp, grind =]
theorem coupledRoundabout_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) (t : ℕ) (ω : CouplingSpace L) :
    coupledRoundabout net s₀ (t + 1) ω =
      roundaboutStep (coupledRoundabout net s₀ t ω) (couplingStepNoise net t ω) := rfl

/-- Coupled multiclass queueing network sample path `X²(ω, t)` built recursively via
`multiclassStep` and `couplingStepNoise`. -/
noncomputable def coupledMulticlass {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) : ℕ → CouplingSpace L → MulticlassState L
  | 0, _ => x₀
  | t + 1, ω => multiclassStep (coupledMulticlass net x₀ t ω) (couplingStepNoise net t ω)

/-- Initial state `coupledMulticlass net x₀ 0 ω = x₀`. -/
@[simp, grind =]
theorem coupledMulticlass_zero {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) (ω : CouplingSpace L) :
    coupledMulticlass net x₀ 0 ω = x₀ := rfl

/-- One-step recursion for `coupledMulticlass`. -/
@[simp, grind =]
theorem coupledMulticlass_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) (t : ℕ) (ω : CouplingSpace L) :
    coupledMulticlass net x₀ (t + 1) ω =
      multiclassStep (coupledMulticlass net x₀ t ω) (couplingStepNoise net t ω) := rfl

/-- Explicit cellular-automaton queue update equation for `coupledRoundabout`. -/
theorem coupledRoundabout_queue_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) (t : ℕ) (ω : CouplingSpace L) (i : Fin L) :
    (coupledRoundabout net s₀ (t + 1) ω i).1 =
      (coupledRoundabout net s₀ t ω i).1 -
          (if 0 < (coupledRoundabout net s₀ t ω i).1 ∧
              (coupledRoundabout net s₀ t ω i).2 = 0 then 1 else 0) +
        (if (ω (t + 1, (i, 0)) : ℝ) ≤ net.p i then 1 else 0) := by
  simp [coupledRoundabout_succ, roundaboutStep_fst, couplingStepNoise]

/-- Explicit cellular-automaton cell update equation for `coupledRoundabout`. -/
theorem coupledRoundabout_cell_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) (t : ℕ) (ω : CouplingSpace L) (k : Fin L) :
    (coupledRoundabout net s₀ (t + 1) ω (k + 1)).2 =
      if 0 < (coupledRoundabout net s₀ t ω k).1 ∧ (coupledRoundabout net s₀ t ω k).2 = 0
      then k.succ
      else Fin.cases 0
        (fun j ↦ if net.q k j < (ω (t, (k, j.succ)) : ℝ) then j.succ else 0)
        (coupledRoundabout net s₀ t ω k).2 := by
  simp [coupledRoundabout_succ, roundaboutStep_snd_add_one, couplingStepNoise]

/-- Explicit multiclass-network external queue update equation for `coupledMulticlass`. -/
theorem coupledMulticlass_queue_zero_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) (t : ℕ) (ω : CouplingSpace L) (i : Fin L) :
    multiclassQueue (coupledMulticlass net x₀ (t + 1) ω) (i, 0) =
      multiclassQueue (coupledMulticlass net x₀ t ω) (i, 0) -
          (if 0 < multiclassQueue (coupledMulticlass net x₀ t ω) (i, 0) ∧
              ∑ j : Fin L, multiclassQueue (coupledMulticlass net x₀ t ω) (i, j.succ) = 0
            then 1 else 0) +
        (if (ω (t + 1, (i, 0)) : ℝ) ≤ net.p i then 1 else 0) := by
  simp [coupledMulticlass_succ, couplingStepNoise]

/-- Explicit multiclass-network cell queue update equation for `coupledMulticlass`. -/
theorem coupledMulticlass_queue_succ_succ {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) (t : ℕ) (ω : CouplingSpace L) (k j : Fin L) :
    multiclassQueue (coupledMulticlass net x₀ (t + 1) ω) (k + 1, j.succ) =
      (if k = j then 1 else 0) *
          (if 0 < multiclassQueue (coupledMulticlass net x₀ t ω) (k, 0) ∧
              ∑ l : Fin L, multiclassQueue (coupledMulticlass net x₀ t ω) (k, l.succ) = 0
            then 1 else 0) +
        multiclassQueue (coupledMulticlass net x₀ t ω) (k, j.succ) *
          (if net.q k j < (ω (t, (k, j.succ)) : ℝ) then 1 else 0) := by
  simp [coupledMulticlass_succ, couplingStepNoise]

private noncomputable def sliceStepNoise {L : ℕ} (net : RingNetwork L)
    (u : NetworkClass L → unitInterval) : StepNoise L :=
  (fun i ↦ decide ((u (i, 0) : ℝ) ≤ net.p i),
   fun i j ↦ decide (net.q i j < (u (i, j.succ) : ℝ)))

private def couplingSlice {L : ℕ} (t : ℕ) (ω : CouplingSpace L) :
    NetworkClass L → unitInterval :=
  fun c ↦ Fin.cases (ω (t + 1, (c.1, 0))) (fun j ↦ ω (t, (c.1, j.succ))) c.2

private def couplingShiftIdx (L : ℕ) (p : ℕ × NetworkClass L) : ℕ × NetworkClass L :=
  Fin.cases (p.1 + 1, (p.2.1, 0)) (fun j ↦ (p.1, (p.2.1, j.succ))) p.2.2

private lemma couplingShiftIdx_injective (L : ℕ) :
    Function.Injective (couplingShiftIdx L) := by
  rintro ⟨t₁, ⟨i₁, c₁⟩⟩ ⟨t₂, ⟨i₂, c₂⟩⟩ h
  have hc₂ : (couplingShiftIdx L (t₁, (i₁, c₁))).2 = (couplingShiftIdx L (t₂, (i₂, c₂))).2 :=
    congrArg Prod.snd h
  have hcoord : ∀ t (i : Fin L) (c : Fin (L + 1)),
      (couplingShiftIdx L (t, (i, c))).2 = (i, c) := fun t i c ↦ by
    induction c using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hcoord, hcoord] at hc₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc₂
  have hc₁ : (couplingShiftIdx L (t₁, (i₁, c₁))).1 = (couplingShiftIdx L (t₂, (i₁, c₁))).1 :=
    congrArg Prod.fst h
  induction c₁ using Fin.cases with
  | zero =>
    simp only [couplingShiftIdx, Fin.cases_zero] at hc₁
    exact congrArg (fun t ↦ (t, (i₁, 0))) (Nat.succ.inj hc₁)
  | succ j =>
    simp only [couplingShiftIdx, Fin.cases_succ] at hc₁
    exact congrArg (fun t ↦ (t, (i₁, j.succ))) hc₁

private lemma measurable_sliceStepNoise {L : ℕ} (net : RingNetwork L) :
    Measurable (sliceStepNoise net) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  · have heq : (fun u : NetworkClass L → unitInterval ↦ decide ((u (i, 0) : ℝ) ≤ net.p i)) =
        fun u ↦ if (u (i, 0) : ℝ) ≤ net.p i then true else false := by
      funext u; by_cases h : (u (i, 0) : ℝ) ≤ net.p i <;> simp [h]
    rw [heq]
    exact Measurable.ite
      (measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply (i, 0))) measurable_const)
      measurable_const measurable_const
  · have heq :
        (fun u : NetworkClass L → unitInterval ↦ decide (net.q i j < (u (i, j.succ) : ℝ))) =
        fun u ↦ if net.q i j < (u (i, j.succ) : ℝ) then true else false := by
      funext u; by_cases h : net.q i j < (u (i, j.succ) : ℝ) <;> simp [h]
    rw [heq]
    exact Measurable.ite
      (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp (measurable_pi_apply (i, j.succ))))
      measurable_const measurable_const

private def sliceEvent {L : ℕ} (net : RingNetwork L) (η : StepNoise L)
    (c : NetworkClass L) : Set unitInterval :=
  Fin.cases
    {u : unitInterval | decide ((u : ℝ) ≤ net.p c.1) = η.1 c.1}
    (fun j ↦ {u : unitInterval | decide (net.q c.1 j < (u : ℝ)) = η.2 c.1 j})
    c.2

private lemma sliceEvent_zero {L : ℕ} (net : RingNetwork L) (η : StepNoise L) (i : Fin L) :
    sliceEvent net η (i, 0) =
      if η.1 i then Set.Iic ⟨net.p i, net.p_nonneg i, net.p_le_one i⟩
      else Set.Ioi ⟨net.p i, net.p_nonneg i, net.p_le_one i⟩ := by
  ext u
  by_cases hη : η.1 i
  · simp [sliceEvent, hη]; rfl
  · simp [sliceEvent, hη]; rfl

private lemma sliceEvent_succ {L : ℕ} (net : RingNetwork L) (η : StepNoise L) (i j : Fin L) :
    sliceEvent net η (i, j.succ) =
      if η.2 i j then Set.Ioi ⟨net.q i j, net.q_nonneg i j, net.q_le_one i j⟩
      else Set.Iic ⟨net.q i j, net.q_nonneg i j, net.q_le_one i j⟩ := by
  ext u
  by_cases hη : η.2 i j
  · simp [sliceEvent, hη]; rfl
  · simp [sliceEvent, hη]; rfl

private lemma measurableSet_sliceEvent {L : ℕ} (net : RingNetwork L) (η : StepNoise L)
    (c : NetworkClass L) : MeasurableSet (sliceEvent net η c) := by
  rcases c with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => rw [sliceEvent_zero]; split_ifs <;> simp [measurableSet_Iic, measurableSet_Ioi]
  | succ j => rw [sliceEvent_succ]; split_ifs <;> simp [measurableSet_Ioi, measurableSet_Iic]

private lemma ofReal_prod_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma map_sliceStepNoise_singleton {L : ℕ} (net : RingNetwork L) (η : StepNoise L) :
    ((Measure.infinitePi fun _ : NetworkClass L ↦ (volume : Measure unitInterval)).map
        (sliceStepNoise net)) {η} =
      ENNReal.ofReal (stepNoiseWeight net η) := by
  have hpre : sliceStepNoise net ⁻¹' {η} = Set.univ.pi (sliceEvent net η) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hu c
      rcases c with ⟨i, jc⟩
      induction jc using Fin.cases with
      | zero => simpa [sliceEvent, sliceStepNoise] using congrFun (congrArg Prod.fst hu) i
      | succ j =>
        simpa [sliceEvent, sliceStepNoise] using congrFun (congrFun (congrArg Prod.snd hu) i) j
    · intro hu
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
      · simpa [sliceEvent, sliceStepNoise] using hu (i, 0)
      · simpa [sliceEvent, sliceStepNoise] using hu (i, j.succ)
  rw [Measure.map_apply (measurable_sliceStepNoise net) (measurableSet_singleton η), hpre,
    ← Finset.coe_univ, Measure.infinitePi_pi _ fun c _ ↦ measurableSet_sliceEvent net η c,
    Fintype.prod_prod_type]
  have hrow (i : Fin L) :
      (∏ jc : Fin (L + 1), (volume : Measure unitInterval) (sliceEvent net η (i, jc))) =
        ENNReal.ofReal (if η.1 i then net.p i else 1 - net.p i) *
          ∏ j : Fin L, ENNReal.ofReal (if η.2 i j then 1 - net.q i j else net.q i j) := by
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [sliceEvent_zero]
      cases η.1 i <;> simp [unitInterval.volume_Ioi, unitInterval.volume_Iic]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sliceEvent_succ]
      cases η.2 i j <;> simp [unitInterval.volume_Ioi, unitInterval.volume_Iic]
  simp_rw [hrow, Finset.prod_mul_distrib, stepNoiseWeight_def]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by
        split_ifs; exacts [net.p_nonneg i, (net.one_sub_p_pos i).le]),
    ofReal_prod_of_nonneg _ _ (fun i _ ↦ by
        split_ifs; exacts [net.p_nonneg i, (net.one_sub_p_pos i).le]),
    ofReal_prod_of_nonneg _ _ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by
        split_ifs; exacts [net.one_sub_q_nonneg i j, net.q_nonneg i j])]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (ofReal_prod_of_nonneg _ _ (fun j _ ↦ by
    split_ifs; exacts [net.one_sub_q_nonneg i j, net.q_nonneg i j])).symm

private lemma map_roundaboutStep_sliceStepNoise {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s : RoundaboutState L) :
    (Measure.infinitePi fun _ : NetworkClass L ↦ (volume : Measure unitInterval)).map
        (fun u ↦ roundaboutStep s (sliceStepNoise net u)) =
      roundaboutKernel net s := by
  refine Measure.ext_of_singleton fun s' ↦ ?_
  have hcomp : (fun u ↦ roundaboutStep s (sliceStepNoise net u)) =
      roundaboutStep s ∘ sliceStepNoise net := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_sliceStepNoise net),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s'),
    roundaboutKernel_apply_singleton, innovationTransition_eq_sum_ite]
  have hpre_eq : roundaboutStep s ⁻¹' {s'} =
      ⋃ η ∈ Finset.univ.filter (fun η ↦ roundaboutStep s η = s'), ({η} : Set (StepNoise L)) := by
    ext η; simp
  rw [hpre_eq, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun η _ ↦ measurableSet_singleton η)]
  simp_rw [map_sliceStepNoise_singleton]
  rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun η _ ↦ by
    split_ifs
    · exact stepNoiseWeight_nonneg net η
    · exact le_rfl]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  split_ifs <;> simp

private lemma map_couplingSlice_eq_infinitePi {L : ℕ} :
    (couplingMeasure L).map (fun ω t ↦ couplingSlice t ω) =
      Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : NetworkClass L ↦ (volume : Measure unitInterval) := by
  have hcomp : (fun ω t ↦ couplingSlice t ω) =
      (MeasurableEquiv.curry ℕ (NetworkClass L) unitInterval) ∘
        (fun ω p ↦ ω (couplingShiftIdx L p)) := by
    ext ω t c
    rcases c with ⟨i, jc⟩
    induction jc using Fin.cases <;> rfl
  calc (couplingMeasure L).map (fun ω t ↦ couplingSlice t ω)
      = (couplingMeasure L).map
          ((MeasurableEquiv.curry ℕ (NetworkClass L) unitInterval) ∘
            fun ω p ↦ ω (couplingShiftIdx L p)) := by rw [hcomp]
    _ = ((couplingMeasure L).map (fun ω p ↦ ω (couplingShiftIdx L p))).map
          (MeasurableEquiv.curry ℕ (NetworkClass L) unitInterval) :=
        (Measure.map_map (MeasurableEquiv.measurable _)
          (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).symm
    _ = (Measure.infinitePi fun _ : ℕ × NetworkClass L ↦ (volume : Measure unitInterval)).map
          (MeasurableEquiv.curry ℕ (NetworkClass L) unitInterval) := by
        rw [couplingMeasure,
          Measure.map_infinitePi_infinitePi_of_inj (couplingShiftIdx_injective L)]
    _ = Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : NetworkClass L ↦ (volume : Measure unitInterval) :=
        Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : NetworkClass L) ↦
          (volume : Measure unitInterval))

/-- Starting from `s₀`, the path `t ↦ coupledRoundabout net s₀ t` under `couplingMeasure L` has law
`markovChainLaw (Measure.dirac s₀) (roundaboutKernel net)`. -/
theorem hasLaw_coupledRoundabout {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) :
    HasLaw (fun ω t ↦ coupledRoundabout net s₀ t ω)
      (markovChainLaw (Measure.dirac s₀) (roundaboutKernel net)) (couplingMeasure L) := by
  let ξ := NetworkClass L → unitInterval
  let ρ : Measure ξ := Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  let g : ξ → RoundaboutState L := fun _ ↦ s₀
  let stepFn : RoundaboutState L → ξ → RoundaboutState L :=
    fun s u ↦ roundaboutStep s (sliceStepNoise net u)
  let streamPath : (ℕ → ξ) → ℕ → RoundaboutState L :=
    fun u t ↦ Nat.rec s₀ (fun k acc ↦ stepFn acc (u k)) t
  have hstep_meas : Measurable (Function.uncurry stepFn) :=
    (measurable_of_countable (Function.uncurry roundaboutStep)).comp
      (measurable_fst.prodMk ((measurable_sliceStepNoise net).comp measurable_snd))
  have hstream_meas : Measurable streamPath := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      exact hstep_meas.comp (ih.prodMk (measurable_pi_apply t))
  have hslice_meas : Measurable (fun (ω : CouplingSpace L) t ↦ couplingSlice t ω) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun c ↦ by
      rcases c with ⟨i, jc⟩
      induction jc using Fin.cases with
      | zero => exact measurable_pi_apply (t + 1, (i, 0))
      | succ j => exact measurable_pi_apply (t, (i, j.succ))
  have hpath_eq : (fun ω t ↦ coupledRoundabout net s₀ t ω) =
      streamPath ∘ (fun ω t ↦ couplingSlice t ω) := by
    funext ω t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [Function.comp_apply] at ih ⊢
      change roundaboutStep (coupledRoundabout net s₀ t ω) (couplingStepNoise net t ω) =
        stepFn (streamPath (fun k ↦ couplingSlice k ω) t) (couplingSlice t ω)
      rw [ih]
      rfl
  let P_opt : Measure (Option ℕ → ξ) := Measure.infinitePi fun _ ↦ ρ
  let optIdx : ℕ → Option ℕ
    | 0 => none
    | n + 1 => some n
  have hopt_inj : Function.Injective optIdx := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases h
    · cases h
    · exact congrArg Nat.succ (Option.some.inj h)
  let U_opt : ℕ → (Option ℕ → ξ) → ξ := fun k w ↦ w (optIdx k)
  have hU_opt : ∀ k, Measurable (U_opt k) := fun k ↦ measurable_pi_apply _
  have hindep_opt : iIndepFun U_opt P_opt :=
    (iIndepFun_infinitePi (X := fun (_ : Option ℕ) (x : ξ) ↦ x) fun _ ↦ measurable_id).precomp
      hopt_inj
  have hlaw_opt : ∀ k, HasLaw (U_opt k) ρ P_opt := fun k ↦
    ⟨(hU_opt k).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  have hrand : HasLaw (fun w ↦ randomizedChain g stepFn (fun k ↦ U_opt k w))
      (markovChainLaw (Measure.dirac s₀) (roundaboutKernel net)) P_opt :=
    hasLaw_randomizedChain measurable_const hstep_meas hU_opt hindep_opt hlaw_opt
      (Measure.dirac s₀) (roundaboutKernel net) (by simp)
      (map_roundaboutStep_sliceStepNoise net)
  have hrand_eq : (fun w ↦ randomizedChain g stepFn (fun k ↦ U_opt k w)) =
      streamPath ∘ (fun w (n : ℕ) ↦ w (some n)) := by
    funext w t
    induction t with
    | zero => simp [g, streamPath]
    | succ t ih =>
      simp only [Function.comp_apply, randomizedChain_succ] at ih ⊢
      rw [ih]
  have hmeas : Measurable (fun ω t ↦ coupledRoundabout net s₀ t ω) := by
    rw [hpath_eq]
    exact hstream_meas.comp hslice_meas
  refine ⟨hmeas.aemeasurable, ?_⟩
  calc (couplingMeasure L).map (fun ω t ↦ coupledRoundabout net s₀ t ω)
      = (couplingMeasure L).map (streamPath ∘ fun ω t ↦ couplingSlice t ω) := by rw [hpath_eq]
    _ = ((couplingMeasure L).map (fun ω t ↦ couplingSlice t ω)).map streamPath :=
        (Measure.map_map hstream_meas hslice_meas).symm
    _ = (Measure.infinitePi fun _ : ℕ ↦ ρ).map streamPath := by
        rw [map_couplingSlice_eq_infinitePi]
    _ = (P_opt.map (fun w (n : ℕ) ↦ w (some n))).map streamPath := by
        rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option ℕ ↦ ρ)
          (Option.some_injective ℕ)]
    _ = P_opt.map (streamPath ∘ fun w (n : ℕ) ↦ w (some n)) :=
        Measure.map_map hstream_meas (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    _ = P_opt.map (fun w ↦ randomizedChain g stepFn (fun k ↦ U_opt k w)) := by rw [hrand_eq]
    _ = markovChainLaw (Measure.dirac s₀) (roundaboutKernel net) := hrand.map_eq

-- `\label{Lemma: coupling}` (`Stability1_9_sec4.tex:125-136`, `Stability1_9_secA.tex:7-117`).
/-- Whenever the initial states satisfy `f(s₀) = x₀`, the coupled processes `coupledRoundabout`
and `coupledMulticlass` satisfy `f(X¹(ω, t)) = X²(ω, t)` for all `ω : CouplingSpace L` and all
`t : ℕ`. -/
theorem coupling_roundabout_multiclass {L : ℕ} [NeZero L] (net : RingNetwork L)
    (s₀ : RoundaboutState L) (x₀ : MulticlassState L) (h₀ : stateEquiv L s₀ = x₀)
    (ω : CouplingSpace L) (t : ℕ) :
    stateEquiv L (coupledRoundabout net s₀ t ω) = coupledMulticlass net x₀ t ω := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    simp only [coupledRoundabout_succ, coupledMulticlass_succ, stateEquiv_roundaboutStep, ih]

/-- General initial-state form of `coupling_roundabout_multiclass` for sample-path-dependent
initial states `S₀` and `X₀`. -/
theorem coupling_roundabout_multiclass_eq {L : ℕ} [NeZero L] (net : RingNetwork L)
    (S₀ : CouplingSpace L → RoundaboutState L) (X₀ : CouplingSpace L → MulticlassState L)
    (ω : CouplingSpace L) (h₀ : stateEquiv L (S₀ ω) = X₀ ω) (t : ℕ) :
    stateEquiv L (coupledRoundabout net (S₀ ω) t ω) = coupledMulticlass net (X₀ ω) t ω :=
  coupling_roundabout_multiclass net (S₀ ω) (X₀ ω) h₀ ω t

/-- **Law of the coupled multiclass queueing network (`multiclassKernel`)**: starting from `x₀`,
the path `t ↦ coupledMulticlass net x₀ t` under `couplingMeasure L` has law
`markovChainLaw (Measure.dirac x₀) (multiclassKernel net)`. -/
theorem hasLaw_coupledMulticlass {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x₀ : MulticlassState L) :
    HasLaw (fun ω t ↦ coupledMulticlass net x₀ t ω)
      (markovChainLaw (Measure.dirac x₀) (multiclassKernel net)) (couplingMeasure L) := by
  let s₀ : RoundaboutState L := (stateEquiv L).symm x₀
  have h₀ : stateEquiv L s₀ = x₀ := (stateEquiv L).apply_symm_apply x₀
  have hpath : (fun ω t ↦ coupledMulticlass net x₀ t ω) =
      (fun w : ℕ → RoundaboutState L ↦ fun t ↦ stateEquiv L (w t)) ∘
        (fun ω t ↦ coupledRoundabout net s₀ t ω) := by
    funext ω t
    exact (coupling_roundabout_multiclass net s₀ x₀ h₀ ω t).symm
  have hΦ : Measurable (fun (w : ℕ → RoundaboutState L) t ↦ stateEquiv L (w t)) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_of_countable _).comp (measurable_pi_apply t)
  have hlaw := (hasLaw_map hΦ.aemeasurable).comp (hasLaw_coupledRoundabout net s₀)
  rw [← hpath] at hlaw
  rwa [markovChainLaw_roundaboutKernel_map_stateEquiv net s₀, h₀] at hlaw

end Coupling

end Papers.arxiv_2206_07006
