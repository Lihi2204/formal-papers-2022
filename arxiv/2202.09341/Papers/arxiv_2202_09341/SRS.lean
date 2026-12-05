module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Kernel.Composition.Power

/-!
# Stochastic Recursive Sequences, Two-Sided IID Inputs, and Algorithm 1

This module formalizes Section 2 and Section 3.1 (definitions and Algorithm 1) of Masanet and Moyal
(arXiv:2202.09341v2): deterministic and random trajectories of stochastic recursive sequences (SRS),
hitting times, canonical two-sided IID driving sequences on `ℤ → V`, Markov transition kernels of
an SRS, the $q$-control condition (`def:control`), and the controlled coupling-from-the-past
algorithm (`algo1`).

## Main declarations

* `Papers.arxiv_2202_09341.srsStepN`, `Papers.arxiv_2202_09341.srsPath`: forward recursion of an
  SRS driven by `(f, v)`.
* `Papers.arxiv_2202_09341.srsHittingSteps`, `Papers.arxiv_2202_09341.srsHittingTime`: hitting
  step count and hitting time of a target state `e`.
* `Papers.arxiv_2202_09341.twoSidedIID`, `Papers.arxiv_2202_09341.IsTwoSidedIID`,
  `Papers.arxiv_2202_09341.shiftℤ`: canonical two-sided IID product measure and integer shifts.
* `Papers.arxiv_2202_09341.srsKernel`, `Papers.arxiv_2202_09341.srsKernel_pow_apply`,
  `Papers.arxiv_2202_09341.hasLaw_srsStepN_markovChainLaw`: one-step Markov kernel
  `x ↦ μ.map (f x)` and path law identification with `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2202_09341.IsControlledByAt`, `Papers.arxiv_2202_09341.IsControlledBy`:
  $q$-control of one SRS by another (`def:control`, Eq. (2)).
* `Papers.arxiv_2202_09341.algo1StopIter`, `Papers.arxiv_2202_09341.algo1Output`,
  `Papers.arxiv_2202_09341.measurable_algo1Output`: formalization and measurability of
  Algorithm 1 (`algo1`).

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Section  (L189-214): `srsStepN`, `srsPath`, `srsHittingSteps`,
    `srsHittingTime`, `hasLaw_srsStepN_markovChainLaw`.
  * Algorithm  (L243-271): `Algo1HitsAt`, `Algo1Terminates`, `algo1StopIter`,
    `algo1Output`.
  * Definition  / Eq.  (L279-289):
    `IsControlledByAt`, `IsControlledBy`.

## Formalization notes

* Algorithm  (L249-268) initializes `i` inside the outer `while` loop; if `y` is
  already an endpoint, `i` would be uninitialized on exit (though control forces `|X| ≤ 1`).
  Checking iteration `r = 0` (`T_up = -1`) ensures `i` is always initialized.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2202_09341

section SRSBasics

variable {X V : Type*}

/-- Forward `n`-step iteration of the stochastic recursive sequence driven by `(f, v)` starting at
time `k : ℤ` from initial state `x : X`: at each step `t`, transitions via `f · (v (k + t))`. -/
def srsStepN (f : X → V → X) (v : ℤ → V) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => f (srsStepN f v k n x) (v (k + n))

/-- Definitional unfolding of `srsStepN` at step `0`. -/
@[simp]
theorem srsStepN_zero (f : X → V → X) (v : ℤ → V) (k : ℤ) (x : X) :
    srsStepN f v k 0 x = x := by
  rfl

/-- Definitional unfolding of `srsStepN` at step `n + 1`. -/
@[simp]
theorem srsStepN_succ (f : X → V → X) (v : ℤ → V) (k : ℤ) (n : ℕ) (x : X) :
    srsStepN f v k (n + 1) x = f (srsStepN f v k n x) (v (k + n)) := by
  rfl

/-- Cocycle composition law for `srsStepN`: running `m + n` steps from `k` equals running `m`
steps from `k` and then `n` steps from `k + m`. -/
theorem srsStepN_add (f : X → V → X) (v : ℤ → V) (k : ℤ) (m n : ℕ) (x : X) :
    srsStepN f v k (m + n) x = srsStepN f v (k + m) n (srsStepN f v k m x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, srsStepN_succ, ih, srsStepN_succ, Nat.cast_add, add_assoc]

/-- Integer time-shift equivariance of `srsStepN`: shifting the input sequence `v` by `s`
shifts the start time `k` by `s`. -/
theorem srsStepN_shift (f : X → V → X) (v : ℤ → V) (s k : ℤ) (n : ℕ) (x : X) :
    srsStepN f (fun i ↦ v (i + s)) k n x = srsStepN f v (k + s) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [srsStepN_succ, ih]
    congr 2
    ring

/-- State `X^k_n(x)` at integer time `n` of the SRS driven by `(f, v)` initialized at time `k` with
state `x` (`X^k_k(x) = x`, `X^k_{n+1}(x) = f (X^k_n(x), v_n)` for `n ≥ k`). -/
def srsPath (f : X → V → X) (v : ℤ → V) (k n : ℤ) (x : X) : X :=
  srsStepN f v k (n - k).toNat x

/-- Definitional unfolding of `srsPath`. -/
theorem srsPath_def (f : X → V → X) (v : ℤ → V) (k n : ℤ) (x : X) :
    srsPath f v k n x = srsStepN f v k (n - k).toNat x := by
  rfl

/-- Initial condition `X^k_k(x) = x` of an SRS. -/
@[simp]
theorem srsPath_self (f : X → V → X) (v : ℤ → V) (k : ℤ) (x : X) :
    srsPath f v k k x = x := by
  simp [srsPath_def]

/-- Evaluation of `srsPath` at `k + m` for `m : ℕ`. -/
@[simp]
theorem srsPath_add_natCast (f : X → V → X) (v : ℤ → V) (k : ℤ) (m : ℕ) (x : X) :
    srsPath f v k (k + m) x = srsStepN f v k m x := by
  simp [srsPath_def]

/-- Recurrence relation `X^k_{n+1}(x) = f (X^k_n(x), v_n)` for `k ≤ n`. -/
theorem srsPath_succ {f : X → V → X} {v : ℤ → V} {k n : ℤ} (hkn : k ≤ n) (x : X) :
    srsPath f v k (n + 1) x = f (srsPath f v k n x) (v n) := by
  rw [srsPath_def, srsPath_def]
  have h1 : (n + 1 - k).toNat = (n - k).toNat + 1 := by omega
  have h2 : k + ((n - k).toNat : ℤ) = n := by omega
  rw [h1, srsStepN_succ, h2]

/-- Cocycle property of `srsPath` for `k ≤ m ≤ n`: `X^m_n(X^k_m(x)) = X^k_n(x)`. -/
theorem srsPath_comp {f : X → V → X} {v : ℤ → V} {k m n : ℤ}
    (hkm : k ≤ m) (hmn : m ≤ n) (x : X) :
    srsPath f v m n (srsPath f v k m x) = srsPath f v k n x := by
  rw [srsPath_def, srsPath_def, srsPath_def]
  have h1 : (m - k).toNat + (n - m).toNat = (n - k).toNat := by omega
  have h2 : k + ((m - k).toNat : ℤ) = m := by omega
  rw [← h1, srsStepN_add, h2]

/-- Time-shift equivariance of `srsPath`. -/
theorem srsPath_shift (f : X → V → X) (v : ℤ → V) (s k n : ℤ) (x : X) :
    srsPath f (fun i ↦ v (i + s)) k n x = srsPath f v (k + s) (n + s) x := by
  rw [srsPath_def, srsPath_def, srsStepN_shift]
  congr 1
  omega

/-- Measurability of `v ↦ srsStepN f v k n x` with respect to the σ-algebra generated by
coordinates strictly before `k + n`. -/
theorem measurable_srsStepN_le [MeasurableSpace X] [mV : MeasurableSpace V] {f : X → V → X}
    (hf : Measurable (Function.uncurry f)) (k : ℤ) (n : ℕ) (x : X) :
    @Measurable (ℤ → V) X
      (⨆ i ∈ ({j : ℤ | j < k + n} : Set ℤ), MeasurableSpace.comap (fun v ↦ v i) mV) _
      (fun v ↦ srsStepN f v k n x) := by
  induction n with
  | zero =>
    simp only [srsStepN_zero]
    exact measurable_const
  | succ n ih =>
    have hle1 : (⨆ i ∈ ({j : ℤ | j < k + n} : Set ℤ),
          MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV) ≤
        ⨆ i ∈ ({j : ℤ | j < k + ((n + 1 : ℕ) : ℤ)} : Set ℤ),
          MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV := by
      refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
      simp only [Set.mem_ofPred_eq] at hi
      have hi' : i < k + ((n + 1 : ℕ) : ℤ) := by omega
      exact le_iSup₂_of_le i hi' le_rfl
    have ih' := ih.mono hle1 le_rfl
    have hmem : k + n < k + ((n + 1 : ℕ) : ℤ) := by omega
    have hcoord : @Measurable (ℤ → V) V
        (⨆ i ∈ ({j : ℤ | j < k + ((n + 1 : ℕ) : ℤ)} : Set ℤ),
          MeasurableSpace.comap (fun v ↦ v i) mV) _
        (fun v ↦ v (k + n)) :=
      (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (k + n) hmem le_rfl) le_rfl
    simp only [srsStepN_succ]
    exact hf.comp (ih'.prodMk hcoord)

/-- Measurability of `v ↦ srsStepN f v k n x` when `Function.uncurry f` is measurable. -/
theorem measurable_srsStepN [MeasurableSpace X] [MeasurableSpace V] {f : X → V → X}
    (hf : Measurable (Function.uncurry f)) (k : ℤ) (n : ℕ) (x : X) :
    Measurable (fun v : ℤ → V ↦ srsStepN f v k n x) := by
  induction n with
  | zero =>
    simp only [srsStepN_zero]
    exact measurable_const
  | succ n ih =>
    simp only [srsStepN_succ]
    exact hf.comp (ih.prodMk (measurable_pi_apply (k + n)))

/-- Joint measurability of `(x, v) ↦ srsStepN f v k n x`. -/
theorem measurable_uncurry_srsStepN [MeasurableSpace X] [MeasurableSpace V] {f : X → V → X}
    (hf : Measurable (Function.uncurry f)) (k : ℤ) (n : ℕ) :
    Measurable (fun p : X × (ℤ → V) ↦ srsStepN f p.2 k n p.1) := by
  induction n with
  | zero =>
    simp only [srsStepN_zero]
    exact measurable_fst
  | succ n ih =>
    simp only [srsStepN_succ]
    exact hf.comp (ih.prodMk ((measurable_pi_apply (k + n)).comp measurable_snd))

/-- Measurability of `v ↦ srsPath f v k n x`. -/
theorem measurable_srsPath [MeasurableSpace X] [MeasurableSpace V] {f : X → V → X}
    (hf : Measurable (Function.uncurry f)) (k n : ℤ) (x : X) :
    Measurable (fun v : ℤ → V ↦ srsPath f v k n x) :=
  measurable_srsStepN hf k _ x

end SRSBasics

section HittingTimes

variable {X V : Type*}

/-- Step count `τ^{X,k}_e(x) - k ∈ ℕ∞` until `srsStepN f v k n x = e`. Equal to `⊤` if `e` is
never visited from `x` starting at time `k`. -/
noncomputable def srsHittingSteps (f : X → V → X) (v : ℤ → V) (e : X) (k : ℤ) (x : X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : srsStepN f v k n x = e), (n : ℕ∞)

/-- Integer hitting time `τ^{X,k}_e(x) = inf { n ≥ k : X^k_n(x) = e }` valued in `WithTop ℤ`. -/
noncomputable def srsHittingTime (f : X → V → X) (v : ℤ → V) (e : X) (k : ℤ) (x : X) : WithTop ℤ :=
  (srsHittingSteps f v e k x).map (fun n : ℕ ↦ k + (n : ℤ))

/-- Definitional unfolding of `srsHittingSteps`. -/
theorem srsHittingSteps_def (f : X → V → X) (v : ℤ → V) (e : X) (k : ℤ) (x : X) :
    srsHittingSteps f v e k x = ⨅ (n : ℕ) (_ : srsStepN f v k n x = e), (n : ℕ∞) := by
  rfl

/-- Characterization of `srsHittingSteps f v e k x ≤ m` for `m : ℕ`. -/
theorem srsHittingSteps_le_iff {f : X → V → X} {v : ℤ → V} {e : X} {k : ℤ} {x : X} {m : ℕ} :
    srsHittingSteps f v e k x ≤ m ↔ ∃ n ≤ m, srsStepN f v k n x = e := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hge : (m + 1 : ℕ∞) ≤ srsHittingSteps f v e k x := by
      rw [srsHittingSteps_def]
      refine le_iInf₂ fun n hn ↦ ?_
      have hmn : m < n := lt_of_not_ge fun hle ↦ hnone n hle hn
      exact_mod_cast Nat.succ_le_of_lt hmn
    have hlt : (m : ℕ∞) < (m + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
    exact (lt_of_le_of_lt (h.trans' hge) hlt).false
  · rintro ⟨n, hnm, hn⟩
    rw [srsHittingSteps_def]
    refine iInf₂_le_of_le n hn ?_
    exact_mod_cast hnm

/-- Characterization of `srsHittingSteps f v e k x < ⊤`. -/
theorem srsHittingSteps_lt_top_iff {f : X → V → X} {v : ℤ → V} {e : X} {k : ℤ} {x : X} :
    srsHittingSteps f v e k x < ⊤ ↔ ∃ n : ℕ, srsStepN f v k n x = e := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h.ne
    have hle : srsHittingSteps f v e k x ≤ m := by rw [← hm]
    obtain ⟨n, _, hn⟩ := srsHittingSteps_le_iff.mp hle
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (srsHittingSteps_le_iff.mpr ⟨n, le_rfl, hn⟩) (ENat.natCast_lt_top n)

/-- Relation between `srsHittingTime` and `srsHittingSteps`: `τ^{X,k}_e(x) ≤ n ↔ τ_steps ≤ n - k`
when `k ≤ n`. -/
theorem srsHittingTime_le_iff {f : X → V → X} {v : ℤ → V} {e : X} {k n : ℤ} (hkn : k ≤ n)
    {x : X} :
    srsHittingTime f v e k x ≤ (n : WithTop ℤ) ↔
      srsHittingSteps f v e k x ≤ ((n - k).toNat : ℕ∞) := by
  unfold srsHittingTime
  rcases eq_or_ne (srsHittingSteps f v e k x) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm, ENat.map_natCast]
    simp only [WithTop.coe_le_coe, Nat.cast_le]
    omega

/-- Time-shift equivariance of `srsHittingSteps`. -/
theorem srsHittingSteps_shift (f : X → V → X) (v : ℤ → V) (e : X) (s k : ℤ) (x : X) :
    srsHittingSteps f (fun i ↦ v (i + s)) e k x = srsHittingSteps f v e (k + s) x := by
  simp only [srsHittingSteps_def, srsStepN_shift]

/-- Measurability of `{v | srsHittingSteps f v e k x ≤ m}` when `[MeasurableSingletonClass X]`
and `Function.uncurry f` is measurable. -/
theorem measurableSet_srsHittingSteps_le [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace V] {f : X → V → X} (hf : Measurable (Function.uncurry f))
    (e : X) (k : ℤ) (x : X) (m : ℕ) :
    MeasurableSet {v : ℤ → V | srsHittingSteps f v e k x ≤ m} := by
  have heq : {v : ℤ → V | srsHittingSteps f v e k x ≤ (m : ℕ∞)} =
      ⋃ n ∈ Finset.range (m + 1), {v : ℤ → V | srsStepN f v k n x = e} := by
    ext v
    simp only [Set.mem_ofPred_eq, srsHittingSteps_le_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun n _ ↦
    (measurableSet_singleton e).preimage (measurable_srsStepN hf k n x)

/-- Measurability of `{v | srsHittingSteps f v e k x < ⊤}` when `[MeasurableSingletonClass X]`
and `Function.uncurry f` is measurable. -/
theorem measurableSet_srsHittingSteps_lt_top [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace V] {f : X → V → X} (hf : Measurable (Function.uncurry f))
    (e : X) (k : ℤ) (x : X) :
    MeasurableSet {v : ℤ → V | srsHittingSteps f v e k x < ⊤} := by
  have heq : {v : ℤ → V | srsHittingSteps f v e k x < ⊤} =
      ⋃ n : ℕ, {v : ℤ → V | srsStepN f v k n x = e} := by
    ext v
    simp [srsHittingSteps_lt_top_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_singleton e).preimage (measurable_srsStepN hf k n x)

end HittingTimes

section Shiftℤ

variable {V : Type*}

/-- Equivalence shifting integer indices by `k : ℤ`. -/
def shiftEquivℤ (k : ℤ) : ℤ ≃ ℤ where
  toFun n := n + k
  invFun n := n - k
  left_inv n := by dsimp only; omega
  right_inv n := by dsimp only; omega

/-- Integer shift map on two-sided sequences `ℤ → V`. -/
def shiftℤ (k : ℤ) (v : ℤ → V) : ℤ → V := fun n ↦ v (n + k)

/-- Definitional unfolding of `shiftℤ`. -/
@[simp]
theorem shiftℤ_apply (k : ℤ) (v : ℤ → V) (n : ℤ) :
    shiftℤ k v n = v (n + k) := by
  rfl

end Shiftℤ

section TwoSidedIID

variable {V : Type*} [MeasurableSpace V]

/-- Predicate asserting that `(v_n)_{n ∈ ℤ}` is a two-sided IID sequence on `(Ω, P)` with common
marginal distribution `μ`. -/
def IsTwoSidedIID {Ω : Type*} [MeasurableSpace Ω]
    (v : ℤ → Ω → V) (μ : Measure V) (P : Measure Ω) : Prop :=
  iIndepFun v P ∧ ∀ n : ℤ, HasLaw (v n) μ P

/-- Definitional unfolding of `IsTwoSidedIID`. -/
@[simp]
theorem isTwoSidedIID_iff {Ω : Type*} [MeasurableSpace Ω]
    (v : ℤ → Ω → V) (μ : Measure V) (P : Measure Ω) :
    IsTwoSidedIID v μ P ↔ iIndepFun v P ∧ ∀ n : ℤ, HasLaw (v n) μ P := by
  rfl

/-- Canonical two-sided IID product measure on `ℤ → V` with identical coordinate law `μ`. -/
noncomputable def twoSidedIID (μ : Measure V) : Measure (ℤ → V) :=
  Measure.infinitePi (fun _ : ℤ ↦ μ)

/-- Definitional unfolding of `twoSidedIID`. -/
theorem twoSidedIID_def (μ : Measure V) :
    twoSidedIID μ = Measure.infinitePi (fun _ : ℤ ↦ μ) := by
  rfl

/-- `twoSidedIID μ` is a probability measure whenever `μ` is a probability measure. -/
scoped instance instIsProbabilityMeasureTwoSidedIID (μ : Measure V) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (twoSidedIID μ) := by
  rw [twoSidedIID_def]
  infer_instance

/-- The coordinate projections on `(ℤ → V, twoSidedIID μ)` form a two-sided IID sequence with law
`μ`. -/
theorem isTwoSidedIID_eval (μ : Measure V) [IsProbabilityMeasure μ] :
    IsTwoSidedIID (fun n (v : ℤ → V) ↦ v n) μ (twoSidedIID μ) := by
  rw [isTwoSidedIID_iff, twoSidedIID_def]
  refine ⟨iIndepFun_infinitePi (X := fun (_ : ℤ) (v : V) ↦ v) (fun _ ↦ measurable_id), ?_⟩
  intro n
  exact ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩

/-- Path-space law characterization: if `v : ℤ → Ω → V` is two-sided IID with law `μ` and
coordinatewise measurable, then `ω ↦ (fun n ↦ v n ω)` has law `twoSidedIID μ`. -/
theorem IsTwoSidedIID.hasLaw_traj {Ω : Type*} [MeasurableSpace Ω]
    {v : ℤ → Ω → V} {μ : Measure V} {P : Measure Ω}
    (hv : IsTwoSidedIID v μ P) (hm : ∀ n : ℤ, Measurable (v n)) :
    HasLaw (fun ω n ↦ v n ω) (twoSidedIID μ) P := by
  rw [isTwoSidedIID_iff] at hv
  rw [twoSidedIID_def]
  exact hv.1.hasLaw_infinitePi hv.2 (measurable_pi_iff.2 hm).aemeasurable

/-- Measurability of `shiftℤ k`. -/
@[fun_prop]
theorem measurable_shiftℤ (k : ℤ) : Measurable (shiftℤ k : (ℤ → V) → (ℤ → V)) :=
  measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + k)

/-- Stationarity of the canonical two-sided IID measure under integer shifts `shiftℤ k`. -/
theorem measurePreserving_shiftℤ (μ : Measure V) [IsProbabilityMeasure μ] (k : ℤ) :
    MeasurePreserving (shiftℤ k) (twoSidedIID μ) (twoSidedIID μ) where
  measurable := measurable_shiftℤ k
  map_eq := by
    let e : ℤ ≃ ℤ := (shiftEquivℤ k).symm
    have hshift : (shiftℤ k : (ℤ → V) → (ℤ → V)) = MeasurableEquiv.piCongrLeft (fun _ ↦ V) e := by
      ext v n
      simp [shiftℤ_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e, shiftEquivℤ]
    rw [twoSidedIID_def, hshift]
    simpa only using Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ μ) e

/-- Shift invariance of the law of `srsStepN` along `twoSidedIID μ`: starting at time `k` has the
same distribution as starting at time `0`. -/
theorem map_srsStepN_twoSidedIID {X : Type*} [MeasurableSpace X] {f : X → V → X}
    (hf : Measurable (Function.uncurry f)) (μ : Measure V) [IsProbabilityMeasure μ]
    (k : ℤ) (n : ℕ) (x : X) :
    (twoSidedIID μ).map (fun v ↦ srsStepN f v k n x) =
      (twoSidedIID μ).map (fun v ↦ srsStepN f v 0 n x) := by
  have hcomp : (fun v : ℤ → V ↦ srsStepN f v k n x) =
      (fun v : ℤ → V ↦ srsStepN f v 0 n x) ∘ shiftℤ k := by
    ext v
    have hfn : shiftℤ k v = fun i ↦ v (i + k) := funext (shiftℤ_apply k v)
    rw [Function.comp_apply, hfn, srsStepN_shift, zero_add]
  rw [hcomp, ← Measure.map_map (measurable_srsStepN hf 0 n x) (measurable_shiftℤ k),
    (measurePreserving_shiftℤ μ k).map_eq]

/-- Shift invariance of the hitting step count event `{τ^{Y,k}_e(y) ≤ m}` under `twoSidedIID μ`. -/
theorem twoSidedIID_srsHittingSteps_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : X → V → X} (hf : Measurable (Function.uncurry f)) (μ : Measure V)
    [IsProbabilityMeasure μ] (e : X) (k : ℤ) (x : X) (m : ℕ) :
    twoSidedIID μ {v | srsHittingSteps f v e k x ≤ m} =
      twoSidedIID μ {v | srsHittingSteps f v e 0 x ≤ m} := by
  have hpre : shiftℤ k ⁻¹' {v | srsHittingSteps f v e 0 x ≤ (m : ℕ∞)} =
      {v | srsHittingSteps f v e k x ≤ (m : ℕ∞)} := by
    ext v
    have hfn : shiftℤ k v = fun i ↦ v (i + k) := funext (shiftℤ_apply k v)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfn, srsHittingSteps_shift, zero_add]
  rw [← hpre, ← Measure.map_apply (measurable_shiftℤ k)
      (measurableSet_srsHittingSteps_le hf e 0 x m),
    (measurePreserving_shiftℤ μ k).map_eq]

end TwoSidedIID

section SRSKernel

variable {X V : Type*} [MeasurableSpace X] [mV : MeasurableSpace V]

/-- One-step Markov transition kernel `x ↦ μ.map (f x)` of an SRS driven by `(f, μ)`. -/
noncomputable def srsKernel (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [SFinite μ] : Kernel X X where
  toFun x := μ.map (f x)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hm : Measurable (fun p : X × V ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f p.1 p.2)) :=
      (measurable_const.indicator hs).comp hf
    have hlint : Measurable (fun x : X ↦ ∫⁻ v, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x v) ∂μ) :=
      hm.lintegral_prod_right'
    have h_eq : (fun x : X ↦ ∫⁻ v, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x v) ∂μ) =
        fun x : X ↦ μ.map (f x) s := by
      ext x
      have hf' : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hf' hs, ← MeasureTheory.lintegral_indicator_one (hs.preimage hf')]
      rfl
    rwa [← h_eq]

/-- Pointwise evaluation of `srsKernel`. -/
@[simp]
theorem srsKernel_apply (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [SFinite μ] (x : X) :
    srsKernel f hf μ x = μ.map (f x) := by
  rfl

/-- When `μ` is a probability measure, `srsKernel f hf μ` is a Markov kernel. -/
scoped instance instIsMarkovKernelSrsKernel (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] :
    IsMarkovKernel (srsKernel f hf μ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [srsKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

private lemma indepFun_srsStepN_coord (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] (k : ℤ) (n : ℕ) (x : X) :
    IndepFun (fun v : ℤ → V ↦ srsStepN f v k n x) (fun v : ℤ → V ↦ v (k + n))
      (twoSidedIID μ) := by
  have hi := (isTwoSidedIID_eval μ).1
  have hind : Indep
      (⨆ i ∈ ({j : ℤ | j < k + n} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV)
      (⨆ i ∈ ({k + (n : ℤ)} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV)
      (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi ?_
    rw [Set.disjoint_singleton_right]
    simp
  have hm1 := measurable_srsStepN_le hf k n x
  have hm2 : @Measurable (ℤ → V) V
      (⨆ i ∈ ({k + (n : ℤ)} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV) _
      (fun v ↦ v (k + n)) :=
    (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (k + (n : ℤ)) rfl le_rfl) le_rfl
  exact indep_of_indep_of_le hind hm1.comap_le hm2.comap_le

private lemma indepFun_srsPrefix_coord (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] (k : ℤ) (n : ℕ) (x : X) :
    IndepFun (fun v (i : Fin (n + 1)) ↦ srsStepN f v k i.1 x) (fun v : ℤ → V ↦ v (k + n))
      (twoSidedIID μ) := by
  have hi := (isTwoSidedIID_eval μ).1
  have hind : Indep
      (⨆ i ∈ ({j : ℤ | j < k + n} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV)
      (⨆ i ∈ ({k + (n : ℤ)} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV)
      (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi ?_
    rw [Set.disjoint_singleton_right]
    simp
  have hm1_le : MeasurableSpace.comap
      (fun v (i : Fin (n + 1)) ↦ srsStepN f v k i.1 x) MeasurableSpace.pi ≤
      ⨆ i ∈ ({j : ℤ | j < k + n} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hi_le : (i.1 : ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hle : (⨆ j ∈ ({m : ℤ | m < k + i.1} : Set ℤ),
          MeasurableSpace.comap (fun v : ℤ → V ↦ v j) mV) ≤
        ⨆ j ∈ ({m : ℤ | m < k + n} : Set ℤ),
          MeasurableSpace.comap (fun v : ℤ → V ↦ v j) mV := by
      refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      simp only [Set.mem_ofPred_eq] at hj
      exact le_iSup₂_of_le j (lt_of_lt_of_le hj (add_le_add_right hi_le k)) le_rfl
    exact (measurable_srsStepN_le hf k i.1 x).comap_le.trans hle
  have hm2 : @Measurable (ℤ → V) V
      (⨆ i ∈ ({k + (n : ℤ)} : Set ℤ),
        MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV) _
      (fun v ↦ v (k + n)) :=
    (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (k + (n : ℤ)) rfl le_rfl) le_rfl
  exact indep_of_indep_of_le hind hm1_le hm2.comap_le

private lemma map_prod_srsKernel_eq_bind {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (g : α → X) (hg : Measurable g)
    (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] :
    (ν.prod μ).map (fun p : α × V ↦ (p.1, f (g p.1) p.2)) =
      ν ⊗ₘ (srsKernel f hf μ).comap g hg := by
  have hm : Measurable (fun p : α × V ↦ (p.1, f (g p.1) p.2)) :=
    measurable_fst.prodMk (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply hs, Measure.prod_apply (hs.preimage hm)]
  refine lintegral_congr_ae (ae_of_all ν fun a ↦ ?_)
  dsimp only
  have hfga : Measurable (f (g a)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.comap_apply, srsKernel_apply,
    Measure.map_apply hfga (hs.preimage measurable_prodMk_left)]
  rfl

/-- The `n`-step transition law `(srsKernel f hf μ ^ n) x` agrees with the pushforward of
`twoSidedIID μ` along `v ↦ srsStepN f v k n x`. -/
theorem srsKernel_pow_apply (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] (k : ℤ) (n : ℕ) (x : X) :
    (srsKernel f hf μ ^ n) x = (twoSidedIID μ).map (fun v ↦ srsStepN f v k n x) := by
  rw [map_srsStepN_twoSidedIID hf μ k n x]
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    simp only [srsStepN_zero]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih]
    have hind := indepFun_srsStepN_coord f hf μ 0 n x
    have hprod := hind.map_prod_eq_prod_map_map
      (measurable_srsStepN hf 0 n x).aemeasurable (measurable_pi_apply (0 + (n : ℤ))).aemeasurable
    have heval : (twoSidedIID μ).map (fun v : ℤ → V ↦ v (0 + (n : ℤ))) = μ := by
      rw [twoSidedIID_def]
      exact Measure.infinitePi_map_eval (fun _ ↦ μ) _
    rw [heval] at hprod
    have hcomp : (fun v : ℤ → V ↦ srsStepN f v 0 (1 + n) x) =
        Function.uncurry f ∘ (fun v : ℤ → V ↦ (srsStepN f v 0 n x, v (0 + (n : ℤ)))) := by
      ext v
      rw [Nat.add_comm 1 n, srsStepN_succ]
      rfl
    rw [hcomp, ← Measure.map_map hf ((measurable_srsStepN hf 0 n x).prodMk (measurable_pi_apply _)),
      hprod]
    ext s hs
    rw [Measure.map_apply hf hs, Measure.bind_apply hs (srsKernel f hf μ).aemeasurable,
      Measure.prod_apply (hs.preimage hf)]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hf' : Measurable (f y) := hf.comp (measurable_const.prodMk measurable_id)
    rw [srsKernel_apply, Measure.map_apply hf' hs]
    rfl

/-- Path-law identification: starting at `x` at time `k`, the sequence
`(srsStepN f · k n x)_{n ∈ ℕ}` under `twoSidedIID μ` has the Markov chain path law
`markovChainLaw (Measure.dirac x) (srsKernel f hf μ)`. -/
theorem hasLaw_srsStepN_markovChainLaw (f : X → V → X) (hf : Measurable (Function.uncurry f))
    (μ : Measure V) [IsProbabilityMeasure μ] (k : ℤ) (x : X) :
    HasLaw (fun v (n : ℕ) ↦ srsStepN f v k n x)
      (markovChainLaw (Measure.dirac x) (srsKernel f hf μ)) (twoSidedIID μ) := by
  refine ⟨(measurable_pi_iff.2 fun n ↦ measurable_srsStepN hf k n x).aemeasurable, ?_⟩
  refine Measure.eq_markovChainLaw (Measure.dirac x) (srsKernel f hf μ) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0)
      (measurable_pi_iff.2 fun m ↦ measurable_srsStepN hf k m x)]
    have h0 : ((fun w : ℕ → X ↦ w 0) ∘ (fun v n ↦ srsStepN f v k n x)) = fun _ ↦ x := rfl
    rw [h0, Measure.map_const, measure_univ, one_smul]
  · let pref := fun (v : ℤ → V) (i : Fin (n + 1)) ↦ srsStepN f v k i.1 x
    have hpref_meas : Measurable pref := measurable_pi_iff.2 fun i ↦ measurable_srsStepN hf k i.1 x
    have hind := indepFun_srsPrefix_coord f hf μ k n x
    have hprod := hind.map_prod_eq_prod_map_map hpref_meas.aemeasurable
      (measurable_pi_apply (k + (n : ℤ))).aemeasurable
    have heval : (twoSidedIID μ).map (fun v : ℤ → V ↦ v (k + (n : ℤ))) = μ := by
      rw [twoSidedIID_def]
      exact Measure.infinitePi_map_eval (fun _ ↦ μ) _
    rw [heval] at hprod
    have hpair1 : (fun w : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ w i.1), w (n + 1))) ∘
        (fun v m ↦ srsStepN f v k m x) =
        (fun p : (Fin (n + 1) → X) × V ↦ (p.1, f (p.1 (Fin.last n)) p.2)) ∘
        (fun v ↦ (pref v, v (k + (n : ℤ)))) := by
      ext v
      · rfl
      · simp [pref, srsStepN_succ]
    have hpair2 : (fun w : ℕ → X ↦ fun i : Fin (n + 1) ↦ w i.1) ∘
        (fun v m ↦ srsStepN f v k m x) = pref := rfl
    have hm_in : Measurable (fun p : (Fin (n + 1) → X) × V ↦ (p.1 (Fin.last n), p.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    have hm2 : Measurable (fun p : (Fin (n + 1) → X) × V ↦ f (p.1 (Fin.last n)) p.2) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hf.comp hm_in
    have hm_pair : Measurable (fun p : (Fin (n + 1) → X) × V ↦ (p.1, f (p.1 (Fin.last n)) p.2)) :=
      measurable_fst.prodMk hm2
    rw [Measure.map_map (by fun_prop) (measurable_pi_iff.2 fun m ↦ measurable_srsStepN hf k m x),
      Measure.map_map (by fun_prop) (measurable_pi_iff.2 fun m ↦ measurable_srsStepN hf k m x),
      hpair1, hpair2,
      ← Measure.map_map hm_pair (hpref_meas.prodMk (measurable_pi_apply (k + (n : ℤ)))),
      hprod]
    exact map_prod_srsKernel_eq_bind ((twoSidedIID μ).map pref)
      (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n)) f hf μ

end SRSKernel

section ControlAndAlgo1

variable {X Y V : Type*}

/-- Trajectory-wise $q$-control condition at a fixed input sequence `v : ℤ → V`:
for every endpoint `b i` and `k ≤ k + n`, `Y^k_{k+n}(y) = b i` forces `X^k_{k+n}(x) = a i` for
every initial state `x : X` (`def:control`, Eq. (2)). -/
def IsControlledByAt (f : X → V → X) (g : Y → V → Y) (v : ℤ → V) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) : Prop :=
  ∀ (i : Fin q) (k : ℤ) (n : ℕ),
    srsStepN g v k n y = b i → ∀ x : X, srsStepN f v k n x = a i

/-- Universal $q$-control of the SRS driven by `f` by the SRS driven by `g` (`def:control`). -/
def IsControlledBy (f : X → V → X) (g : Y → V → Y) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) : Prop :=
  ∀ v : ℤ → V, IsControlledByAt f g v a b y

/-- Equivalence characterization for `IsControlledByAt`. -/
@[simp]
theorem isControlledByAt_iff (f : X → V → X) (g : Y → V → Y) (v : ℤ → V) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) :
    IsControlledByAt f g v a b y ↔
      ∀ (i : Fin q) (k : ℤ) (n : ℕ),
        srsStepN g v k n y = b i → ∀ x : X, srsStepN f v k n x = a i := by
  rfl

/-- Equivalence characterization for `IsControlledBy`. -/
@[simp]
theorem isControlledBy_iff (f : X → V → X) (g : Y → V → Y) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) :
    IsControlledBy f g a b y ↔ ∀ v : ℤ → V, IsControlledByAt f g v a b y := by
  rfl

/-- Shift invariance of `IsControlledByAt`. -/
theorem IsControlledByAt.shift {f : X → V → X} {g : Y → V → Y} {v : ℤ → V} {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y} (h : IsControlledByAt f g v a b y) (s : ℤ) :
    IsControlledByAt f g (shiftℤ s v) a b y := by
  intro i k n hhit x
  have hfn : shiftℤ s v = fun j ↦ v (j + s) := funext (shiftℤ_apply s v)
  rw [hfn, srsStepN_shift] at hhit ⊢
  exact h i (k + s) n hhit x

/-- Predicated termination of Algorithm 1 at iteration `r : ℕ`. -/
def Algo1HitsAt (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y) (v : ℤ → V) (r : ℕ) : Prop :=
  ∃ n ≤ 2 ^ r, ∃ i : Fin q, srsStepN g v (-(2 ^ r : ℤ)) n y = b i

/-- Characterization of `Algo1HitsAt`. -/
@[simp]
theorem algo1HitsAt_iff (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y) (v : ℤ → V) (r : ℕ) :
    Algo1HitsAt g b y v r ↔ ∃ n ≤ 2 ^ r, ∃ i : Fin q, srsStepN g v (-(2 ^ r : ℤ)) n y = b i := by
  rfl

/-- Algorithm 1 hits within iteration `r` whenever `srsHittingSteps g v (b i) (-2^r) y ≤ 2^r`
for some `i : Fin q`. -/
theorem algo1HitsAt_of_hittingSteps_le {g : Y → V → Y} {q : ℕ} {b : Fin q → Y} {y : Y}
    {v : ℤ → V} {r : ℕ} (i : Fin q)
    (h : srsHittingSteps g v (b i) (-(2 ^ r : ℤ)) y ≤ (2 ^ r : ℕ∞)) :
    Algo1HitsAt g b y v r := by
  obtain ⟨n, hn, hbn⟩ := srsHittingSteps_le_iff.mp h
  exact ⟨n, hn, i, hbn⟩

/-- Termination predicate of Algorithm 1 on trajectory `v : ℤ → V`. -/
def Algo1Terminates (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y) (v : ℤ → V) : Prop :=
  ∃ r : ℕ, Algo1HitsAt g b y v r

/-- Characterization of `Algo1Terminates`. -/
@[simp]
theorem algo1Terminates_iff (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y) (v : ℤ → V) :
    Algo1Terminates g b y v ↔ ∃ r : ℕ, Algo1HitsAt g b y v r := by
  rfl

/-- Earliest iteration index `r : ℕ` (`T_up = -2^r`) at which Algorithm 1 terminates (totalized to
`0` when it never terminates). -/
noncomputable def algo1StopIter (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y)
    (v : ℤ → V) : ℕ := by
  classical
  exact if h : Algo1Terminates g b y v then Nat.find h else 0

private lemma algo1StopIter_of_not_terminates {g : Y → V → Y} {q : ℕ} {b : Fin q → Y} {y : Y}
    {v : ℤ → V} (h : ¬ Algo1Terminates g b y v) :
    algo1StopIter g b y v = 0 := by
  classical
  unfold algo1StopIter
  split_ifs
  rfl

/-- When `Algo1Terminates`, `algo1StopIter` satisfies `Algo1HitsAt`. -/
theorem algo1HitsAt_stopIter {g : Y → V → Y} {q : ℕ} {b : Fin q → Y} {y : Y} {v : ℤ → V}
    (h : Algo1Terminates g b y v) :
    Algo1HitsAt g b y v (algo1StopIter g b y v) := by
  classical
  unfold algo1StopIter
  split_ifs
  exact Nat.find_spec h

/-- `algo1StopIter` is at most any iteration `r` where `Algo1HitsAt` holds. -/
theorem algo1StopIter_le_of_hitsAt {g : Y → V → Y} {q : ℕ} {b : Fin q → Y} {y : Y} {v : ℤ → V}
    {r : ℕ} (hr : Algo1HitsAt g b y v r) :
    algo1StopIter g b y v ≤ r := by
  classical
  have ht : Algo1Terminates g b y v := ⟨r, hr⟩
  unfold algo1StopIter
  split_ifs
  exact Nat.find_min' ht hr

private lemma not_algo1HitsAt_lt_stopIter {g : Y → V → Y} {q : ℕ} {b : Fin q → Y} {y : Y}
    {v : ℤ → V} (ht : Algo1Terminates g b y v) {m : ℕ} (hm : m < algo1StopIter g b y v) :
    ¬ Algo1HitsAt g b y v m := by
  classical
  unfold algo1StopIter at hm
  split_ifs at hm
  exact Nat.find_min ht hm

/-- Canonical deterministic output of Algorithm 1 (`algo1`) on trajectory `v`, choosing the
earliest iteration `r`, earliest hit step `n ≤ 2^r`, and least matching endpoint index `i < q`
so that `algo1Output` is Borel-measurable without arbitrary choice selectors. -/
noncomputable def algo1Output (f : X → V → X) (g : Y → V → Y) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) (v : ℤ → V) : X := by
  classical
  exact if h : Algo1Terminates g b y v then
    let r := Nat.find h
    let hr : Algo1HitsAt g b y v r := Nat.find_spec h
    let n := Nat.find hr
    let hn : ∃ i : ℕ, ∃ hi : i < q,
        srsStepN g v (-(2 ^ r : ℤ)) n y = b ⟨i, hi⟩ :=
      let ⟨_, i, hi⟩ := Nat.find_spec hr
      ⟨i.1, i.2, hi⟩
    let i := Nat.find hn
    let hi : i < q := (Nat.find_spec hn).1
    srsStepN f v (-(2 ^ r : ℤ) + n) (2 ^ r - n) (a ⟨i, hi⟩)
  else x₀

private lemma algo1Output_of_not_terminates {f : X → V → X} {g : Y → V → Y} {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (h : ¬ Algo1Terminates g b y v) :
    algo1Output f g a b y x₀ v = x₀ := by
  classical
  unfold algo1Output
  split_ifs
  rfl

private lemma algo1Output_eq {f : X → V → X} {g : Y → V → Y} {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (ht : Algo1Terminates g b y v) :
    ∃ (r : ℕ) (n : ℕ) (_ : n ≤ 2 ^ r) (i : Fin q),
      r = algo1StopIter g b y v ∧
      srsStepN g v (-(2 ^ r : ℤ)) n y = b i ∧
      (∀ m < n, ∀ j : Fin q, srsStepN g v (-(2 ^ r : ℤ)) m y ≠ b j) ∧
      (∀ j : Fin q, j.1 < i.1 → srsStepN g v (-(2 ^ r : ℤ)) n y ≠ b j) ∧
      algo1Output f g a b y x₀ v = srsStepN f v (-(2 ^ r : ℤ) + n) (2 ^ r - n) (a i) := by
  classical
  let r := Nat.find ht
  have hr_eq : r = algo1StopIter g b y v := by
    unfold algo1StopIter
    split_ifs
    rfl
  have hr : Algo1HitsAt g b y v r := Nat.find_spec ht
  let n := Nat.find hr
  have hn_spec : n ≤ 2 ^ r ∧ ∃ i : Fin q, srsStepN g v (-(2 ^ r : ℤ)) n y = b i :=
    Nat.find_spec hr
  have hex : ∃ i : ℕ, ∃ hi : i < q, srsStepN g v (-(2 ^ r : ℤ)) n y = b ⟨i, hi⟩ := by
    rcases hn_spec.2 with ⟨i, hi⟩
    exact ⟨i.1, i.2, hi⟩
  let i := Nat.find hex
  have hi_spec : ∃ hi : i < q, srsStepN g v (-(2 ^ r : ℤ)) n y = b ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨r, n, hn_spec.1, ⟨i, hi_spec.1⟩, hr_eq, hi_spec.2, ?_, ?_, ?_⟩
  · intro m hm j hj
    exact Nat.find_min hr hm ⟨hm.le.trans hn_spec.1, j, hj⟩
  · intro j hj hbj
    exact Nat.find_min hex hj ⟨j.2, hbj⟩
  · unfold algo1Output
    split_ifs
    rfl

/-- Backwards coalescence key identity: whenever `Algo1Terminates g b y v` holds and `v` satisfies
`IsControlledByAt f g v a b y`, every horizon `M ≥ 2 ^ algo1StopIter g b y v` and every initial
state `x : X` satisfies `srsStepN f v (-M : ℤ) M x = algo1Output f g a b y x₀ v`. -/
theorem srsStepN_eq_algo1Output_of_ge {f : X → V → X} {g : Y → V → Y} {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (hctrl : IsControlledByAt f g v a b y) (hterm : Algo1Terminates g b y v)
    {M : ℕ} (hM : 2 ^ algo1StopIter g b y v ≤ M) (x : X) :
    srsStepN f v (-(M : ℤ)) M x = algo1Output f g a b y x₀ v := by
  obtain ⟨r, n, hn_le, i, hr_eq, hhit, _, _, hout⟩ := algo1Output_eq (f := f) (a := a)
    (x₀ := x₀) hterm
  rw [← hr_eq] at hM
  rw [hout]
  have hsplit : M = (M - 2 ^ r) + (n + (2 ^ r - n)) := by omega
  have hcocycle : srsStepN f v (-(M : ℤ)) M x =
      srsStepN f v (-(2 ^ r : ℤ) + n) (2 ^ r - n)
        (srsStepN f v (-(2 ^ r : ℤ)) n (srsStepN f v (-(M : ℤ)) (M - 2 ^ r) x)) := by
    have h1 := srsStepN_add f v (-(M : ℤ)) (M - 2 ^ r) (n + (2 ^ r - n)) x
    have h2 : (-(M : ℤ)) + ((M - 2 ^ r : ℕ) : ℤ) = -(2 ^ r : ℤ) := by
      rw [Int.ofNat_sub hM]
      push_cast
      ring
    rw [← hsplit] at h1
    rw [h1, h2, srsStepN_add]
  rw [hcocycle, hctrl i (-(2 ^ r : ℤ)) n hhit]

/-- Measurability of the event `Algo1HitsAt g b y · r` when `[MeasurableSingletonClass Y]` and
`Function.uncurry g` is measurable. -/
theorem measurableSet_algo1HitsAt [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (b : Fin q → Y) (y : Y) (r : ℕ) :
    MeasurableSet {v : ℤ → V | Algo1HitsAt g b y v r} := by
  have heq : {v : ℤ → V | Algo1HitsAt g b y v r} =
      ⋃ n ∈ Finset.range (2 ^ r + 1), ⋃ i : Fin q,
        {v : ℤ → V | srsStepN g v (-(2 ^ r : ℤ)) n y = b i} := by
    ext v
    simp only [Set.mem_ofPred_eq, algo1HitsAt_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun n _ ↦ MeasurableSet.iUnion fun i ↦
    (measurableSet_singleton (b i)).preimage (measurable_srsStepN hg (-(2 ^ r : ℤ)) n y)

/-- Measurability of the termination event `Algo1Terminates g b y` under
`[MeasurableSingletonClass Y]` and joint measurability of `g`. -/
theorem measurableSet_algo1Terminates [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (b : Fin q → Y) (y : Y) :
    MeasurableSet {v : ℤ → V | Algo1Terminates g b y v} := by
  have heq : {v : ℤ → V | Algo1Terminates g b y v} = ⋃ r : ℕ, {v | Algo1HitsAt g b y v r} := by
    ext v; simp [Algo1Terminates]
  rw [heq]
  exact MeasurableSet.iUnion fun r ↦ measurableSet_algo1HitsAt hg b y r

/-- Measurability of `algo1StopIter` when `[MeasurableSingletonClass Y]` and `g` is jointly
measurable. -/
theorem measurable_algo1StopIter [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (b : Fin q → Y) (y : Y) :
    Measurable (algo1StopIter g b y) := by
  refine measurable_to_countable' fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0
    have heq : algo1StopIter g b y ⁻¹' {0} =
        {v | ¬ Algo1Terminates g b y v} ∪ {v | Algo1HitsAt g b y v 0} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      by_cases ht : Algo1Terminates g b y v
      · simp only [ht, not_true_eq_false, false_or]
        exact ⟨fun h0 ↦ h0 ▸ algo1HitsAt_stopIter ht,
          fun h0 ↦ Nat.eq_zero_of_le_zero (algo1StopIter_le_of_hitsAt h0)⟩
      · rw [algo1StopIter_of_not_terminates ht]
        simp only [true_iff]
        exact Or.inl ht
    rw [heq]
    exact (measurableSet_algo1Terminates hg b y).compl.union (measurableSet_algo1HitsAt hg b y 0)
  · have heq : algo1StopIter g b y ⁻¹' {r} =
        {v | Algo1HitsAt g b y v r} ∩
          ⋂ m : Fin r, {v | Algo1HitsAt g b y v m.1}ᶜ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hv
        have ht : Algo1Terminates g b y v := by
          by_contra hnt
          rw [algo1StopIter_of_not_terminates hnt] at hv
          exact hr0 hv.symm
        refine ⟨hv ▸ algo1HitsAt_stopIter ht, fun m hhit ↦ ?_⟩
        exact not_algo1HitsAt_lt_stopIter ht (hv ▸ m.2) hhit
      · rintro ⟨hr, hm⟩
        have ht : Algo1Terminates g b y v := ⟨r, hr⟩
        refine le_antisymm (algo1StopIter_le_of_hitsAt hr) ?_
        by_contra hlt
        push Not at hlt
        exact hm ⟨algo1StopIter g b y v, hlt⟩ (algo1HitsAt_stopIter ht)
    rw [heq]
    exact (measurableSet_algo1HitsAt hg b y r).inter
      (MeasurableSet.iInter fun m ↦ (measurableSet_algo1HitsAt hg b y m.1).compl)

private lemma measurable_srsStepN_lt_zero {Z : Type*} [MeasurableSpace Z]
    [mV : MeasurableSpace V] {h : Z → V → Z} (hh : Measurable (Function.uncurry h))
    {k : ℤ} {m : ℕ} (hkm : k + m ≤ 0) (z : Z) :
    @Measurable (ℤ → V) Z
      (⨆ i ∈ ({j : ℤ | j < 0} : Set ℤ), MeasurableSpace.comap (fun v ↦ v i) mV) _
      (fun v ↦ srsStepN h v k m z) := by
  refine (measurable_srsStepN_le hh k m z).mono ?_ le_rfl
  refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
  simp only [Set.mem_ofPred_eq] at hj
  exact le_iSup₂_of_le j (lt_of_lt_of_le hj hkm) le_rfl

/-- Measurability of `algo1Output` with respect to the σ-algebra generated by input coordinates
strictly before `0` (`j < 0`), when `Y` has measurable singletons and `f`, `g` are jointly
measurable. -/
theorem measurable_algo1Output_lt_zero [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [mV : MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) :
    @Measurable (ℤ → V) X
      (⨆ i ∈ ({j : ℤ | j < 0} : Set ℤ), MeasurableSpace.comap (fun v ↦ v i) mV) _
      (algo1Output f g a b y x₀) := by
  classical
  let mPast : MeasurableSpace (ℤ → V) :=
    ⨆ i ∈ ({j : ℤ | j < 0} : Set ℤ), MeasurableSpace.comap (fun v ↦ v i) mV
  have hlt0_hits : ∀ r : ℕ, @MeasurableSet (ℤ → V) mPast {v | Algo1HitsAt g b y v r} := by
    intro r
    have heq : {v : ℤ → V | Algo1HitsAt g b y v r} =
        ⋃ n ∈ Finset.range (2 ^ r + 1), ⋃ i : Fin q,
          {v : ℤ → V | srsStepN g v (-(2 ^ r : ℤ)) n y = b i} := by
      ext v
      simp only [Set.mem_ofPred_eq, algo1HitsAt_iff, Set.mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff, exists_prop]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun n hn ↦ MeasurableSet.iUnion fun i ↦ ?_
    have hkn : -(2 ^ r : ℤ) + (n : ℤ) ≤ 0 := by
      have hn' : (n : ℤ) ≤ 2 ^ r := by
        simpa using Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      linarith
    exact (measurableSet_singleton (b i)).preimage (measurable_srsStepN_lt_zero hg hkn y)
  have hlt0_term : @MeasurableSet (ℤ → V) mPast {v | Algo1Terminates g b y v} := by
    have heq : {v : ℤ → V | Algo1Terminates g b y v} = ⋃ r : ℕ, {v | Algo1HitsAt g b y v r} := by
      ext v; simp [Algo1Terminates]
    rw [heq]
    exact @MeasurableSet.iUnion _ _ mPast _ _ hlt0_hits
  have hlt0_stop : @Measurable (ℤ → V) ℕ mPast _ (algo1StopIter g b y) := by
    refine @measurable_to_countable' ℕ (ℤ → V) _ _ mPast _ fun r ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0
      have heq : algo1StopIter g b y ⁻¹' {0} =
          {v | ¬ Algo1Terminates g b y v} ∪ {v | Algo1HitsAt g b y v 0} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
        by_cases ht : Algo1Terminates g b y v
        · simp only [ht, not_true_eq_false, false_or]
          exact ⟨fun h0 ↦ h0 ▸ algo1HitsAt_stopIter ht,
            fun h0 ↦ Nat.eq_zero_of_le_zero (algo1StopIter_le_of_hitsAt h0)⟩
        · rw [algo1StopIter_of_not_terminates ht]
          simp only [true_iff]
          exact Or.inl ht
      rw [heq]
      exact hlt0_term.compl.union (hlt0_hits 0)
    · have heq : algo1StopIter g b y ⁻¹' {r} =
          {v | Algo1HitsAt g b y v r} ∩
            ⋂ m : Fin r, {v | Algo1HitsAt g b y v m.1}ᶜ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro hv
          have ht : Algo1Terminates g b y v := by
            by_contra hnt
            rw [algo1StopIter_of_not_terminates hnt] at hv
            exact hr0 hv.symm
          refine ⟨hv ▸ algo1HitsAt_stopIter ht, fun m hhit ↦ ?_⟩
          exact not_algo1HitsAt_lt_stopIter ht (hv ▸ m.2) hhit
        · rintro ⟨hr, hm⟩
          have ht : Algo1Terminates g b y v := ⟨r, hr⟩
          refine le_antisymm (algo1StopIter_le_of_hitsAt hr) ?_
          by_contra hlt
          push Not at hlt
          exact hm ⟨algo1StopIter g b y v, hlt⟩ (algo1HitsAt_stopIter ht)
      rw [heq]
      exact (hlt0_hits r).inter (MeasurableSet.iInter (m := mPast) fun m ↦ (hlt0_hits m.1).compl)
  intro s hs
  have hunion : algo1Output f g a b y x₀ ⁻¹' s =
      ({v | ¬ Algo1Terminates g b y v} ∩ if x₀ ∈ s then Set.univ else ∅) ∪
        ⋃ (r : ℕ) (n : Fin (2 ^ r + 1)) (i : Fin q),
          (({v | Algo1Terminates g b y v} ∩ algo1StopIter g b y ⁻¹' {r}) ∩
            ({v | ∀ m : Fin n.1, ∀ j : Fin q,
                srsStepN g v (-(2 ^ r : ℤ)) m.1 y ≠ b j} ∩
              {v | ∀ j : Fin i.1,
                srsStepN g v (-(2 ^ r : ℤ)) n.1 y ≠ b ⟨j.1, lt_trans j.2 i.2⟩} ∩
              {v | srsStepN g v (-(2 ^ r : ℤ)) n.1 y = b i}) ∩
            {v | srsStepN f v (-(2 ^ r : ℤ) + n.1) (2 ^ r - n.1) (a i) ∈ s}) := by
    ext v
    by_cases ht : Algo1Terminates g b y v
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ht,
        not_true_eq_false, false_and, Set.mem_iUnion, true_and, false_or]
      obtain ⟨r, n, hn_le, i, hr_eq, hhit, hm_min, hi_min, hout⟩ :=
        algo1Output_eq (f := f) (a := a) (x₀ := x₀) ht
      constructor
      · intro hv
        refine ⟨r, ⟨n, Nat.lt_succ_of_le hn_le⟩, i,
          ⟨hr_eq.symm, ⟨⟨fun m j ↦ hm_min m.1 m.2 j,
            fun j ↦ hi_min ⟨j.1, lt_trans j.2 i.2⟩ j.2⟩, hhit⟩⟩, ?_⟩
        simpa [hout] using hv
      · rintro ⟨r', n', i', ⟨hr', ⟨⟨hm_min', hi_min'⟩, hhit'⟩⟩, hs'⟩
        have hr_eq' : r' = r := hr'.symm.trans hr_eq.symm
        subst hr_eq'
        have hn_eq : n'.1 = n := by
          refine le_antisymm ?_ ?_
          · by_contra hgt
            push Not at hgt
            exact hm_min' ⟨n, hgt⟩ i hhit
          · by_contra hlt
            push Not at hlt
            exact hm_min n'.1 hlt i' hhit'
        have hi_eq : i' = i := by
          refine Fin.ext (le_antisymm ?_ ?_)
          · by_contra hgt
            push Not at hgt
            exact hi_min' ⟨i.1, hgt⟩ (by simpa [hn_eq] using hhit)
          · by_contra hlt
            push Not at hlt
            exact hi_min i' hlt (by simpa [hn_eq] using hhit')
        rw [hout, ← hn_eq, ← hi_eq]
        exact hs'
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ht,
        not_false_eq_true, true_and, Set.mem_iUnion, false_and, exists_false, or_false]
      rw [algo1Output_of_not_terminates ht]
      by_cases hx : x₀ ∈ s <;> simp [hx]
  rw [hunion]
  refine @MeasurableSet.union (ℤ → V) mPast _ _
    (hlt0_term.compl.inter (by split_ifs <;> simp)) ?_
  refine MeasurableSet.iUnion (m := mPast) fun r ↦
    MeasurableSet.iUnion (m := mPast) fun n ↦
    MeasurableSet.iUnion (m := mPast) fun i ↦ ?_
  have hn_le : n.1 ≤ 2 ^ r := Nat.lt_succ_iff.mp n.2
  have h1 : @MeasurableSet (ℤ → V) mPast
      ({v | Algo1Terminates g b y v} ∩ algo1StopIter g b y ⁻¹' {r}) :=
    hlt0_term.inter (hlt0_stop (measurableSet_singleton r))
  have hm1 : @MeasurableSet (ℤ → V) mPast
      {v : ℤ → V | ∀ m : Fin n.1, ∀ j : Fin q,
        srsStepN g v (-(2 ^ r : ℤ)) m.1 y ≠ b j} := by
    have heq :
        {v : ℤ → V | ∀ m : Fin n.1, ∀ j : Fin q,
          srsStepN g v (-(2 ^ r : ℤ)) m.1 y ≠ b j} =
          ⋂ (m : Fin n.1) (j : Fin q),
            {v | srsStepN g v (-(2 ^ r : ℤ)) m.1 y ≠ b j} := by
      ext v; simp
    rw [heq]
    refine MeasurableSet.iInter (m := mPast) fun m ↦
      MeasurableSet.iInter (m := mPast) fun j ↦ ?_
    have hkm : -(2 ^ r : ℤ) + (m.1 : ℤ) ≤ 0 := by
      have hmZ : (m.1 : ℤ) ≤ 2 ^ r := by
        simpa using Int.ofNat_le.mpr (m.2.le.trans hn_le)
      linarith
    exact (measurableSet_singleton (b j)).compl.preimage (measurable_srsStepN_lt_zero hg hkm y)
  have hm2 : @MeasurableSet (ℤ → V) mPast
      {v : ℤ → V | ∀ j : Fin i.1,
        srsStepN g v (-(2 ^ r : ℤ)) n.1 y ≠ b ⟨j.1, lt_trans j.2 i.2⟩} := by
    have heq :
        {v : ℤ → V | ∀ j : Fin i.1,
          srsStepN g v (-(2 ^ r : ℤ)) n.1 y ≠ b ⟨j.1, lt_trans j.2 i.2⟩} =
          ⋂ j : Fin i.1,
            {v | srsStepN g v (-(2 ^ r : ℤ)) n.1 y ≠ b ⟨j.1, lt_trans j.2 i.2⟩} := by
      ext v; simp
    rw [heq]
    refine MeasurableSet.iInter (m := mPast) fun j ↦ ?_
    have hkn : -(2 ^ r : ℤ) + (n.1 : ℤ) ≤ 0 := by
      have hnZ : (n.1 : ℤ) ≤ 2 ^ r := by simpa using Int.ofNat_le.mpr hn_le
      linarith
    exact (measurableSet_singleton (b ⟨j.1, lt_trans j.2 i.2⟩)).compl.preimage
      (measurable_srsStepN_lt_zero hg hkn y)
  have hm3 : @MeasurableSet (ℤ → V) mPast
      {v : ℤ → V | srsStepN g v (-(2 ^ r : ℤ)) n.1 y = b i} := by
    have hkn : -(2 ^ r : ℤ) + (n.1 : ℤ) ≤ 0 := by
      have hnZ : (n.1 : ℤ) ≤ 2 ^ r := by simpa using Int.ofNat_le.mpr hn_le
      linarith
    exact (measurableSet_singleton (b i)).preimage (measurable_srsStepN_lt_zero hg hkn y)
  have hm4 : @MeasurableSet (ℤ → V) mPast
      {v : ℤ → V | srsStepN f v (-(2 ^ r : ℤ) + n.1) (2 ^ r - n.1) (a i) ∈ s} := by
    have hkn : (-(2 ^ r : ℤ) + (n.1 : ℤ)) + ((2 ^ r - n.1 : ℕ) : ℤ) ≤ 0 := by
      rw [Int.ofNat_sub hn_le]
      push_cast
      linarith
    exact hs.preimage (measurable_srsStepN_lt_zero hf hkn (a i))
  exact (h1.inter ((hm1.inter hm2).inter hm3)).inter hm4

/-- Measurability of `algo1Output` when `Y` has measurable singletons and `f`, `g` are jointly
measurable. -/
theorem measurable_algo1Output [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) :
    Measurable (algo1Output f g a b y x₀) :=
  (measurable_algo1Output_lt_zero hf hg a b y x₀).mono
    (iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le) le_rfl

end ControlAndAlgo1

end Papers.arxiv_2202_09341
