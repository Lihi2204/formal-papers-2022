module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "A Stochastic Calculus Approach
   to the Oracle Separation of BQP and PH", toc-v018a017, DOI:
   https://doi.org/10.4086/toc.2022.v018a017. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import PaperLib.Computability.Circuit.FourierSpectrum
public import Papers.toc_v018a017.Defs
public import Papers.toc_v018a017.FourierReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical bounded-depth circuit bounds for the Forrelation Brownian distribution (Section 5)

This module formalizes Section 5 of Wu (*A Stochastic Calculus Approach to the Oracle Separation of
BQP and PH*, Theory of Computing 2022, `doi:10.4086/toc.2022.v018a017`):

* `Papers.«toc-v018a017».forrelationIndexEquiv`: canonical bijection
  `Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 * 2 ^ n)`.
* `Papers.«toc-v018a017».forrelationEpsilon`: time horizon `ε = (8 · ln(2 · 2^n))⁻¹`.
* `Papers.«toc-v018a017».thm_5_1_tal_recall`: recall of Tal's Theorem 37(3) (Theorem 5.1) from
  `PaperLib.Computability.Circuit.FourierSpectrum`.
* `Papers.«toc-v018a017».classical_ac0_continuous_advantage_le`: Equation (12), bounding
  `|E[f(B_τ)] - E[f(U)]|` for unbounded fan-in depth-`d`, size-`m` circuits.
* `Papers.«toc-v018a017».forrelationRoundedDist` and
  `Papers.«toc-v018a017».classical_ac0_rounded_advantage_le`: Equation (1), transferring the
  advantage bound to the discrete rounded distribution `D'` on `BitString (2 * 2 ^ n)`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory PaperLib PaperLib.Probability PaperLib.Computability
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators NNReal ENNReal Matrix Topology

namespace Papers.toc_v018a017

/-! ### Index bijection, time horizon `ε`, and Fourier invariance under coordinate reindexing -/

/-- Canonical bijection between the `2N = 2^n + 2^n` block coordinates of `forrelationCovMatrix n`
and `Fin (2 * 2 ^ n)` used by Boolean circuits and quantum query algorithms. -/
def forrelationIndexEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 * 2 ^ n) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Time horizon `ε = 1 / (8 · ln(2 · 2^n))` from Section 5 (before Equation (12)). -/
def forrelationEpsilon (n : ℕ) : ℝ≥0 :=
  ⟨(8 * Real.log (2 * (2 ^ n : ℝ)))⁻¹, by
    have hpow : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hlog : 0 ≤ Real.log (2 * (2 ^ n : ℝ)) := Real.log_nonneg (by linarith)
    positivity⟩

theorem forrelationEpsilon_coe (n : ℕ) :
    (forrelationEpsilon n : ℝ) = (8 * Real.log (2 * (2 ^ n : ℝ)))⁻¹ := by
  rfl

theorem forrelationEpsilon_pos (n : ℕ) : 0 < (forrelationEpsilon n : ℝ) := by
  rw [forrelationEpsilon_coe]
  have hpow : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hlog : 0 < Real.log (2 * (2 ^ n : ℝ)) := Real.log_pos (by linarith)
  positivity

theorem forrelationEpsilon_nnreal_pos (n : ℕ) : (0 : ℝ≥0) < forrelationEpsilon n :=
  NNReal.coe_pos.1 (forrelationEpsilon_pos n)

/-- Reindexing coordinates by an equivalence preserves the level-`k` Fourier `L₁` norm. -/
theorem fourierL1_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (g : (β → Bool) → ℝ) (k : ℕ) :
    fourierL1 (fun b : α → Bool ↦ g (b ∘ e.symm)) k = fourierL1 g k := by
  let eFun : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have heFun (b : α → Bool) : eFun b = b ∘ e.symm := rfl
  have hfc (S : Finset α) :
      fourierCoeff (fun b : α → Bool ↦ g (b ∘ e.symm)) S =
        fourierCoeff g (S.map e.toEmbedding) := by
    have hchi (b : α → Bool) :
        chi ℝ S b = chi ℝ (S.map e.toEmbedding) (eFun b) := by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_map]
      refine prod_congr rfl fun i _ ↦ ?_
      simp [heFun]
    simp only [fourierCoeff, expect_eq_sum_div_card]
    congr 1
    · refine Fintype.sum_equiv eFun _ _ fun b ↦ ?_
      rw [hchi b, heFun b]
    · exact congrArg Nat.cast (Fintype.card_congr eFun)
  rw [fourierL1_eq_sum, fourierL1_eq_sum]
  refine sum_bij (fun S _ ↦ S.map e.toEmbedding) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
    (fun T hT ↦ ?_) (fun S _ ↦ by rw [hfc S])
  · simp only [mem_filter, mem_univ, true_and, card_map] at hS ⊢
    exact hS
  · exact map_injective e.toEmbedding h
  · refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, card_map] at hT ⊢
      exact hT
    · ext j
      simp

/-- Measurability of the stopped process `stoppedValue B (cubeExitTime B T r)` for any continuous
filtered Brownian motion `B`. -/
theorem measurable_stoppedValue_cubeExitTime {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ} {P : Measure Ω}
    (hB : IsFilteredBrownian ℱ B K P) (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (T : ℝ≥0) (r : ℝ) :
    Measurable (stoppedValue B (cubeExitTime B T r)) := by
  have hprog : IsStronglyProgressive ℱ B :=
    (show StronglyAdapted ℱ B from fun t ↦
      (hB.adapted t).stronglyMeasurable).isStronglyProgressive_of_continuous hcont
  have hτ : IsStoppingTime ℱ (cubeExitTime B T r) :=
    isStoppingTime_cubeExitTime hB.adapted hcont T r
  exact ((stronglyMeasurable_stoppedValue_of_le hprog hτ
    (cubeExitTime_le B T r)).mono (ℱ.le T)).measurable

/-! ### Rounded discrete distribution on `BitString (2 * 2 ^ n)` -/

/-- Discrete probability mass function `D'` on `BitString (2 * 2 ^ n)` obtained by randomized
coordinate-wise rounding of a `[-1, 1]^{2N}`-valued random vector `X` (Proposition 4.2 /
Section 2.1). -/
def forrelationRoundedDist {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))) (z : BitString (2 * 2 ^ n)) : ℝ :=
  roundedProb P X (z ∘ forrelationIndexEquiv n)

theorem forrelationRoundedDist_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))}
    (hcube : ∀ ω, X ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1)
    (z : BitString (2 * 2 ^ n)) :
    0 ≤ forrelationRoundedDist P X z :=
  roundedProb_nonneg hcube (z ∘ forrelationIndexEquiv n)

theorem sum_forrelationRoundedDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))} (hX : Measurable X)
    (hcube : ∀ ω, X ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1) :
    ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P X z = 1 := by
  let eFun : BitString (2 * 2 ^ n) ≃ ((Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) :=
    Equiv.arrowCongr (forrelationIndexEquiv n).symm (Equiv.refl Bool)
  have hsum : ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P X z =
      ∑ b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool, roundedProb P X b :=
    Fintype.sum_equiv eFun _ _ fun _ ↦ rfl
  rw [hsum, sum_roundedProb hX hcube]

theorem sum_forrelationRoundedDist_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))} (hX : Measurable X)
    (hcube : ∀ ω, X ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1)
    (g : BitString (2 * 2 ^ n) → ℝ) :
    ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P X z * g z =
      ∫ ω, multilinearEval (fun b ↦ g (b ∘ (forrelationIndexEquiv n).symm)) (X ω) ∂P := by
  let eFun : BitString (2 * 2 ^ n) ≃ ((Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) :=
    Equiv.arrowCongr (forrelationIndexEquiv n).symm (Equiv.refl Bool)
  have hrew : ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P X z * g z =
      ∑ b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool,
        roundedProb P X b * g (b ∘ (forrelationIndexEquiv n).symm) := by
    refine Fintype.sum_equiv eFun _ _ fun z ↦ ?_
    congr 1
    exact congrArg g (funext fun j ↦ by simp [eFun])
  rw [hrew, prop_4_2_rounded_expectation hX hcube]

/-! ### Theorem 5.1 (Tal's AC⁰ Fourier L₁ bound) -/

/-- **Theorem 5.1** (Tal 2017, Theorem 37(3); recalled from
`PaperLib.Computability.Circuit.FourierSpectrum`): for every depth `d ≥ 1`, there exists `C > 0`
such that every `f : BitString m → Bool` computed by an unbounded fan-in Boolean circuit of AND/OR
depth at most `d` and size `s ≥ 2` satisfies `L_{1, k}(f) ≤ 2 · (C · (ln s)^{d - 1})^k`. -/
theorem thm_5_1_tal_recall {d : ℕ} (hd1 : 1 ≤ d) :
    ∃ C > 0, ∀ {m : ℕ} {f : BitString m → Bool} {circ : Circuit Unbounded.signature m 1},
      circ.Computes Unbounded.interpretation (single f) →
      circ.depthWith Unbounded.andOrCost ≤ d → 2 ≤ circ.size → ∀ k : ℕ,
        fourierL1 (fun x ↦ signVal (f x)) k ≤
          2 * (C * (Real.log (circ.size : ℝ)) ^ (d - 1)) ^ k :=
  exists_const_fourierL1_signVal_le_of_circuit_andOrDepth hd1

/-! ### Equations (12) and (1): Classical AC⁰ distinguishing advantage bounds -/

/-- **Equation (12) (continuous Forrelation Brownian motion bound)**: for every `n : ℕ`, every
continuous filtered Forrelation Brownian motion `B` with covariance `forrelationCovMatrix n`,
stopping time `τ = cubeExitTime B (forrelationEpsilon n) (1 / 2)`, and every Boolean function
`f : BitString (2 * 2 ^ n) → Bool` computed by an unbounded fan-in circuit of AND/OR depth `d ≥ 1`
and size `m ≥ 2`,
`|E[f̃(B_τ)] - E[f(U)]| ≤ (2 · ln(2 · 2^n) · √(2^n))⁻¹ · (32 · (1536 · ln m)^{d - 1})²`. -/
theorem classical_ac0_continuous_advantage_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))}
    (hB : IsFilteredBrownian ℱ B (forrelationCovMatrix n) P)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hd1 : 1 ≤ d) {f : BitString (2 * 2 ^ n) → Bool}
    {circ : Circuit Unbounded.signature (2 * 2 ^ n) 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size) :
    |∫ ω, multilinearEval (fun b ↦ signVal (f (b ∘ (forrelationIndexEquiv n).symm)))
          (stoppedValue B (cubeExitTime B (forrelationEpsilon n) (1 / 2)) ω) ∂P -
        𝔼 z : BitString (2 * 2 ^ n), signVal (f z)| ≤
      (2 * Real.log (2 * (2 ^ n : ℝ)) * Real.sqrt (2 ^ n : ℝ))⁻¹ *
        (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2 := by
  let e := forrelationIndexEquiv n
  let eFun : ((Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool) ≃ BitString (2 * 2 ^ n) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  have hexp : 𝔼 b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool, signVal (f (b ∘ e.symm)) =
      𝔼 z : BitString (2 * 2 ^ n), signVal (f z) := by
    simp only [expect_eq_sum_div_card]
    congr 1
    · exact Fintype.sum_equiv eFun _ _ fun _ ↦ rfl
    · exact congrArg Nat.cast (Fintype.card_congr eFun)
  have hL (ρ : PartialAssignment (Fin (2 ^ n) ⊕ Fin (2 ^ n))) :
      fourierL1 (fun b ↦ signVal (f ((ρ.fill b) ∘ e.symm))) 2 ≤
        (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2 := by
    let ρ' : PartialAssignment (Fin (2 * 2 ^ n)) := fun j ↦ ρ (e.symm j)
    have hcomp : (fun b : (Fin (2 ^ n) ⊕ Fin (2 ^ n)) → Bool ↦
          signVal (f ((ρ.fill b) ∘ e.symm))) =
        fun b ↦ signVal (f (ρ'.fill (b ∘ e.symm))) := by
      funext b
      exact congrArg (fun x ↦ signVal (f x)) (funext fun j ↦ by simp [PartialAssignment.fill, ρ'])
    rw [hcomp, fourierL1_comp_equiv e (fun x ↦ signVal (f (ρ'.fill x))) 2]
    exact fourierL1_signVal_restrict_le_of_circuit_andOrDepth hd1 hC hd hm ρ' 2
  have hthm := thm_4_4_repaired (f := fun b ↦ signVal (f (b ∘ e.symm)))
    (L := (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2)
    hB hcont h0 (by positivity)
    (fun i j hij ↦ abs_forrelationCovMatrix_of_ne n hij) hL (forrelationEpsilon n)
  rw [hexp] at hthm
  refine hthm.trans_eq ?_
  congr 1
  rw [forrelationEpsilon_coe]
  have hpow : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hlog_pos : 0 < Real.log (2 * (2 ^ n : ℝ)) := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.2 (by positivity)
  field_simp [hlog_pos.ne', hsqrt_pos.ne']
  ring

/-- **Equation (1) (rounded discrete distribution bound for classical `AC⁰` circuits)**:
for the discrete distribution `D' = forrelationRoundedDist P (stoppedValue B τ)` on
`BitString (2 * 2 ^ n)`, every unbounded fan-in Boolean circuit of AND/OR depth `d ≥ 1` and size
`m ≥ 2` has distinguishing advantage at most
`(2 · ln(2 · 2^n) · √(2^n))⁻¹ · (32 · (1536 · ln m)^{d - 1})²`. -/
theorem classical_ac0_rounded_advantage_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))}
    (hB : IsFilteredBrownian ℱ B (forrelationCovMatrix n) P)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hd1 : 1 ≤ d) {f : BitString (2 * 2 ^ n) → Bool}
    {circ : Circuit Unbounded.signature (2 * 2 ^ n) 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size) :
    let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
    |∑ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * signVal (f z) -
        𝔼 z : BitString (2 * 2 ^ n), signVal (f z)| ≤
      (2 * Real.log (2 * (2 ^ n : ℝ)) * Real.sqrt (2 ^ n : ℝ))⁻¹ *
        (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
  have hmeas : Measurable (stoppedValue B τ) :=
    measurable_stoppedValue_cubeExitTime hB hcont (forrelationEpsilon n) (1 / 2)
  have hcube1 : ∀ ω, stoppedValue B τ ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1 := by
    intro ω
    rw [mem_closedCube_iff]
    intro i
    have hhalf := mem_closedCube_iff.1
      (stoppedValue_cubeExitTime_mem_closedCube (T := forrelationEpsilon n) hcont h0
        (by norm_num : (0 : ℝ) ≤ 1 / 2) ω) i
    linarith
  dsimp only
  rw [sum_forrelationRoundedDist_mul hmeas hcube1 (fun z ↦ signVal (f z))]
  exact classical_ac0_continuous_advantage_le hB hcont h0 hd1 hC hd hm

/-- Acceptance-probability (`0`/`1`-valued `bitVal`) version of Equation (1): the distinguishing
advantage in acceptance probability `|P_{D'}[f(z) = true] - P_U[f(z) = true]|` is half the
`±1`-valued bias. -/
theorem classical_ac0_rounded_prob_advantage_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))}
    (hB : IsFilteredBrownian ℱ B (forrelationCovMatrix n) P)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) (h0 : ∀ ω, B 0 ω = 0)
    (hd1 : 1 ≤ d) {f : BitString (2 * 2 ^ n) → Bool}
    {circ : Circuit Unbounded.signature (2 * 2 ^ n) 1}
    (hC : circ.Computes Unbounded.interpretation (single f))
    (hd : circ.depthWith Unbounded.andOrCost ≤ d) (hm : 2 ≤ circ.size) :
    let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
    |∑ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * bitVal ℝ (f z) -
        𝔼 z : BitString (2 * 2 ^ n), bitVal ℝ (f z)| ≤
      (1 / 2 : ℝ) * ((2 * Real.log (2 * (2 ^ n : ℝ)) * Real.sqrt (2 ^ n : ℝ))⁻¹ *
        (32 * (1536 * Real.log (circ.size : ℝ)) ^ (d - 1)) ^ 2) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let τ := cubeExitTime B (forrelationEpsilon n) (1 / 2)
  have hmeas : Measurable (stoppedValue B τ) :=
    measurable_stoppedValue_cubeExitTime hB hcont (forrelationEpsilon n) (1 / 2)
  have hcube1 : ∀ ω, stoppedValue B τ ω ∈ closedCube (Fin (2 ^ n) ⊕ Fin (2 ^ n)) 1 := by
    intro ω
    rw [mem_closedCube_iff]
    intro i
    have hhalf := mem_closedCube_iff.1
      (stoppedValue_cubeExitTime_mem_closedCube (T := forrelationEpsilon n) hcont h0
        (by norm_num : (0 : ℝ) ≤ 1 / 2) ω) i
    linarith
  have hsum1 : ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P (stoppedValue B τ) z = 1 :=
    sum_forrelationRoundedDist hmeas hcube1
  have hbit (z : BitString (2 * 2 ^ n)) : bitVal ℝ (f z) = (1 - signVal (f z)) / 2 := by
    linarith [signVal_eq_one_sub_two_mul_bitVal (f z)]
  have hdiff :
      ∑ z : BitString (2 * 2 ^ n), forrelationRoundedDist P (stoppedValue B τ) z * bitVal ℝ (f z) -
        𝔼 z : BitString (2 * 2 ^ n), bitVal ℝ (f z) =
      -(1 / 2 : ℝ) * (∑ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * signVal (f z) -
        𝔼 z : BitString (2 * 2 ^ n), signVal (f z)) := by
    simp_rw [hbit]
    have hD : ∑ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * ((1 - signVal (f z)) / 2) =
        (1 - ∑ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * signVal (f z)) / 2 := by
      have hterm : ∀ z : BitString (2 * 2 ^ n),
          forrelationRoundedDist P (stoppedValue B τ) z * ((1 - signVal (f z)) / 2) =
            (forrelationRoundedDist P (stoppedValue B τ) z -
              forrelationRoundedDist P (stoppedValue B τ) z * signVal (f z)) / 2 := fun z ↦ by ring
      simp_rw [hterm, ← sum_div, sum_sub_distrib, hsum1]
    have hU : 𝔼 z : BitString (2 * 2 ^ n), (1 - signVal (f z)) / 2 =
        (1 - 𝔼 z : BitString (2 * 2 ^ n), signVal (f z)) / 2 := by
      simp_rw [sub_div]
      rw [expect_sub_distrib, expect_const univ_nonempty, expect_div]
    rw [hD, hU]
    ring
  dsimp only
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left
    (classical_ac0_rounded_advantage_le hB hcont h0 hd1 hC hd hm) (by norm_num)

end Papers.toc_v018a017
