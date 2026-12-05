module

/- Source paper attribution (adapted work):
   Title: A Geometric(1/2) Distribution Associated with Record Breaking
   Authors: Daniel Q. Naiman, Fred Torcaso
   Source: https://arxiv.org/abs/2210.08426 (arXiv:2210.08426, 2022-10-15)
   Copyright: Copyright (c) 2022 Daniel Q. Naiman and Fred Torcaso
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied. -/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2210_08426.CellDecompositions
public import Papers.arxiv_2210_08426.ParetoRecords
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Probability.Quantile

/-!
# Probability Integral Transform, Uniform Reduction, and Record Asymptotics

This module formalizes the probabilistic reduction from arbitrary i.i.d. atomless real random
variables `X : ℕ → Ω → ℝ` to i.i.d. `Uniform(0, 1)` variables via the probability integral
transform `U_i = F(X_i)` where `F = cdf (P.map (X 0))`, together with the distribution, support,
mean, variance, and asymptotic concentration of the current Pareto record count `R_n` (Naiman and
Torcaso, *A Geometric(1/2) Distribution Associated with Record Breaking*, `arXiv:2210.08426`).

## Main declarations

- **Continuous distributions and almost-sure no-ties**:
  `Papers.«arxiv-2210.08426».continuous_cdf_iff_nullSingletonClass`,
  `Papers.«arxiv-2210.08426».nullSingletonClass_uniformMeasure_zero_one`,
  `Papers.«arxiv-2210.08426».ae_ne_of_indepFun_noAtoms`,
  `Papers.«arxiv-2210.08426».ae_forall_ne_of_iIndepFun_noAtoms`,
  `Papers.«arxiv-2210.08426».ae_injOn_Iic_of_iIndepFun_noAtoms`.
- **Probability integral transform and uniform reduction**:
  `Papers.«arxiv-2210.08426».hasLaw_cdf_map_uniformMeasure`,
  `Papers.«arxiv-2210.08426».iIndepFun_cdf_comp`,
  `Papers.«arxiv-2210.08426».hasLaw_prefix_cdf_comp_pi_uniformMeasure`,
  `Papers.«arxiv-2210.08426».ae_lt_iff_cdf_comp_lt`,
  `Papers.«arxiv-2210.08426».ae_paretoRecordCount_eq_uniform`,
  `Papers.«arxiv-2210.08426».ae_paretoBrokenCount_eq_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoRecordCount_eq_pi_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_pi_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_and_recordCount_le_eq_pi_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_and_recordCount_ge_eq_pi_uniform`,
  `Papers.«arxiv-2210.08426».probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one_eq_pi_uniform`
  and `probReal_paretoBrokenCount_eq_one_and_two_le_recordCount_eq_pi_uniform`.
- **Support of `R_n`**:
  `Papers.«arxiv-2210.08426».probReal_paretoRecordCount_mem_Icc_eq_one`,
  `Papers.«arxiv-2210.08426».probReal_paretoRecordCount_eq_pos`.
- **Distribution, moments, and asymptotics of `R_n`**:
  `Papers.«arxiv-2210.08426».identDistrib_paretoRecordCount_sum_recordIndicator`,
  `Papers.«arxiv-2210.08426».integral_paretoRecordCount`,
  `Papers.«arxiv-2210.08426».variance_paretoRecordCount`,
  `Papers.«arxiv-2210.08426».variance_paretoRecordCount_le`,
  `Papers.«arxiv-2210.08426».tendstoInMeasure_paretoRecordCount_div_log`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoRecordCount_le`,
  `Papers.«arxiv-2210.08426».tendsto_probReal_paretoBrokenCount_and_recordCount_le`.

## Source correspondence

- `Manuscript.tex`:
  - Abstract and Section 1 (lines 22-60): `continuous_cdf_iff_nullSingletonClass`,
    `probReal_paretoRecordCount_mem_Icc_eq_one`, `probReal_paretoRecordCount_eq_pos`,
    `identDistrib_paretoRecordCount_sum_recordIndicator`.
  - Some Preliminaries (line 82): `nullSingletonClass_uniformMeasure_zero_one`,
    `ae_ne_of_indepFun_noAtoms`, `ae_forall_ne_of_iIndepFun_noAtoms`,
    `ae_injOn_Iic_of_iIndepFun_noAtoms`, `hasLaw_cdf_map_uniformMeasure`, `iIndepFun_cdf_comp`,
    `hasLaw_prefix_cdf_comp_pi_uniformMeasure`, `ae_lt_iff_cdf_comp_lt`,
    `ae_paretoBrokenCount_eq_uniform`, `probReal_paretoBrokenCount_eq_pi_uniform`,
    `probReal_paretoBrokenCount_eq_and_recordCount_le_eq_pi_uniform`,
    `probReal_paretoBrokenCount_eq_and_recordCount_ge_eq_pi_uniform`,
    `probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one_eq_pi_uniform`,
    `probReal_paretoBrokenCount_eq_one_and_two_le_recordCount_eq_pi_uniform`.
  - Proof of Theorem (lines 168-174): `integral_paretoRecordCount`,
    `variance_paretoRecordCount`, `variance_paretoRecordCount_le`,
    `tendstoInMeasure_paretoRecordCount_div_log`, `tendsto_probReal_paretoRecordCount_le`,
    `tendsto_probReal_paretoBrokenCount_and_recordCount_le`.

## Formalization notes

- At lines 170-173 of `Manuscript.tex`, the preprint states
  `R_n / \log(n) \to 0` almost surely (citing Arnold et al.) and deduces
  `P[B_n = k, R_{n - 1} \le k] = o(1)`. In fact, since `R_n` has the law of the sum of
  independent Bernoulli(`1 / (j + 1)`) record indicators for `j = 0, ..., n`, its mean is
  `H_{n + 1}` and its variance is `∑_{j=0}^n (j + 1)^{-1} (1 - (j + 1)^{-1}) \le H_{n + 1}`,
  so `R_n / \log(n) \to 1` in probability (`tendstoInMeasure_paretoRecordCount_div_log`). This
  repaired asymptotic directly yields `P[R_{n - 1} \le k] \to 0`
  (`tendsto_probReal_paretoRecordCount_le`) and hence `P[B_n = k, R_{n - 1} \le k] \to 0`
  (`tendsto_probReal_paretoBrokenCount_and_recordCount_le`).
-/

public section

namespace Papers.arxiv_2210_08426

open Filter Finset Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Continuous Distributions and Almost-Sure No-Ties -/

section ContinuousAndNoTies

/-- A real probability measure has a continuous cumulative distribution function if and only if
every singleton has measure zero. -/
theorem continuous_cdf_iff_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (cdf μ) ↔ NullSingletonClass μ := by
  constructor
  · intro h
    exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp h.continuousAt⟩
  · intro _
    exact Measure.continuous_cdf_of_noAtoms μ

/-- The standard uniform distribution `Uniform(0, 1)` has no atoms. -/
scoped instance nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) where
  measure_singleton x := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For an i.i.d. atomless real sequence `X`, any two distinct coordinates `X i` and `X j` are
almost surely unequal. -/
theorem ae_ne_of_indepFun_noAtoms [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hf : AEMeasurable (fun ω ↦ (X i ω, X j ω)) P :=
    (hid i).aemeasurable_fst.prodMk (hid j).aemeasurable_fst
  have hset : {ω | ¬ X i ω ≠ X j ω} =
      (fun ω ↦ (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext ω
    simp
  rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hf hdiag,
    (hind.indepFun hij).map_prod_eq_prod_map_map (hid i).aemeasurable_fst
      (hid j).aemeasurable_fst,
    (hid i).map_eq, (hid j).map_eq, Measure.prod_apply hdiag]
  simp

/-- For an i.i.d. atomless real sequence `X`, almost surely all pairs of distinct indices have
distinct values. -/
theorem ae_forall_ne_of_iIndepFun_noAtoms [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · exact (ae_ne_of_indepFun_noAtoms hind hid hij).mono fun _ h _ ↦ h

/-- For an i.i.d. atomless real sequence `X`, almost surely `i ↦ X i ω` is injective on
`{0, ..., n}` for every `n : ℕ`. -/
theorem ae_injOn_Iic_of_iIndepFun_noAtoms [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    ∀ n : ℕ, ∀ᵐ ω ∂P, Set.InjOn (fun i ↦ X i ω) (Set.Iic n) := by
  intro n
  refine (ae_forall_ne_of_iIndepFun_noAtoms hind hid).mono fun ω hω i _ j _ heq ↦ ?_
  by_contra hij
  exact hω i j hij heq

end ContinuousAndNoTies

/-! ### 2. Probability Integral Transform and `Uniform(0, 1)` Reduction -/

section UniformReduction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma uniformMeasure_zero_one_eq_volume_Icc :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- **Probability integral transform**: for identically distributed atomless real variables
`X i`, each transformed variable `ω ↦ cdf (P.map (X 0)) (X i ω)` has law `Uniform(0, 1)`. -/
theorem hasLaw_cdf_map_uniformMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) [NullSingletonClass (P.map (X 0))] :
    ∀ i, HasLaw (fun ω ↦ cdf (P.map (X 0)) (X i ω))
      (TauCeti.Probability.uniformMeasure 0 1) P := by
  intro i
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  have hX : HasLaw (X i) (P.map (X 0)) P := ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
  have hcdf : HasLaw (cdf (P.map (X 0))) (TauCeti.Probability.uniformMeasure 0 1) (P.map (X 0)) :=
    { aemeasurable := (monotone_cdf (P.map (X 0))).measurable.aemeasurable
      map_eq := by
        rw [Measure.cdf_map_eq_volume_restrict (P.map (X 0)),
          ← uniformMeasure_zero_one_eq_volume_Icc] }
  exact hcdf.fun_comp hX

/-- Independence is preserved under composition with the common cumulative distribution
function `cdf (P.map (X 0))`. -/
theorem iIndepFun_cdf_comp {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) :
    iIndepFun (fun i ω ↦ cdf (P.map (X 0)) (X i ω)) P :=
  hind.comp (fun _ ↦ cdf (P.map (X 0))) fun _ ↦ (monotone_cdf _).measurable

/-- Any finite prefix `(U_0, ..., U_n)` of the probability integral transforms has the
`(n + 1)`-fold product `Uniform(0, 1)` law. -/
theorem hasLaw_prefix_cdf_comp_pi_uniformMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    HasLaw (fun ω (j : Fin (n + 1)) ↦ cdf (P.map (X 0)) (X j.1 ω))
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1) P := by
  have hindFin :
      iIndepFun (fun (j : Fin (n + 1)) ω ↦ cdf (P.map (X 0)) (X j.1 ω)) P :=
    (iIndepFun_cdf_comp hind).precomp Fin.val_injective
  exact hindFin.hasLaw_pi fun j ↦ hasLaw_cdf_map_uniformMeasure hid j.1

/-- For an i.i.d. real sequence `X`, almost surely the probability integral transform strictly
preserves all pairwise strict inequalities `X i ω < X j ω`. -/
theorem ae_lt_iff_cdf_comp_lt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ,
      X i ω < X j ω ↔ cdf (P.map (X 0)) (X i ω) < cdf (P.map (X 0)) (X j ω) := by
  let ν : Measure ℝ := P.map (X 0)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  have hpair : ∀ i j : ℕ, ∀ᵐ ω ∂P, ¬ (X i ω < X j ω ∧ cdf ν (X i ω) = cdf ν (X j ω)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact Filter.Eventually.of_forall fun _ h ↦ lt_irrefl _ h.1
    · let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2 ∧ cdf ν p.1 = cdf ν p.2}
      have hS : MeasurableSet S :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_eq_fun ((monotone_cdf ν).measurable.comp measurable_fst)
            ((monotone_cdf ν).measurable.comp measurable_snd))
      have hf : AEMeasurable (fun ω ↦ (X i ω, X j ω)) P :=
        (hid i).aemeasurable_fst.prodMk (hid j).aemeasurable_fst
      have hset : {ω | ¬ ¬ (X i ω < X j ω ∧ cdf ν (X i ω) = cdf ν (X j ω))} =
          (fun ω ↦ (X i ω, X j ω)) ⁻¹' S := by
        ext ω
        simp [S]
      rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hf hS,
        (hind.indepFun hij).map_prod_eq_prod_map_map (hid i).aemeasurable_fst
          (hid j).aemeasurable_fst,
        (hid i).map_eq, (hid j).map_eq, Measure.prod_apply hS]
      have hslice : ∀ y : ℝ, (P.map (X 0)) (Prod.mk y ⁻¹' S) = 0 := fun y ↦ by
        simpa [S, Set.preimage] using Measure.measure_plateau_eq_zero (ν := P.map (X 0)) (y := y)
      simp_rw [hslice]
      simp
  refine (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair i j).mono fun ω hω i j ↦ ?_
  constructor
  · intro hij
    have hle : cdf ν (X i ω) ≤ cdf ν (X j ω) := monotone_cdf ν hij.le
    refine lt_of_le_of_ne hle fun heq ↦ hω i j ⟨hij, heq⟩
  · intro hlt
    by_contra hnot
    exact not_lt_of_ge (monotone_cdf ν (not_lt.mp hnot)) hlt

/-- Almost surely, the current record count of `X` at time `n` equals that of its probability
integral transform. -/
theorem ae_paretoRecordCount_eq_uniform [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    ∀ᵐ ω ∂P, paretoRecordCount (fun i ↦ X i ω) n =
      paretoRecordCount (fun i ↦ cdf (P.map (X 0)) (X i ω)) n :=
  (ae_lt_iff_cdf_comp_lt hind hid).mono fun _ hω ↦
    paretoRecordCount_eq_of_lt_iff fun i _ j _ ↦ hω i j

/-- Almost surely, the broken record count of `X` at time `n` equals that of its probability
integral transform. -/
theorem ae_paretoBrokenCount_eq_uniform [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    ∀ᵐ ω ∂P, paretoBrokenCount (fun i ↦ X i ω) n =
      paretoBrokenCount (fun i ↦ cdf (P.map (X 0)) (X i ω)) n :=
  (ae_lt_iff_cdf_comp_lt hind hid).mono fun _ hω ↦
    paretoBrokenCount_eq_of_lt_iff fun i _ j _ ↦ hω i j

private lemma ae_paretoCounts_eq_prefix_uniform [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    ∀ᵐ ω ∂P,
      paretoBrokenCount (fun i ↦ X i ω) n =
        paretoBrokenCount
          (fun i ↦ if i ≤ n then cdf (P.map (X 0)) (X i ω) else 0) n ∧
      paretoRecordCount (fun i ↦ X i ω) (n - 1) =
        paretoRecordCount
          (fun i ↦ if i ≤ n then cdf (P.map (X 0)) (X i ω) else 0) (n - 1) ∧
      paretoRecordCount (fun i ↦ X i ω) n =
        paretoRecordCount
          (fun i ↦ if i ≤ n then cdf (P.map (X 0)) (X i ω) else 0) n := by
  refine (ae_lt_iff_cdf_comp_lt hind hid).mono fun ω hω ↦ ?_
  have hprefix : ∀ i ≤ n, ∀ j ≤ n,
      X i ω < X j ω ↔
        (if i ≤ n then cdf (P.map (X 0)) (X i ω) else 0) <
          (if j ≤ n then cdf (P.map (X 0)) (X j ω) else 0) := by
    intro i hi j hj
    simp only [hi, hj]
    exact hω i j
  refine ⟨paretoBrokenCount_eq_of_lt_iff hprefix, ?_, paretoRecordCount_eq_of_lt_iff hprefix⟩
  exact paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦
    hprefix i (le_trans hi (Nat.sub_le n 1)) j (le_trans hj (Nat.sub_le n 1))

/-- **WLOG `Uniform(0, 1)` reduction for joint `(B_n, R_{n - 1})` events**: for any set
`S : Set (ℕ × ℕ)`, the probability `P[(B_n, R_{n - 1}) ∈ S]` for i.i.d. atomless variables `X`
equals the corresponding probability under the `(n + 1)`-fold product `Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) (S : Set (ℕ × ℕ)) :
    P.real {ω | (paretoBrokenCount (fun i ↦ X i ω) n,
        paretoRecordCount (fun i ↦ X i ω) (n - 1)) ∈ S} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          (paretoBrokenCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n,
           paretoRecordCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1)) ∈ S} := by
  let U : Ω → Fin (n + 1) → ℝ := fun ω j ↦ cdf (P.map (X 0)) (X j.1 ω)
  let φ : (Fin (n + 1) → ℝ) → ℕ × ℕ := fun v ↦
    (paretoBrokenCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n,
     paretoRecordCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1))
  have hφ : Measurable φ :=
    (measurable_paretoBrokenCount n n).prodMk (measurable_paretoRecordCount n (n - 1))
  have hset_meas : MeasurableSet {v : Fin (n + 1) → ℝ | φ v ∈ S} :=
    (MeasurableSet.of_discrete (s := S)).preimage hφ
  have hae_eq :
      {ω | (paretoBrokenCount (fun i ↦ X i ω) n,
          paretoRecordCount (fun i ↦ X i ω) (n - 1)) ∈ S} =ᵐ[P]
        {ω | φ (U ω) ∈ S} := by
    refine (ae_paretoCounts_eq_prefix_uniform hind hid n).mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, φ, U, dite_eq_ite]
    rw [hω.1, hω.2.1]
  rw [measureReal_congr hae_eq]
  exact (hasLaw_prefix_cdf_comp_pi_uniformMeasure hind hid n).measureReal_eq hset_meas

/-- Reduction of `P.real {R_n = m}` to the `(n + 1)`-fold product `Uniform(0, 1)` measure. -/
theorem probReal_paretoRecordCount_eq_pi_uniform [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n m : ℕ) :
    P.real {ω | paretoRecordCount (fun i ↦ X i ω) n = m} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoRecordCount
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = m} := by
  let U : Ω → Fin (n + 1) → ℝ := fun ω j ↦ cdf (P.map (X 0)) (X j.1 ω)
  let φ : (Fin (n + 1) → ℝ) → ℕ := fun v ↦
    paretoRecordCount (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n
  have hset_meas : MeasurableSet {v : Fin (n + 1) → ℝ | φ v = m} :=
    (measurableSet_singleton m).preimage (measurable_paretoRecordCount n n)
  have hae_eq :
      {ω | paretoRecordCount (fun i ↦ X i ω) n = m} =ᵐ[P] {ω | φ (U ω) = m} := by
    refine (ae_paretoCounts_eq_prefix_uniform hind hid n).mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, φ, U, dite_eq_ite, hω.2.2]
  rw [measureReal_congr hae_eq]
  exact (hasLaw_prefix_cdf_comp_pi_uniformMeasure hind hid n).measureReal_eq hset_meas

/-- Reduction of `P.real {B_n = k}` to the `(n + 1)`-fold product `Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_eq_pi_uniform [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n k : ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoBrokenCount
            (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = k} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n {p : ℕ × ℕ | p.1 = k}

/-- Reduction of `P.real {B_n = k ∧ R_{n - 1} ≤ k}` to the `(n + 1)`-fold product
`Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_eq_and_recordCount_le_eq_pi_uniform [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n k : ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
        paretoRecordCount (fun i ↦ X i ω) (n - 1) ≤ k} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoBrokenCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = k ∧
            paretoRecordCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1) ≤ k} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n
    {p : ℕ × ℕ | p.1 = k ∧ p.2 ≤ k}

/-- Reduction of `P.real {B_n = k ∧ k + 1 ≤ R_{n - 1}}` to the `(n + 1)`-fold product
`Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_eq_and_recordCount_ge_eq_pi_uniform [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n k : ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
        k + 1 ≤ paretoRecordCount (fun i ↦ X i ω) (n - 1)} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoBrokenCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = k ∧
            k + 1 ≤ paretoRecordCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1)} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n
    {p : ℕ × ℕ | p.1 = k ∧ k + 1 ≤ p.2}

/-- Reduction of `P.real {B_n = 1 ∧ R_{n - 1} = 1}` to the `(n + 1)`-fold product
`Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one_eq_pi_uniform
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
        paretoRecordCount (fun i ↦ X i ω) (n - 1) = 1} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoBrokenCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = 1 ∧
            paretoRecordCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1) = 1} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n
    {p : ℕ × ℕ | p.1 = 1 ∧ p.2 = 1}

/-- Reduction of `P.real {B_n = 1 ∧ 2 ≤ R_{n - 1}}` to the `(n + 1)`-fold product
`Uniform(0, 1)` measure. -/
theorem probReal_paretoBrokenCount_eq_one_and_two_le_recordCount_eq_pi_uniform
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1 ∧
        2 ≤ paretoRecordCount (fun i ↦ X i ω) (n - 1)} =
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {v : Fin (n + 1) → ℝ |
          paretoBrokenCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = 1 ∧
            2 ≤ paretoRecordCount
              (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) (n - 1)} :=
  probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform hind hid n
    {p : ℕ × ℕ | p.1 = 1 ∧ 2 ≤ p.2}

end UniformReduction

/-! ### 3. Support of `R_n` -/

section Support

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For any real random sequence `X` on a probability space `P`, `1 ≤ R_n ≤ n + 1` holds with
probability `1`. -/
theorem probReal_paretoRecordCount_mem_Icc_eq_one [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    P.real {ω | 1 ≤ paretoRecordCount (fun i ↦ X i ω) n ∧
        paretoRecordCount (fun i ↦ X i ω) n ≤ n + 1} = 1 := by
  have huniv :
      {ω | 1 ≤ paretoRecordCount (fun i ↦ X i ω) n ∧
          paretoRecordCount (fun i ↦ X i ω) n ≤ n + 1} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨paretoRecordCount_pos _ n, paretoRecordCount_le _ n⟩
  rw [huniv, probReal_univ]

/-- Every integer `m` with `1 ≤ m ≤ n + 1` has strictly positive probability under `P` as a
value of `R_n` for an i.i.d. atomless real sequence `X`. -/
theorem probReal_paretoRecordCount_eq_pos [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    0 < P.real {ω | paretoRecordCount (fun i ↦ X i ω) n = m} := by
  classical
  rw [probReal_paretoRecordCount_eq_pi_uniform hind hid n m]
  obtain ⟨x, hx_inj, hx_cnt⟩ := exists_injOn_seq_paretoRecordCount_eq hm1 hmn
  let s : Finset ℕ := Finset.range (n + 1)
  have hs_ne : s.Nonempty := Finset.nonempty_range_add_one
  let lo : ℝ := s.inf' hs_ne x
  let hi : ℝ := s.sup' hs_ne x
  have hlohi : lo ≤ hi :=
    (s.inf'_le x (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans
      (s.le_sup' x (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  let span : ℝ := hi - lo + 2
  have hspan : 0 < span := by dsimp [span]; linarith
  let u : Fin (n + 1) → ℝ := fun i ↦ (x i.1 - lo + 1) / span
  have hu_mem : ∀ i : Fin (n + 1), u i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hi_mem : i.1 ∈ s := Finset.mem_range.mpr i.2
    have hlo : lo ≤ x i.1 := s.inf'_le x hi_mem
    have hhi : x i.1 ≤ hi := s.le_sup' x hi_mem
    refine ⟨div_pos (by linarith) hspan, (div_lt_one hspan).mpr ?_⟩
    dsimp [span]
    linarith
  have hu_inj : Function.Injective u := by
    intro i j hij
    have hxij : x i.1 = x j.1 := by
      have h1 : (x i.1 - lo + 1) / span = (x j.1 - lo + 1) / span := hij
      have h2 := congrArg (· * span) h1
      simp only [div_mul_cancel₀ _ hspan.ne'] at h2
      linarith
    exact Fin.ext (hx_inj (Set.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2))
      (Set.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)) hxij)
  have hu_lt_iff : ∀ i j : Fin (n + 1), x i.1 < x j.1 ↔ u i < u j := by
    intro i j
    dsimp [u]
    rw [div_lt_div_iff_of_pos_right hspan]
    constructor <;> intro h <;> linarith
  let gaps : Finset ℝ :=
    insert 1
      ((Finset.univ.image fun i : Fin (n + 1) ↦ min (u i) (1 - u i)) ∪
        Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) ↦
          if u p.1 = u p.2 then 1 else |u p.1 - u p.2| / 2)
  have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
  have hgaps_pos : ∀ g ∈ gaps, (0 : ℝ) < g := by
    intro g hg
    simp only [gaps, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with rfl | ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact zero_lt_one
    · exact lt_min (hu_mem i).1 (sub_pos.mpr (hu_mem i).2)
    · split_ifs with h
      · exact zero_lt_one
      · exact half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  let δ : ℝ := gaps.min' hgaps_ne / 2
  have hδ_pos : 0 < δ := half_pos (hgaps_pos _ (Finset.min'_mem gaps hgaps_ne))
  have hδ_bdry : ∀ i : Fin (n + 1), δ < min (u i) (1 - u i) := by
    intro i
    have hmem : min (u i) (1 - u i) ∈ gaps := by
      simp only [gaps, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inl ⟨i, rfl⟩)
    have hle : gaps.min' hgaps_ne ≤ min (u i) (1 - u i) := Finset.min'_le gaps _ hmem
    have hpos := hgaps_pos _ (Finset.min'_mem gaps hgaps_ne)
    dsimp [δ]
    linarith
  have hδ_sep : ∀ i j : Fin (n + 1), u i < u j → 2 * δ ≤ (u j - u i) / 2 := by
    intro i j hij
    have hmem : (if u i = u j then (1 : ℝ) else |u i - u j| / 2) ∈ gaps := by
      simp only [gaps, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨(i, j), rfl⟩)
    have hle := Finset.min'_le gaps _ hmem
    simp only [ne_of_lt hij, ↓reduceIte, abs_of_neg (sub_neg.mpr hij), neg_sub] at hle
    dsimp [δ]
    linarith
  let B : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (u i - δ) (u i + δ)
  have hB_sub : B ⊆ {v : Fin (n + 1) → ℝ |
      paretoRecordCount
        (fun i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0) n = m} := by
    intro v hv
    simp only [Set.mem_ofPred_eq]
    rw [← hx_cnt]
    refine (paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦ ?_).symm
    simp only [hi, hj, ↓reduceDIte]
    let i' : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let j' : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hvi : v i' ∈ Set.Ioo (u i' - δ) (u i' + δ) := hv i' (Set.mem_univ _)
    have hvj : v j' ∈ Set.Ioo (u j' - δ) (u j' + δ) := hv j' (Set.mem_univ _)
    rw [hu_lt_iff i' j']
    constructor
    · intro hij
      have hsep := hδ_sep i' j' hij
      linarith [hvi.2, hvj.1]
    · intro hvij
      rcases lt_trichotomy (u i') (u j') with hlt | heq | hgt
      · exact hlt
      · have hij' : i' = j' := hu_inj heq
        change v i' < v j' at hvij
        rw [hij'] at hvij
        exact (lt_irrefl _ hvij).elim
      · have hsep := hδ_sep j' i' hgt
        linarith [hvi.1, hvj.2, hvij]
  let ρ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1
  have hB_pos : 0 < ρ B := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hsub_Ioc : Set.Ioo (u i - δ) (u i + δ) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro y hy
      have hbi := hδ_bdry i
      have h1 : 0 < u i - δ := by linarith [lt_min_iff.mp hbi]
      have h2 : u i + δ < 1 := by linarith [lt_min_iff.mp hbi]
      exact ⟨lt_trans h1 hy.1, le_of_lt (lt_trans hy.2 h2)⟩
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_self_of_subset_left hsub_Ioc,
      Real.volume_Ioo]
    refine ne_of_gt ?_
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_pos]
    linarith [hδ_pos]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_real_pos : 0 < ρ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB_pos.ne' (measure_ne_top ρ B)
  exact lt_of_lt_of_le hB_real_pos (measureReal_mono hB_sub)

end Support

/-! ### 4. Law of `R_n`, Moments, and Asymptotic Concentration -/

section LawAndAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Distribution of `R_n`**: for an i.i.d. real sequence `X`, `paretoRecordCount (X · ω) n` is
identically distributed to `∑ j ∈ Finset.range (n + 1), recordIndicator (X · ω) j`. -/
theorem identDistrib_paretoRecordCount_sum_recordIndicator [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) :
    IdentDistrib (fun ω ↦ paretoRecordCount (fun i ↦ X i ω) n)
      (fun ω ↦ ∑ j ∈ Finset.range (n + 1), recordIndicator (fun m ↦ X m ω) j) P P := by
  let μ : Measure ℝ := P.map (X 0)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).mpr inferInstance
  let XPrefix : Ω → Fin (n + 1) → ℝ := fun ω j ↦ X j.1 ω
  have hpi : HasLaw XPrefix (Measure.pi fun _ : Fin (n + 1) ↦ μ) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦
      ⟨(hid j.1).aemeasurable_fst, (hid j.1).map_eq⟩
  let ext : (Fin (n + 1) → ℝ) → ℕ → ℝ :=
    fun v i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0
  let f : (Fin (n + 1) → ℝ) → ℕ := fun v ↦ paretoRecordCount (ext v) n
  let g : (Fin (n + 1) → ℝ) → ℕ :=
    fun v ↦ ∑ j ∈ Finset.range (n + 1), recordIndicator (ext v) j
  let revEquiv : Equiv.Perm (Fin (n + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let revFun : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v j ↦ v j.rev
  have hrev_fg : ∀ v : Fin (n + 1) → ℝ, f (revFun v) = g v := by
    intro v
    refine paretoRecordCount_eq_sum_recordIndicator_of_rev fun k hk ↦ ?_
    simp only [ext, revFun, hk, Nat.sub_le, ↓reduceDIte]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have hf_meas : Measurable f := measurable_paretoRecordCount n n
  have hrev_mp : MeasurePreserving revFun
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ μ) revEquiv using 1
    funext v j
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, revFun, revEquiv]
  have hg_meas : Measurable g := by
    have hgf : g = f ∘ revFun := funext fun v ↦ (hrev_fg v).symm
    rw [hgf]
    exact hf_meas.comp hrev_mp.measurable
  have hX_eq : (fun ω ↦ paretoRecordCount (fun i ↦ X i ω) n) = f ∘ XPrefix := by
    funext ω
    refine paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦ ?_
    simp [ext, XPrefix, hi, hj]
  have hsum_eq :
      (fun ω ↦ ∑ j ∈ Finset.range (n + 1), recordIndicator (fun m ↦ X m ω) j) =
        g ∘ XPrefix := by
    funext ω
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have his : IsStrictRecord (fun m ↦ X m ω) j ↔ IsStrictRecord (ext (XPrefix ω)) j :=
      isStrictRecord_congr_le fun m hm ↦ by
        simp [ext, XPrefix, le_trans hm hjn]
    by_cases hrec : IsStrictRecord (fun m ↦ X m ω) j
    · rw [(recordIndicator_eq_one_iff _ _).mpr hrec,
        (recordIndicator_eq_one_iff _ _).mpr (his.mp hrec)]
    · rw [(recordIndicator_eq_zero_iff _ _).mpr hrec,
        (recordIndicator_eq_zero_iff _ _).mpr (mt his.mpr hrec)]
  rw [hX_eq, hsum_eq]
  refine ⟨hf_meas.aemeasurable.comp_aemeasurable hpi.aemeasurable,
    hg_meas.aemeasurable.comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hpi.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hpi.aemeasurable,
    hpi.map_eq]
  have hgf : g = f ∘ revFun := funext fun v ↦ (hrev_fg v).symm
  rw [hgf, ← Measure.map_map hf_meas hrev_mp.measurable, hrev_mp.map_eq]

private lemma aemeasurable_recordIndicator_real {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (j : ℕ) :
    AEMeasurable (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) P := by
  let S : Set (Fin (j + 1) → ℝ) := {v | ∀ m : Fin j, v m.castSucc < v (Fin.last j)}
  have hS : MeasurableSet S := by
    have hSeq : S = ⋂ m : Fin j, {v : Fin (j + 1) → ℝ | v m.castSucc < v (Fin.last j)} := by
      ext v
      simp [S]
    rw [hSeq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_lt (measurable_pi_apply m.castSucc) (measurable_pi_apply (Fin.last j))
  have hfun : (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) =
      (S.indicator fun _ ↦ (1 : ℝ)) ∘ (fun ω (k : Fin (j + 1)) ↦ X k.1 ω) := by
    funext ω
    have hiff : IsStrictRecord (fun m ↦ X m ω) j ↔ (fun k : Fin (j + 1) ↦ X k.1 ω) ∈ S := by
      rw [isStrictRecord_iff]
      constructor
      · intro h m
        exact h m.1 m.2
      · intro h m hm
        exact h ⟨m, hm⟩
    by_cases hrec : IsStrictRecord (fun m ↦ X m ω) j
    · simp [(recordIndicator_eq_one_iff _ _).mpr hrec, hiff.mp hrec]
    · simp [(recordIndicator_eq_zero_iff _ _).mpr hrec, mt hiff.mpr hrec]
  rw [hfun]
  have hpi_meas : AEMeasurable (fun ω (k : Fin (j + 1)) ↦ X k.1 ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hid k.1).aemeasurable_fst
  exact (measurable_const.indicator hS).aemeasurable.comp_aemeasurable hpi_meas

private lemma memLp_two_recordIndicator_real [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (j : ℕ) :
    MemLp (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) 2 P := by
  refine MemLp.of_bound (aemeasurable_recordIndicator_real hid j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hrec : IsStrictRecord (fun m ↦ X m ω) j
  · simp [(recordIndicator_eq_one_iff _ _).mpr hrec]
  · simp [(recordIndicator_eq_zero_iff _ _).mpr hrec]

private lemma integral_recordIndicator_real [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (j : ℕ) :
    ∫ ω, (recordIndicator (fun m ↦ X m ω) j : ℝ) ∂P = ((j : ℝ) + 1)⁻¹ := by
  let S : Set (Fin (j + 1) → ℝ) := {v | ∀ m : Fin j, v m.castSucc < v (Fin.last j)}
  have hS : MeasurableSet S := by
    have hSeq : S = ⋂ m : Fin j, {v : Fin (j + 1) → ℝ | v m.castSucc < v (Fin.last j)} := by
      ext v
      simp [S]
    rw [hSeq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_lt (measurable_pi_apply m.castSucc) (measurable_pi_apply (Fin.last j))
  let XPrefix : Ω → Fin (j + 1) → ℝ := fun ω k ↦ X k.1 ω
  have hpi_meas : AEMeasurable XPrefix P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hid k.1).aemeasurable_fst
  have hfun : (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) =
      fun ω ↦ S.indicator 1 (XPrefix ω) := by
    funext ω
    have hiff : IsStrictRecord (fun m ↦ X m ω) j ↔ XPrefix ω ∈ S := by
      rw [isStrictRecord_iff]
      exact ⟨fun h m ↦ h m.1 m.2, fun h m hm ↦ h ⟨m, hm⟩⟩
    by_cases hrec : IsStrictRecord (fun m ↦ X m ω) j
    · simp [(recordIndicator_eq_one_iff _ _).mpr hrec, hiff.mp hrec]
    · simp [(recordIndicator_eq_zero_iff _ _).mpr hrec, mt hiff.mpr hrec]
  have hpre : XPrefix ⁻¹' S = {ω | IsStrictRecord (fun m ↦ X m ω) j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, isStrictRecord_iff, XPrefix]
    exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h m ↦ h m.1 m.2⟩
  rw [hfun, ← integral_map (f := S.indicator 1) hpi_meas
      (measurable_const.indicator hS).aestronglyMeasurable,
    integral_indicator_one hS, map_measureReal_apply_of_aemeasurable hpi_meas hS, hpre]
  exact probReal_isStrictRecord_of_iIndepFun_noAtoms hind hid j

private lemma variance_recordIndicator_real [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (j : ℕ) :
    variance (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) P =
      ((j : ℝ) + 1)⁻¹ * (1 - ((j : ℝ) + 1)⁻¹) := by
  have hmem := memLp_two_recordIndicator_real hid j
  rw [variance_eq_sub hmem]
  have hsq : (fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) ^ 2 =
      fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ) := by
    funext ω
    by_cases hrec : IsStrictRecord (fun m ↦ X m ω) j
    · simp [(recordIndicator_eq_one_iff _ _).mpr hrec]
    · simp [(recordIndicator_eq_zero_iff _ _).mpr hrec]
  rw [hsq, integral_recordIndicator_real hind hid j]
  ring

/-- **Expected value of `R_n`**: for an i.i.d. atomless real sequence `X`, the expected number of
current Pareto records at time `n` equals the `(n + 1)`-th harmonic number `H_{n + 1}`. -/
theorem integral_paretoRecordCount [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    ∫ ω, (paretoRecordCount (fun i ↦ X i ω) n : ℝ) ∂P = harmonic (n + 1) := by
  have hidR := (identDistrib_paretoRecordCount_sum_recordIndicator hind hid n).comp
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  have hid_eq : ∫ ω, (paretoRecordCount (fun i ↦ X i ω) n : ℝ) ∂P =
      ∫ ω, ∑ j ∈ Finset.range (n + 1), (recordIndicator (fun m ↦ X m ω) j : ℝ) ∂P := by
    simpa [Function.comp_def, Nat.cast_sum] using hidR.integral_eq
  rw [hid_eq, integral_finsetSum]
  · simp_rw [integral_recordIndicator_real hind hid]
    rw [harmonic]
    push_cast
    rfl
  · exact fun j _ ↦ (memLp_two_recordIndicator_real hid j).integrable one_le_two

/-- **Variance of `R_n`**: for an i.i.d. atomless real sequence `X`,
`Var(R_n) = ∑_{j=0}^n (j + 1)⁻¹ (1 - (j + 1)⁻¹)`. -/
theorem variance_paretoRecordCount [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    variance (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P =
      ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1)⁻¹ * (1 - ((j : ℝ) + 1)⁻¹) := by
  have hidR := (identDistrib_paretoRecordCount_sum_recordIndicator hind hid n).comp
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  have hsum_fn :
      (fun ω ↦ ∑ j ∈ Finset.range (n + 1), (recordIndicator (fun m ↦ X m ω) j : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ) := by
    ext ω
    simp
  have hvar_eq : variance (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P =
      variance (∑ j ∈ Finset.range (n + 1),
        fun ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) P := by
    rw [← hsum_fn]
    simpa [Function.comp_def, Nat.cast_sum] using hidR.variance_eq
  have hindInd :
      iIndepFun (fun j ω ↦ (recordIndicator (fun m ↦ X m ω) j : ℝ)) P :=
    (iIndepFun_recordIndicator_of_iIndepFun_noAtoms hind hid).comp
      (fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_from_top
  rw [hvar_eq, IndepFun.variance_sum]
  · exact Finset.sum_congr rfl fun j _ ↦ variance_recordIndicator_real hind hid j
  · exact fun j _ ↦ memLp_two_recordIndicator_real hid j
  · exact fun i _ j _ hij ↦ hindInd.indepFun hij

/-- **Upper bound on `Var(R_n)`**: `Var(R_n) ≤ H_{n + 1}`. -/
theorem variance_paretoRecordCount_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    variance (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P ≤ harmonic (n + 1) := by
  rw [variance_paretoRecordCount hind hid n, harmonic]
  push_cast
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hp0 : (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹ := by positivity
  have hp1 : 1 - ((j : ℝ) + 1)⁻¹ ≤ 1 := sub_le_self _ hp0
  simpa using mul_le_mul_of_nonneg_left hp1 hp0

private lemma aemeasurable_paretoRecordCount_real {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P := by
  let ext : (Fin (n + 1) → ℝ) → ℕ → ℝ :=
    fun v i ↦ if h : i ≤ n then v ⟨i, Nat.lt_succ_of_le h⟩ else 0
  let φ : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ (paretoRecordCount (ext v) n : ℝ)
  have hφ : Measurable φ :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_paretoRecordCount n n)
  have hfun : (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) =
      φ ∘ (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) := by
    funext ω
    dsimp [φ]
    congr 1
    exact paretoRecordCount_eq_of_lt_iff fun i hi j hj ↦ by simp [ext, hi, hj]
  rw [hfun]
  have hpi_meas : AEMeasurable (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hid j.1).aemeasurable_fst
  exact hφ.aemeasurable.comp_aemeasurable hpi_meas

private lemma memLp_two_paretoRecordCount_real [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    MemLp (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) 2 P := by
  refine MemLp.of_bound (aemeasurable_paretoRecordCount_real hid n).aestronglyMeasurable
    ((n : ℝ) + 1) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast paretoRecordCount_le _ n

private lemma tendsto_harmonic_succ_sub_log :
    Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 2))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hbase := Real.tendsto_harmonic_sub_log_add_one.comp (tendsto_add_atTop_nat 1)
    refine hbase.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) - Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hadd := h1.add h2
  simpa [sub_add_sub_cancel, add_zero] using hadd

/-- **Convergence in probability of `R_n / log n` to `1`**: for an i.i.d. atomless real sequence
`X`, `(paretoRecordCount (X · ω) n : ℝ) / Real.log n → 1` in `P`-measure as `n → ∞`. -/
theorem tendstoInMeasure_paretoRecordCount_div_log [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    TendstoInMeasure P
      (fun n ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n)
      atTop (fun _ ↦ (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have herr_tendsto :
      Tendsto (fun n : ℕ ↦ ((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n)
        atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_harmonic_succ_sub_log.mul hinv_log
  have hratio_tendsto : Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / Real.log n)
      atTop (𝓝 1) := by
    have h1 := herr_tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    field_simp [hlog_pos.ne']
    ring
  have hcheb_tendsto :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          ((harmonic (n + 1) : ℝ) / ((ε / 2) * Real.log n) ^ 2))
        atTop (𝓝 0) := by
    have hzero :
        Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / ((ε / 2) * Real.log n) ^ 2)
          atTop (𝓝 0) := by
      have hmul :
          Tendsto (fun n : ℕ ↦
              ((ε / 2) ^ 2)⁻¹ * (((harmonic (n + 1) : ℝ) / Real.log n) * (Real.log n)⁻¹))
            atTop (𝓝 (((ε / 2) ^ 2)⁻¹ * (1 * 0))) :=
        tendsto_const_nhds.mul (hratio_tendsto.mul hinv_log)
      simp only [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_
      ring
    simpa using ENNReal.tendsto_ofReal hzero
  have hev_log : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hev_err : ∀ᶠ n : ℕ in atTop,
      |((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n| ≤ ε / 2 :=
    ((by simpa using herr_tendsto.abs :
        Tendsto (fun n : ℕ ↦ |((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n|)
          atTop (𝓝 0)).eventually (eventually_le_nhds (half_pos hε)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_tendsto
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev_log, hev_err] with n hn2 hn_err
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hc_pos : 0 < (ε / 2) * Real.log n := mul_pos (half_pos hε) hlog_pos
  have hsub :
      {ω | ε ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1‖} ⊆
        {ω | (ε / 2) * Real.log n ≤
          |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) -
            P[fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)]|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq, integral_paretoRecordCount hind hid n]
    have hmean_div : |(harmonic (n + 1) : ℝ) - Real.log n| / Real.log n ≤ ε / 2 := by
      rwa [abs_div, abs_of_pos hlog_pos] at hn_err
    have htri :
        |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1| ≤
          |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)| / Real.log n +
            |(harmonic (n + 1) : ℝ) - Real.log n| / Real.log n := by
      have hrewrite :
          (paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1 =
            ((paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)) / Real.log n +
              ((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n := by
        field_simp [hlog_pos.ne']
        ring
      rw [hrewrite]
      calc
        |((paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)) / Real.log n +
            ((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n|
            ≤ |((paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)) /
                  Real.log n| +
                |((harmonic (n + 1) : ℝ) - Real.log n) / Real.log n| := abs_add_le _ _
        _ = |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)| / Real.log n +
              |(harmonic (n + 1) : ℝ) - Real.log n| / Real.log n := by
            rw [abs_div, abs_div, abs_of_pos hlog_pos]
    have hdiv_ge :
        ε / 2 ≤ |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) - (harmonic (n + 1) : ℝ)| /
          Real.log n := by linarith
    exact (le_div_iff₀ hlog_pos).mp hdiv_ge
  calc
    P {ω | ε ≤ ‖(paretoRecordCount (fun i ↦ X i ω) n : ℝ) / Real.log n - 1‖}
        ≤ P {ω | (ε / 2) * Real.log n ≤
            |(paretoRecordCount (fun i ↦ X i ω) n : ℝ) -
              P[fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)]|} :=
          measure_mono hsub
    _ ≤ ENNReal.ofReal
          (variance (fun ω ↦ (paretoRecordCount (fun i ↦ X i ω) n : ℝ)) P /
            ((ε / 2) * Real.log n) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_two_paretoRecordCount_real hid n) hc_pos
    _ ≤ ENNReal.ofReal ((harmonic (n + 1) : ℝ) / ((ε / 2) * Real.log n) ^ 2) :=
          ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (variance_paretoRecordCount_le hind hid n) (sq_nonneg _))

/-- For any fixed `k : ℕ`, `P[R_{n - 1} ≤ k] → 0` as `n → ∞`. -/
theorem tendsto_probReal_paretoRecordCount_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (k : ℕ) :
    Tendsto (fun n ↦ P.real {ω | paretoRecordCount (fun i ↦ X i ω) (n - 1) ≤ k})
      atTop (𝓝 0) := by
  have hshift :
      TendstoInMeasure P
        (fun n ω ↦ (paretoRecordCount (fun i ↦ X i ω) (n - 1) : ℝ) / Real.log (n - 1 : ℕ))
        atTop (fun _ ↦ (1 : ℝ)) :=
    (tendstoInMeasure_paretoRecordCount_div_log hind hid).comp (tendsto_sub_atTop_nat 1)
  have htail :
      Tendsto
        (fun n : ℕ ↦
          P.real {ω | (1 / 2 : ℝ) ≤
            ‖(paretoRecordCount (fun i ↦ X i ω) (n - 1) : ℝ) / Real.log (n - 1 : ℕ) - 1‖})
        atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp hshift) (1 / 2) (by norm_num)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
  have hk_div : Tendsto (fun n : ℕ ↦ (k : ℝ) / Real.log ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hev_ge : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  have hev_le : ∀ᶠ n : ℕ in atTop, (k : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
    hk_div.eventually (eventually_le_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_ge, hev_le] with n hn3 hnk
  have hlog_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := by
    refine Real.log_pos ?_
    have : 2 ≤ n - 1 := by omega
    exact_mod_cast this
  refine measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
  have hR_le : (paretoRecordCount (fun i ↦ X i ω) (n - 1) : ℝ) ≤ k := by exact_mod_cast hω
  have hdiv_le :
      (paretoRecordCount (fun i ↦ X i ω) (n - 1) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hR_le hlog_pos.le).trans hnk
  have hle_abs :
      (1 / 2 : ℝ) ≤
        1 - (paretoRecordCount (fun i ↦ X i ω) (n - 1) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) := by
    linarith
  exact (hle_abs.trans (le_abs_self _)).trans_eq (abs_sub_comm _ _)

/-- For any fixed `k : ℕ`, `P[B_n = k ∧ R_{n - 1} ≤ k] → 0` as `n → ∞`. -/
theorem tendsto_probReal_paretoBrokenCount_and_recordCount_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (k : ℕ) :
    Tendsto (fun n ↦
        P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = k ∧
          paretoRecordCount (fun i ↦ X i ω) (n - 1) ≤ k})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_probReal_paretoRecordCount_le hind hid k)
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  exact measureReal_mono fun ω hω ↦ hω.2

end LawAndAsymptotics

end Papers.arxiv_2210_08426
