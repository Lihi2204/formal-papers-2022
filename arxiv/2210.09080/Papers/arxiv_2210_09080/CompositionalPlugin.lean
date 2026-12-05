module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2210_09080.Defs
public import Papers.arxiv_2210_09080.HeterogeneityEstimators

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2210_09080.CumulantsMoments
import Papers.arxiv_2210_09080.MarkovProjections
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Compositional Concentration Plug-In Estimators and Frequency-Free Proxies

This module formalizes Section 4 (`hetero_estimator_performance/compositional_plugin.tex`) of
Chapter 6 of `arXiv:2210.09080v1` under standard Lean axioms: Dirichlet-Multinomial variance and
covariance overdispersion inversions, weighted convex combinations, division-by-zero-safe
frequency weights, thresholded `[0, ∞]` effective compositional concentration and finite-sample
plug-in estimators, working-model recovery (`ghNBDM`, `hNBDM`, `hPoDM`), strong and in-probability
consistency on general i.i.d. droplet samples (for both canonical frequency weights and arbitrary
convex weights `(cDiag, cOff)`), and frequency-free proxy identities.

## Main declarations

* `Papers.«arxiv-2210.09080».dirMult_variance_inversion`,
  `Papers.«arxiv-2210.09080».dirMult_covariance_inversion`,
  `Papers.«arxiv-2210.09080».compInvOverdispWeighted`,
  `Papers.«arxiv-2210.09080».compConc_hierarchical_dirichletMultinomial_inversion`: convex
  combinations of inverse-overdispersion terms and recovery on hierarchical Dirichlet-Multinomials.
* `Papers.«arxiv-2210.09080».compInvOverdispFreq`,
  `Papers.«arxiv-2210.09080».compConcFromInvOverdisp`,
  `Papers.«arxiv-2210.09080».continuous_compConcFromInvOverdisp`,
  `Papers.«arxiv-2210.09080».effectiveCompConcFinal`,
  `Papers.«arxiv-2210.09080».effectiveCompConcWeightedFinal`,
  `Papers.«arxiv-2210.09080».pluginCompConcFinal`,
  `Papers.«arxiv-2210.09080».pluginCompConcWeightedFinal`: frequency-weighted and general-weighted
  inverse-overdispersion, global `[0, ∞]` continuity, and thresholded effective / plug-in
  estimators.
* `Papers.«arxiv-2210.09080».effectiveCompConcFinal_ghNBDMMeasure`,
  `Papers.«arxiv-2210.09080».effectiveCompConcFinal_hNBDMMeasure`,
  `Papers.«arxiv-2210.09080».effectiveCompConcFinal_hPoDMMeasure`,
  `Papers.«arxiv-2210.09080».tendsto_ae_pluginCompConcFinal`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_toReal_pluginCompConcFinal`,
  `Papers.«arxiv-2210.09080».tendsto_ae_pluginCompConcWeightedFinal`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_toReal_pluginCompConcWeightedFinal`: parameter
  recovery and consistency without bounded-support restrictions.
* `Papers.«arxiv-2210.09080».proxyFreq`,
  `Papers.«arxiv-2210.09080».proxyFreq_hierarchical_dirichletMultinomial`,
  `Papers.«arxiv-2210.09080».freqFree_variance_inversion`,
  `Papers.«arxiv-2210.09080».freqFree_covariance_inversion`: frequency-free proxy inversions.

## Source correspondence

* `hetero_estimator_performance/compositional_plugin.tex:6–482` (`eq:DirMult_variance_review`
  through `eq:frequency_less_effective_covariance_overdispersion`).
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Function NNReal Topology

noncomputable section

/-! ### Compositional Concentration `ζ_C` and Frequency-Free Proxies -/

section CompositionalConcentration

/-- Exact per-strain variance inversion for `dirichletMultinomialMeasure` when `n ≥ 2` and
`0 < f s < 1` (`compositional_plugin.tex:20`, `eq:DirMult_variance_review`). -/
theorem dirMult_variance_inversion {ι : Type*} [Fintype ι] [Nonempty ι] {zetaC : ℝ}
    {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {n : ℕ} (hn : 2 ≤ n) {s : ι} (hfs1 : f s < 1) :
    (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((Var[fun k : ι → ℕ ↦ (k s : ℝ);
          dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] -
        (n : ℝ) * f s * (1 - f s)) / (f s * (1 - f s))) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfs0 : f s ≠ 0 := (hf_pos s).ne'
  have h1fs : 1 - f s ≠ 0 := (sub_pos.mpr hfs1).ne'
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [variance_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s]
  field_simp [hn0, hn1, hfs0, h1fs, hden]; ring

/-- Exact off-diagonal covariance inversion for `dirichletMultinomialMeasure` when `n ≥ 2` and
`s₁ ≠ s₂` (`compositional_plugin.tex:30`, `eq:DirMult_covariance_review`). -/
theorem dirMult_covariance_inversion {ι : Type*} [Fintype ι] [Nonempty ι] {zetaC : ℝ}
    {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {n : ℕ} (hn : 2 ≤ n) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((-cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
          dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] -
        (n : ℝ) * f s₁ * f s₂) / (f s₁ * f s₂)) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hf1 : f s₁ ≠ 0 := (hf_pos s₁).ne'
  have hf2 : f s₂ ≠ 0 := (hf_pos s₂).ne'
  have hden : 1 + zetaC * (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [covariance_eval_dirichletMultinomial_scaled_of_ne hzetaC hf_pos hf_sum n hs]
  field_simp [hn0, hn1, hf1, hf2, hden]; ring

/-- Weighted convex combination of variance and off-diagonal covariance inverse-overdispersion
terms at fixed total count `n` (`compositional_plugin.tex:55`,
`eq:cvxcoeff_DirMult_cconcentration`). -/
def compInvOverdispWeightedAt {ι : Type*} [Fintype ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    (f : ι → ℝ) (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) : ℝ :=
  have := Classical.decEq ι
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ((∑ s : ι, cDiag s * ((v s - (n : ℝ) * f s * (1 - f s)) / (f s * (1 - f s)))) +
      ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
        cOff s₁ s₂ * ((-cv s₁ s₂ - (n : ℝ) * f s₁ * f s₂) / (f s₁ * f s₂)))

theorem compInvOverdispWeightedAt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (f : ι → ℝ) (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) :
    compInvOverdispWeightedAt cDiag cOff f n v cv =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((∑ s : ι, cDiag s * ((v s - (n : ℝ) * f s * (1 - f s)) / (f s * (1 - f s)))) +
          ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
            cOff s₁ s₂ * ((-cv s₁ s₂ - (n : ℝ) * f s₁ * f s₂) / (f s₁ * f s₂))) := by
  dsimp only [compInvOverdispWeightedAt]
  congr 2; refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact Finset.filter_congr_decidable _ _ _

/-- Population count-averaged weighted inverse-overdispersion over `{k | 2 ≤ totalCount k}`
(`compositional_plugin.tex:85`, `eq:averaged_cvxcoeff_HDirMult_cconcentration`). -/
def compInvOverdispWeighted {ι : Type*} [Fintype ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    (f : ι → ℝ) (P : Measure (ι → ℕ)) : ℝ :=
  ∑' n : ℕ, if 2 ≤ n then
    (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
      compInvOverdispWeightedAt cDiag cOff f n
        (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
        (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
          P[|{k | totalCount k = n}]])
    else 0

theorem compInvOverdispWeighted_def {ι : Type*} [Fintype ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    (f : ι → ℝ) (P : Measure (ι → ℕ)) :
    compInvOverdispWeighted cDiag cOff f P =
      ∑' n : ℕ, if 2 ≤ n then
        (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
          compInvOverdispWeightedAt cDiag cOff f n
            (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
            (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
              P[|{k | totalCount k = n}]])
        else 0 := (rfl)

private lemma freq_lt_one_of_nontrivial {ι : Type*} [Fintype ι] [Nontrivial ι] {f : ι → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (s : ι) : f s < 1 := by
  classical
  obtain ⟨t, hts⟩ := exists_ne s
  have hle : f s + f t ≤ ∑ i, f i := by
    simpa [hts.symm] using Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({s, t} : Finset ι)) (fun i _ _ ↦ (hf_pos i).le)
  linarith [hf_pos t]

/-- Under `dirichletMultinomialMeasure` with `n ≥ 2` and `[Nontrivial ι]`, any weights summing to
`1` recover `1 / (1 + zetaC * S)` (`eq:cvxcoeff_DirMult_cconcentration`). -/
theorem compInvOverdispWeightedAt_dirichletMultinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {cDiag : ι → ℝ} {cOff : ι → ι → ℝ}
    (hc : (∑ s : ι, cDiag s) +
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂) = 1)
    {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i)
    (hf_sum : ∑ i, f i = 1) {n : ℕ} (hn : 2 ≤ n) :
    compInvOverdispWeightedAt cDiag cOff f n
      (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ);
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)])
      (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
        dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)]) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  rw [compInvOverdispWeightedAt_def, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hd (s : ι) : (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (cDiag s * ((Var[fun k : ι → ℕ ↦ (k s : ℝ);
          dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] -
        (n : ℝ) * f s * (1 - f s)) / (f s * (1 - f s)))) =
      cDiag s * (1 / (1 + zetaC * (Fintype.card ι : ℝ))) := by
    rw [← mul_assoc, mul_comm _ (cDiag s), mul_assoc,
      dirMult_variance_inversion hzetaC hf_pos hf_sum hn
        (freq_lt_one_of_nontrivial hf_pos hf_sum s)]
  have ho (s₁ : ι) : (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂ *
        ((-cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
            dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)] -
          (n : ℝ) * f s₁ * f s₂) / (f s₁ * f s₂))) =
      (∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂) *
        (1 / (1 + zetaC * (Fintype.card ι : ℝ))) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
    have hne : s₁ ≠ s₂ := (Finset.mem_filter.mp hs₂).2.symm
    rw [← mul_assoc, mul_comm _ (cOff s₁ s₂), mul_assoc,
      dirMult_covariance_inversion hzetaC hf_pos hf_sum hn hne]
  simp_rw [hd, ho, ← Finset.sum_mul, ← add_mul, hc, one_mul]

private lemma tsum_cond_two_le_eq_one {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ))
    [IsFiniteMeasure P] (hpos : P {k | 2 ≤ totalCount k} ≠ 0) :
    (∑' n : ℕ, if 2 ≤ n then
      (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} else 0) = 1 := by
  set Q := P[|{k | 2 ≤ totalCount k}]
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  have hunion : (Set.univ : Set (ι → ℕ)) = ⋃ n : ℕ, {k | totalCount k = n} := by ext k; simp
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({k : ι → ℕ | totalCount k = n} : Set (ι → ℕ))) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun k hm hn ↦ hmn (hm.symm.trans hn)
  have h1 : Q Set.univ = 1 := measure_univ
  rw [hunion, measure_iUnion hdisj (fun _ ↦ .of_discrete)] at h1
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top Q _)] at hreal
  rw [← hreal]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : 2 ≤ n
  · simp [hn, measureReal_def]
  · simp only [hn, ↓reduceIte]
    have h0 : {k : ι → ℕ | 2 ≤ totalCount k} ∩ {k | totalCount k = n} = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    simp [Q, cond_apply (.of_discrete), h0]

/-- Count-averaged weighted inverse-overdispersion equals `1 / (1 + zetaC * S)` on any
hierarchical Dirichlet-Multinomial mixture with `P {k | 2 ≤ totalCount k} ≠ 0`
(`eq:averaged_cvxcoeff_HDirMult_cconcentration`). -/
theorem compInvOverdispWeighted_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {cDiag : ι → ℝ} {cOff : ι → ι → ℝ}
    (hc : (∑ s : ι, cDiag s) +
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂) = 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    (hpos : hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
      {k | 2 ≤ totalCount k} ≠ 0) :
    compInvOverdispWeighted cDiag cOff f (hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  set P := hierarchicalCountMeasure μ
    (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_hierarchical_dirichletMultinomial hzetaC hf_pos
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i :=
    fun i ↦ mul_pos (mul_pos hzetaC hS) (hf_pos i)
  rw [compInvOverdispWeighted_def]
  have hterm (n : ℕ) : (if 2 ≤ n then
      (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
        compInvOverdispWeightedAt cDiag cOff f n
          (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
          (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
            P[|{k | totalCount k = n}]])
      else 0) =
      (if 2 ≤ n then (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} else 0) *
        (1 / (1 + zetaC * (Fintype.card ι : ℝ))) := by
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      by_cases hμn : μ {n} = 0
      · have hPn : P {k | totalCount k = n} = 0 := by
          have hmap := congrArg (fun ν : Measure ℕ ↦ ν {n})
            (map_totalCount_hierarchicalCountMeasure μ
              (fun m ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha m)
              (fun m ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos m))
          rw [Measure.map_apply (.of_discrete) (.of_discrete)] at hmap
          exact hmap.trans hμn
        have hQn : (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} = 0 := by
          simp [measureReal_def, cond_absolutelyContinuous hPn]
        rw [hQn, zero_mul, zero_mul]
      · rw [cond_hierarchicalCountMeasure_totalCount
            (fun m ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha m)
            (fun m ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos m) hμn,
          compInvOverdispWeightedAt_dirichletMultinomial hc hzetaC hf_pos hf_sum hn]
    · simp [hn]
  simp_rw [hterm, tsum_mul_right, tsum_cond_two_le_eq_one P hpos, one_mul]

/-- Exact recovery `((compInvOverdispWeighted ...)⁻¹ - 1) / S = zetaC`
(`eq:HDirMult_cconcentration`). -/
theorem compConc_hierarchical_dirichletMultinomial_inversion {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {cDiag : ι → ℝ} {cOff : ι → ι → ℝ}
    (hc : (∑ s : ι, cDiag s) +
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂) = 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    (hpos : hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
      {k | 2 ≤ totalCount k} ≠ 0) :
    ((compInvOverdispWeighted cDiag cOff f (hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n
        (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))))⁻¹ - 1) /
      (Fintype.card ι : ℝ) = zetaC := by
  have hS : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [compInvOverdispWeighted_hierarchical_dirichletMultinomial hc hzetaC hf_pos hf_sum hpos,
    one_div, inv_inv]
  field_simp [hS]; ring

/-- Canonical frequency weights `cDiag s = f s ^ 2` and `cOff s₁ s₂ = f s₁ * f s₂` sum to `1`
whenever `∑ s, f s = 1` (`compositional_plugin.tex:175`). -/
theorem freq_weights_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ}
    (hf_sum : ∑ s, f s = 1) :
    (∑ s : ι, f s ^ 2) +
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), f s₁ * f s₂) = 1 := by
  have hsq : (∑ s₁ : ι, ∑ s₂ : ι, f s₁ * f s₂) = 1 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hf_sum, one_mul]
  rw [← hsq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun s₂ ↦ f s₁ * f s₂) (Finset.mem_univ s₁), sq]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s₂; simp

/-- Totalized-division cancellation `x ^ 2 / (x * (1 - x)) = x / (1 - x)` for all `x : ℝ`,
avoiding `0 / 0` singularities when `x = 0`. -/
theorem sq_div_mul_one_sub_eq (x : ℝ) : x ^ 2 / (x * (1 - x)) = x / (1 - x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sq, mul_div_mul_left x (1 - x) hx]

/-- Division-by-zero-safe per-`n` frequency-weighted inverse-overdispersion
(`compositional_plugin.tex:180`, `eq:HDirMult_cconcentration_freq_weights`). -/
def compInvOverdispFreqAt {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℕ)
    (v : ι → ℝ) (cv : ι → ι → ℝ) : ℝ :=
  have := Classical.decEq ι
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ((∑ s : ι, (f s / (1 - f s)) * (v s - (n : ℝ) * f s * (1 - f s))) +
      ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
        (-cv s₁ s₂ - (n : ℝ) * f s₁ * f s₂))

theorem compInvOverdispFreqAt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (n : ℕ)
    (v : ι → ℝ) (cv : ι → ι → ℝ) :
    compInvOverdispFreqAt f n v cv =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((∑ s : ι, (f s / (1 - f s)) * (v s - (n : ℝ) * f s * (1 - f s))) +
          ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
            (-cv s₁ s₂ - (n : ℝ) * f s₁ * f s₂)) := by
  dsimp only [compInvOverdispFreqAt]
  congr 2; refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact Finset.filter_congr_decidable _ _ _

/-- When `∀ s, 0 < f s`, `compInvOverdispFreqAt` coincides with `compInvOverdispWeightedAt`
at the canonical frequency weights `(f s ^ 2, f s₁ * f s₂)`. -/
theorem compInvOverdispFreqAt_eq_weighted {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf_pos : ∀ s, 0 < f s) (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) :
    compInvOverdispFreqAt f n v cv =
      compInvOverdispWeightedAt (fun s ↦ f s ^ 2) (fun s₁ s₂ ↦ f s₁ * f s₂) f n v cv := by
  classical
  rw [compInvOverdispFreqAt_def, compInvOverdispWeightedAt_def]
  congr 2
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_div_left_comm, sq_div_mul_one_sub_eq, mul_comm]
  · refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [mul_div_cancel₀ _ (mul_pos (hf_pos s₁) (hf_pos s₂)).ne']

/-- Population count-averaged frequency-weighted inverse-overdispersion over `{N ≥ 2}`. -/
def compInvOverdispFreq {ι : Type*} [Fintype ι] (f : ι → ℝ) (P : Measure (ι → ℕ)) : ℝ :=
  ∑' n : ℕ, if 2 ≤ n then
    (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
      compInvOverdispFreqAt f n
        (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
        (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
          P[|{k | totalCount k = n}]])
    else 0

theorem compInvOverdispFreq_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (P : Measure (ι → ℕ)) :
    compInvOverdispFreq f P =
      ∑' n : ℕ, if 2 ≤ n then
        (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
          compInvOverdispFreqAt f n
            (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
            (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
              P[|{k | totalCount k = n}]])
        else 0 := (rfl)

/-- Thresholded `[0, ∞]` map sending inverse-overdispersion `θ ≤ 0` to `⊤`, `1 ≤ θ` to `0`, and
`0 < θ < 1` to `ENNReal.ofReal ((θ⁻¹ - 1) / S)`
(`eq:effective_compositional_concentration_official`,
`eq:general_cconcentration_plugin_official`). -/
def compConcFromInvOverdisp (S θ : ℝ) : ℝ≥0∞ :=
  if θ ≤ 0 then ⊤ else if 1 ≤ θ then 0 else ENNReal.ofReal ((θ⁻¹ - 1) / S)

theorem compConcFromInvOverdisp_def (S θ : ℝ) :
    compConcFromInvOverdisp S θ =
      if θ ≤ 0 then ⊤ else if 1 ≤ θ then 0 else ENNReal.ofReal ((θ⁻¹ - 1) / S) := (rfl)

/-- Global continuity of `compConcFromInvOverdisp S : ℝ → ℝ≥0∞` for `0 < S`. -/
theorem continuous_compConcFromInvOverdisp {S : ℝ} (hS : 0 < S) :
    Continuous (compConcFromInvOverdisp S) := by
  have hpos_eq (θ : ℝ) (hθ : 0 < θ) :
      compConcFromInvOverdisp S θ = ENNReal.ofReal ((θ⁻¹ - 1) / S) := by
    rw [compConcFromInvOverdisp_def, ite_eq_right_iff.mpr fun h ↦ absurd hθ (not_lt_of_ge h)]
    by_cases h1 : 1 ≤ θ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      exact (ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (inv_le_one_of_one_le₀ h1)) hS.le)).symm
    · exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
  have h1 : ContinuousOn (compConcFromInvOverdisp S) (Iic 0) := by
    refine (continuousOn_const (c := (⊤ : ℝ≥0∞))).congr fun θ (hθ : θ ≤ 0) ↦ ?_
    simp [compConcFromInvOverdisp_def, hθ]
  have h2 : ContinuousOn (compConcFromInvOverdisp S) (Ici 0) := by
    intro θ (hθ : 0 ≤ θ)
    rcases eq_or_lt_of_le hθ with rfl | hθ0
    · rw [ContinuousWithinAt, show compConcFromInvOverdisp S 0 = ⊤ by
          simp [compConcFromInvOverdisp_def],
        show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt, eq_comm],
        nhdsWithin_insert, tendsto_sup]
      refine ⟨(tendsto_pure_nhds _ _).trans_eq (by simp [compConcFromInvOverdisp_def]), ?_⟩
      have htop : Tendsto (fun x : ℝ ↦ ENNReal.ofReal ((x⁻¹ - 1) / S))
          (𝓝[>] 0) (𝓝 ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro y
        have hreal : Tendsto (fun x : ℝ ↦ (x⁻¹ - 1) / S) (𝓝[>] 0) atTop :=
          (tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds).atTop_div_const hS
        filter_upwards [hreal.eventually_gt_atTop (y : ℝ)] with x hx
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt y.coe_nonneg hx)).mpr hx
      refine htop.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hpos_eq x hx).symm
    · have hcont_f : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal ((x⁻¹ - 1) / S)) θ :=
        ENNReal.continuous_ofReal.continuousAt.comp
          ((((continuousAt_inv₀ hθ0.ne').sub continuousAt_const)).div_const S)
      refine (hcont_f.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hθ0] with x hx
      exact hpos_eq x hx
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- Thresholded effective compositional concentration `(ζ_{eff})_{final} ∈ [0, ∞]`
(`compositional_plugin.tex:330`, `eq:effective_compositional_concentration_official`). -/
def effectiveCompConcFinal {ι : Type*} [Fintype ι] (f : ι → ℝ) (P : Measure (ι → ℕ)) : ℝ≥0∞ :=
  compConcFromInvOverdisp (Fintype.card ι : ℝ) (compInvOverdispFreq f P)

theorem effectiveCompConcFinal_def {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (P : Measure (ι → ℕ)) :
    effectiveCompConcFinal f P =
      compConcFromInvOverdisp (Fintype.card ι : ℝ) (compInvOverdispFreq f P) := (rfl)

/-- Thresholded effective compositional concentration in `[0, ∞]` for arbitrary convex weights
`(cDiag, cOff)` (`compositional_plugin.tex:330, 408`). -/
def effectiveCompConcWeightedFinal {ι : Type*} [Fintype ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    (f : ι → ℝ) (P : Measure (ι → ℕ)) : ℝ≥0∞ :=
  compConcFromInvOverdisp (Fintype.card ι : ℝ) (compInvOverdispWeighted cDiag cOff f P)

theorem effectiveCompConcWeightedFinal_def {ι : Type*} [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (f : ι → ℝ) (P : Measure (ι → ℕ)) :
    effectiveCompConcWeightedFinal cDiag cOff f P =
      compConcFromInvOverdisp (Fintype.card ι : ℝ) (compInvOverdispWeighted cDiag cOff f P) := (rfl)

/-- Empirical conditional count weight
`|{d | totalCount (N₀ d) = n}| / |{d | totalCount (N₀ d) ≥ 2}|` on a finite droplet batch. -/
def empCondCountWeight {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun d ↦ totalCount (N₀ d) = n).card : ℝ) /
    ((Finset.univ.filter fun d ↦ 2 ≤ totalCount (N₀ d)).card : ℝ)

theorem empCondCountWeight_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (n : ℕ) :
    empCondCountWeight N₀ n =
      ((Finset.univ.filter fun d ↦ totalCount (N₀ d) = n).card : ℝ) /
        ((Finset.univ.filter fun d ↦ 2 ≤ totalCount (N₀ d)).card : ℝ) := (rfl)

/-- Untruncated plug-in inverse-overdispersion with general count weights `wCount` over all `n ≥ 2`
(covering both empirical count weights and known population count weights). -/
def pluginCompInvOverdispWith {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (wCount : ℕ → ℝ) (fHat : ι → ℝ) : ℝ :=
  ∑' n : ℕ, if 2 ≤ n then wCount n *
    compInvOverdispFreqAt fHat n
      (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
      (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
    else 0

theorem pluginCompInvOverdispWith_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (wCount : ℕ → ℝ) (fHat : ι → ℝ) :
    pluginCompInvOverdispWith N₀ wCount fHat =
      ∑' n : ℕ, if 2 ≤ n then wCount n *
        compInvOverdispFreqAt fHat n
          (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
          (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
        else 0 := (rfl)

/-- Finite-sample plug-in inverse-overdispersion using empirical conditional count weights on
`{N_d ≥ 2}` (`compositional_plugin.tex:263`, `eq:general_cconcentration_plugin`). -/
def pluginCompInvOverdisp {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (fHat : ι → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)), empCondCountWeight N₀ n *
    compInvOverdispFreqAt fHat n
      (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
      (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))

theorem pluginCompInvOverdisp_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (fHat : ι → ℝ) :
    pluginCompInvOverdisp N₀ fHat =
      ∑ n ∈ Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)), empCondCountWeight N₀ n *
        compInvOverdispFreqAt fHat n
          (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
          (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)) := (rfl)

private lemma empCondCountWeight_eq_zero_of_lt {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) {n : ℕ} (hgt : (Finset.univ.sup fun d ↦ totalCount (N₀ d)) < n) :
    empCondCountWeight N₀ n = 0 := by
  have hemp : (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun d _ ↦
      (lt_of_le_of_lt (Finset.le_sup (f := fun d ↦ totalCount (N₀ d)) (Finset.mem_univ d)) hgt).ne
  simp [empCondCountWeight_def, hemp]

/-- On any finite batch, the finite-support sum `pluginCompInvOverdisp` coincides with the
untruncated series `pluginCompInvOverdispWith N₀ (empCondCountWeight N₀) fHat`. -/
theorem pluginCompInvOverdisp_eq_pluginCompInvOverdispWith {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) :
    pluginCompInvOverdisp N₀ fHat = pluginCompInvOverdispWith N₀ (empCondCountWeight N₀) fHat := by
  rw [pluginCompInvOverdisp_def, pluginCompInvOverdispWith_def,
    tsum_eq_sum (s := Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)))]
  · exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1]
  · intro n hn; simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn2 | hgt
    · simp [Nat.not_le.mpr hn2]
    · simp [empCondCountWeight_eq_zero_of_lt N₀ hgt]

/-- Finite-sample plug-in inverse-overdispersion for arbitrary convex weights `(cDiag, cOff)` using
empirical conditional count weights on `{N_d ≥ 2}` (`compositional_plugin.tex:408`). -/
def pluginCompInvOverdispWeighted {δ ι : Type*} [Fintype δ] [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)), empCondCountWeight N₀ n *
    compInvOverdispWeightedAt cDiag cOff fHat n
      (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
      (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))

theorem pluginCompInvOverdispWeighted_def {δ ι : Type*} [Fintype δ] [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) :
    pluginCompInvOverdispWeighted cDiag cOff N₀ fHat =
      ∑ n ∈ Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)), empCondCountWeight N₀ n *
        compInvOverdispWeightedAt cDiag cOff fHat n
          (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
          (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)) := (rfl)

/-- Thresholded plug-in compositional concentration `(ζ̂_C)_{final} ∈ [0, ∞]` with custom count
weights `wCount` over all `n ≥ 2` (`eq:general_cconcentration_plugin_official`). -/
def pluginCompConcFinalWith {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (wCount : ℕ → ℝ) (fHat : ι → ℝ) : ℝ≥0∞ :=
  compConcFromInvOverdisp (Fintype.card ι : ℝ) (pluginCompInvOverdispWith N₀ wCount fHat)

theorem pluginCompConcFinalWith_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (wCount : ℕ → ℝ) (fHat : ι → ℝ) :
    pluginCompConcFinalWith N₀ wCount fHat =
      compConcFromInvOverdisp (Fintype.card ι : ℝ)
        (pluginCompInvOverdispWith N₀ wCount fHat) := (rfl)

/-- Thresholded finite-sample plug-in compositional concentration `(ζ̂_C)_{final} ∈ [0, ∞]`
using empirical conditional count weights on `{N_d ≥ 2}`
(`compositional_plugin.tex:245`, `eq:general_cconcentration_plugin_official`). -/
def pluginCompConcFinal {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (fHat : ι → ℝ) : ℝ≥0∞ :=
  compConcFromInvOverdisp (Fintype.card ι : ℝ) (pluginCompInvOverdisp N₀ fHat)

theorem pluginCompConcFinal_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (fHat : ι → ℝ) :
    pluginCompConcFinal N₀ fHat =
      compConcFromInvOverdisp (Fintype.card ι : ℝ) (pluginCompInvOverdisp N₀ fHat) := (rfl)

/-- Thresholded finite-sample plug-in compositional concentration in `[0, ∞]` for arbitrary convex
weights `(cDiag, cOff)` (`compositional_plugin.tex:245, 408`). -/
def pluginCompConcWeightedFinal {δ ι : Type*} [Fintype δ] [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) : ℝ≥0∞ :=
  compConcFromInvOverdisp (Fintype.card ι : ℝ) (pluginCompInvOverdispWeighted cDiag cOff N₀ fHat)

theorem pluginCompConcWeightedFinal_def {δ ι : Type*} [Fintype δ] [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) :
    pluginCompConcWeightedFinal cDiag cOff N₀ fHat =
      compConcFromInvOverdisp (Fintype.card ι : ℝ)
        (pluginCompInvOverdispWeighted cDiag cOff N₀ fHat) := (rfl)

/-- Exact parameter recovery `effectiveCompConcWeightedFinal cDiag cOff f P = ENNReal.ofReal zetaC`
for any convex weights summing to `1` on a hierarchical Dirichlet-Multinomial mixture
(`compositional_plugin.tex:408, 412`). -/
theorem effectiveCompConcWeightedFinal_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {cDiag : ι → ℝ} {cOff : ι → ι → ℝ}
    (hc : (∑ s : ι, cDiag s) +
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), cOff s₁ s₂) = 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    (hpos : hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
      {k | 2 ≤ totalCount k} ≠ 0) :
    effectiveCompConcWeightedFinal cDiag cOff f (hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))) =
      ENNReal.ofReal zetaC := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hθ := compInvOverdispWeighted_hierarchical_dirichletMultinomial hc hzetaC hf_pos hf_sum hpos
  have hθ0 : 0 < 1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by positivity
  have hθ1 : 1 / (1 + zetaC * (Fintype.card ι : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [mul_pos hzetaC hS])
  rw [effectiveCompConcWeightedFinal_def, hθ, compConcFromInvOverdisp_def,
    ite_eq_right_iff.mpr fun h ↦ absurd hθ0 (not_lt_of_ge h),
    ite_eq_right_iff.mpr fun h ↦ absurd hθ1 (not_lt_of_ge h), one_div, inv_inv]
  congr 1; field_simp [hS.ne']; ring

/-- Exact parameter recovery `effectiveCompConcFinal f P = ENNReal.ofReal zetaC` on any
hierarchical Dirichlet-Multinomial mixture with `P {k | 2 ≤ totalCount k} ≠ 0`
(`compositional_plugin.tex:412`). -/
theorem effectiveCompConcFinal_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι]
    [Nontrivial ι] {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    (hpos : hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
      {k | 2 ≤ totalCount k} ≠ 0) :
    effectiveCompConcFinal f (hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))) =
      ENNReal.ofReal zetaC := by
  classical
  set P := hierarchicalCountMeasure μ
    (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hθ : compInvOverdispFreq f P = 1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
    rw [compInvOverdispFreq_def]
    simp_rw [compInvOverdispFreqAt_eq_weighted hf_pos]
    rw [← compInvOverdispWeighted_def]
    exact compInvOverdispWeighted_hierarchical_dirichletMultinomial
      (freq_weights_sum_eq_one hf_sum) hzetaC hf_pos hf_sum hpos
  have hθ0 : 0 < 1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by positivity
  have hθ1 : 1 / (1 + zetaC * (Fintype.card ι : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [mul_pos hzetaC hS])
  rw [effectiveCompConcFinal_def, hθ, compConcFromInvOverdisp_def,
    ite_eq_right_iff.mpr fun h ↦ absurd hθ0 (not_lt_of_ge h),
    ite_eq_right_iff.mpr fun h ↦ absurd hθ1 (not_lt_of_ge h), one_div, inv_inv]
  congr 1; field_simp [hS.ne']; ring

/-- Exact recovery `effectiveCompConcFinal f (ghNBDMMeasure ...) = ENNReal.ofReal zetaC` for
`0 < zetaD`, `0 < zetaC`, `0 < lam`. -/
theorem effectiveCompConcFinal_ghNBDMMeasure {ι : Type*} [Fintype ι] [Nontrivial ι]
    {zetaD zetaC lam : ℝ} {f : ι → ℝ} (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC)
    (hlam : 0 < lam) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) :
    effectiveCompConcFinal f (ghNBDMMeasure zetaD zetaC lam f) = ENNReal.ofReal zetaC := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zetaD * (Fintype.card ι : ℝ) := mul_pos hzetaD hS
  let _ := isProbabilityMeasure_krinsmanNBMeasure hr hlam.le
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i :=
    fun i ↦ mul_pos (mul_pos hzetaC hS) (hf_pos i)
  have hpos2 : (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam).real {2} > 0 := by
    rw [krinsmanNBMeasure_real_singleton_risingFactorial hr hlam.le 2, risingFactorial_def]
    have hrf : 0 < ∏ k ∈ Finset.range 2, (zetaD * (Fintype.card ι : ℝ) + (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ add_pos_of_pos_of_nonneg hr k.cast_nonneg
    have hrpow1 : 0 < (zetaD * (Fintype.card ι : ℝ)) ^ (zetaD * (Fintype.card ι : ℝ)) :=
      Real.rpow_pos_of_pos hr _
    have hrpow2 : 0 < (zetaD * (Fintype.card ι : ℝ) + lam) ^
        (zetaD * (Fintype.card ι : ℝ) + (2 : ℕ)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hpos : ghNBDMMeasure zetaD zetaC lam f {k | 2 ≤ totalCount k} ≠ 0 := by
    rw [ghNBDMMeasure_def]
    have hmap := map_totalCount_hierarchicalCountMeasure
      (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam)
      (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
      (fun n ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos n)
    intro h0
    have hμ0 : krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam {n | 2 ≤ n} = 0 := by
      rw [← hmap, Measure.map_apply (.of_discrete) (.of_discrete)]; exact h0
    have h2 : krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam {2} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (le_refl 2)) hμ0
    simp [measureReal_def, h2] at hpos2
  rw [ghNBDMMeasure_def] at hpos ⊢
  exact effectiveCompConcFinal_hierarchical_dirichletMultinomial hzetaC hf_pos hf_sum hpos

/-- Exact recovery `effectiveCompConcFinal f (hNBDMMeasure ...) = ENNReal.ofReal zeta`. -/
theorem effectiveCompConcFinal_hNBDMMeasure {ι : Type*} [Fintype ι] [Nontrivial ι]
    {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta) (hlam : 0 < lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) :
    effectiveCompConcFinal f (hNBDMMeasure zeta lam f) = ENNReal.ofReal zeta := by
  rw [hNBDMMeasure_def]
  exact effectiveCompConcFinal_ghNBDMMeasure hzeta hzeta hlam hf_pos hf_sum

/-- Exact recovery `effectiveCompConcFinal f (hPoDMMeasure ...) = ENNReal.ofReal zetaC` for
`0 < zetaC` and `0 < lam`. -/
theorem effectiveCompConcFinal_hPoDMMeasure {ι : Type*} [Fintype ι] [Nontrivial ι]
    {zetaC : ℝ} {lam : ℝ≥0} {f : ι → ℝ} (hzetaC : 0 < zetaC) (hlam : 0 < lam)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) :
    effectiveCompConcFinal f (hPoDMMeasure zetaC lam f) = ENNReal.ofReal zetaC := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i :=
    fun i ↦ mul_pos (mul_pos hzetaC hS) (hf_pos i)
  have hpos : hPoDMMeasure zetaC lam f {k | 2 ≤ totalCount k} ≠ 0 := by
    rw [hPoDMMeasure_def]
    have hmap := map_totalCount_hierarchicalCountMeasure (poissonMeasure lam)
      (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
      (fun n ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos n)
    intro h0
    have hμ0 : poissonMeasure lam {n | 2 ≤ n} = 0 := by
      rw [← hmap, Measure.map_apply (.of_discrete) (.of_discrete)]; exact h0
    have h2 : poissonMeasure lam {2} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (le_refl 2)) hμ0
    exact (poissonMeasure_singleton_ne_zero_iff (r := lam) (n := 2)).mpr (.inl hlam.ne') h2
  rw [hPoDMMeasure_def] at hpos ⊢
  exact effectiveCompConcFinal_hierarchical_dirichletMultinomial hzetaC hf_pos hf_sum hpos

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_ae_condSampleCov_fiber {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    {n : ℕ} (hn : P {k | totalCount k = n} ≠ 0) (s₁ s₂ : ι) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦
      condSampleCov (fun j : Fin D ↦ (K j ω s₁ : ℝ)) (fun j : Fin D ↦ (K j ω s₂ : ℝ))
        (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n))
      atTop (𝓝 (cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
        P[|{k | totalCount k = n}]])) := by
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure P[|{k | totalCount k = n}] := cond_isProbabilityMeasure hn
  have hle_coord (s : ι) (k : ι → ℕ) (hk : totalCount k = n) :
      ‖(k s : ℝ)‖ ≤ (n : ℝ) := by
    rw [Real.norm_natCast]
    have hle : k s ≤ totalCount k := by
      rw [totalCount_def]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_univ s)
    exact_mod_cast hle.trans (le_of_eq hk)
  have hle_prod (k : ι → ℕ) (hk : totalCount k = n) :
      ‖(k s₁ : ℝ) * (k s₂ : ℝ)‖ ≤ (n : ℝ) * (n : ℝ) := by
    rw [norm_mul]; exact mul_le_mul (hle_coord s₁ k hk) (hle_coord s₂ k hk)
      (norm_nonneg _) (Nat.cast_nonneg n)
  have hm1 := tendsto_ae_condSampleMean_event (p := fun k ↦ totalCount k = n)
    hlaw hindep hident hn (hle_coord s₁)
  have hm2 := tendsto_ae_condSampleMean_event (p := fun k ↦ totalCount k = n)
    hlaw hindep hident hn (hle_coord s₂)
  have hm12 := tendsto_ae_condSampleMean_event (p := fun k ↦ totalCount k = n)
    hlaw hindep hident hn hle_prod
  have hmem (s : ι) : MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2 P[|{k | totalCount k = n}] :=
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (n : ℝ)
      ((ae_cond_mem (.of_discrete (s := {k : ι → ℕ | totalCount k = n}))).mono
        fun k hk ↦ hle_coord s k hk)
  filter_upwards [hm1, hm2, hm12] with ω h1 h2 h12
  simp_rw [condSampleCov_eq_sub]
  rw [covariance_eq_sub (hmem s₁) (hmem s₂)]
  simpa only [Pi.mul_apply] using h12.sub (h1.mul h2)

private def bilinearOverdispAt {ι : Type*} [Fintype ι] (α β : ι → ℝ) (γ η : ι → ι → ℝ)
    (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) : ℝ :=
  have := Classical.decEq ι
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ((∑ s : ι, α s * (v s - (n : ℝ) * β s)) +
      ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
        γ s₁ s₂ * (-cv s₁ s₂ - (n : ℝ) * η s₁ s₂))

private lemma bilinearOverdispAt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : ι → ℝ)
    (γ η : ι → ι → ℝ) (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) :
    bilinearOverdispAt α β γ η n v cv =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((∑ s : ι, α s * (v s - (n : ℝ) * β s)) +
          ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
            γ s₁ s₂ * (-cv s₁ s₂ - (n : ℝ) * η s₁ s₂)) := by
  dsimp only [bilinearOverdispAt]
  congr 2; refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact Finset.filter_congr_decidable _ _ _

private lemma compInvOverdispFreqAt_eq_bilinear {ι : Type*} [Fintype ι] (g : ι → ℝ) (n : ℕ)
    (v : ι → ℝ) (cv : ι → ι → ℝ) :
    compInvOverdispFreqAt g n v cv =
      bilinearOverdispAt (fun s ↦ g s / (1 - g s)) (fun s ↦ g s * (1 - g s))
        (fun _ _ ↦ 1) (fun s₁ s₂ ↦ g s₁ * g s₂) n v cv := by
  classical
  rw [compInvOverdispFreqAt_def, bilinearOverdispAt_def]
  simp only [one_mul, mul_assoc]

private lemma compInvOverdispWeightedAt_eq_bilinear {ι : Type*} [Fintype ι] (cDiag : ι → ℝ)
    (cOff : ι → ι → ℝ) (g : ι → ℝ) (n : ℕ) (v : ι → ℝ) (cv : ι → ι → ℝ) :
    compInvOverdispWeightedAt cDiag cOff g n v cv =
      bilinearOverdispAt (fun s ↦ cDiag s / (g s * (1 - g s))) (fun s ↦ g s * (1 - g s))
        (fun s₁ s₂ ↦ cOff s₁ s₂ / (g s₁ * g s₂)) (fun s₁ s₂ ↦ g s₁ * g s₂) n v cv := by
  classical
  rw [compInvOverdispWeightedAt_def, bilinearOverdispAt_def]
  congr 2
  · exact Finset.sum_congr rfl fun s _ ↦ by simp only [div_eq_mul_inv]; ring
  · exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by
      simp only [div_eq_mul_inv]; ring

private lemma pluginCompInvOverdispWeighted_eq_tsum {δ ι : Type*} [Fintype δ] [Fintype ι]
    (cDiag : ι → ℝ) (cOff : ι → ι → ℝ) (N₀ : δ → ι → ℕ) (fHat : ι → ℝ) :
    pluginCompInvOverdispWeighted cDiag cOff N₀ fHat =
      ∑' n : ℕ, if 2 ≤ n then empCondCountWeight N₀ n *
        compInvOverdispWeightedAt cDiag cOff fHat n
          (fun s ↦ condSampleVar (fun d ↦ (N₀ d s : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n))
          (fun s₁ s₂ ↦ condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
            (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)) else 0 := by
  rw [pluginCompInvOverdispWeighted_def,
    tsum_eq_sum (s := Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)))]
  · exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1]
  · intro n hn; simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn2 | hgt
    · simp [Nat.not_le.mpr hn2]
    · simp [empCondCountWeight_eq_zero_of_lt N₀ hgt]

private lemma empCondCountWeight_nonneg {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) (n : ℕ) : 0 ≤ empCondCountWeight N₀ n := by
  rw [empCondCountWeight_def]; positivity

private lemma summable_empCondCountWeight {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) :
    Summable (fun n : ℕ ↦ if 2 ≤ n then empCondCountWeight N₀ n else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc 2 (Finset.univ.sup fun d ↦ totalCount (N₀ d)))
    fun n hn ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn2 | hgt
  · simp [Nat.not_le.mpr hn2]
  · simp [empCondCountWeight_eq_zero_of_lt N₀ hgt]

private lemma tsum_empCondCountWeight_le_one {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) :
    (∑' n : ℕ, if 2 ≤ n then empCondCountWeight N₀ n else 0) ≤ 1 := by
  classical
  set M := Finset.univ.sup fun d ↦ totalCount (N₀ d)
  set S₂ := Finset.univ.filter fun d : δ ↦ 2 ≤ totalCount (N₀ d)
  rw [tsum_eq_sum (s := Finset.Icc 2 M)]
  · by_cases hcard : S₂.card = 0
    · exact (Finset.sum_eq_zero fun n _ ↦ by simp [empCondCountWeight_def, S₂, hcard]).trans_le
        zero_le_one
    · have hpos : 0 < (S₂.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      have hterm : ∀ n ∈ Finset.Icc 2 M, (if 2 ≤ n then empCondCountWeight N₀ n else 0) =
          ((Finset.univ.filter fun d ↦ totalCount (N₀ d) = n).card : ℝ) / (S₂.card : ℝ) :=
        fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1, empCondCountWeight_def, S₂]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_one hpos]
      exact_mod_cast (Finset.card_biUnion (s := Finset.Icc 2 M)
        (t := fun n ↦ Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)
        (fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun d hm hn ↦
          hmn ((Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp hn).2))).symm.trans_le
        (Finset.card_le_card fun d hd ↦ by
          rcases Finset.mem_biUnion.mp hd with ⟨n, hn, hdn⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ d,
            (Finset.mem_Icc.mp hn).1.trans_eq (Finset.mem_filter.mp hdn).2.symm⟩)
  · intro n hn; simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn2 | hgt
    · simp [Nat.not_le.mpr hn2]
    · simp [empCondCountWeight_eq_zero_of_lt N₀ hgt]

private lemma abs_condSampleMean_le {δ : Type*} {X : δ → ℝ} {A : Finset δ} {C : ℝ}
    (hC0 : 0 ≤ C) (hX : ∀ d ∈ A, |X d| ≤ C) : |condSampleMean X A| ≤ C := by
  by_cases hA : A.card = 0
  · rw [condSampleMean_def, hA]; simpa using hC0
  · have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    rw [condSampleMean_def, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ d ∈ A, X d| ≤ ∑ d ∈ A, |X d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ A, C := Finset.sum_le_sum hX
      _ = C * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_condSampleCov_fiber_le {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) (n : ℕ) (s₁ s₂ : ι) :
    |condSampleCov (fun d ↦ (N₀ d s₁ : ℝ)) (fun d ↦ (N₀ d s₂ : ℝ))
      (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)| ≤ 2 * (n : ℝ) ^ 2 := by
  set A := Finset.univ.filter fun d : δ ↦ totalCount (N₀ d) = n
  have hcoord (s : ι) (d : δ) (hd : d ∈ A) : |(N₀ d s : ℝ)| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show N₀ d s ≤ totalCount (N₀ d) by
      rw [totalCount_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
      (Finset.mem_filter.mp hd).2.le
  have hprod (d : δ) (hd : d ∈ A) : |(N₀ d s₁ : ℝ) * (N₀ d s₂ : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hcoord s₁ d hd) (hcoord s₂ d hd) (abs_nonneg _) (Nat.cast_nonneg n)
  rw [condSampleCov_eq_sub]
  have hm12 := abs_condSampleMean_le (sq_nonneg (n : ℝ)) hprod
  have hm1 := abs_condSampleMean_le (Nat.cast_nonneg n) (hcoord s₁)
  have hm2 := abs_condSampleMean_le (Nat.cast_nonneg n) (hcoord s₂)
  have hmul : |condSampleMean (fun d ↦ (N₀ d s₁ : ℝ)) A *
      condSampleMean (fun d ↦ (N₀ d s₂ : ℝ)) A| ≤ (n : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hm1 hm2 (abs_nonneg _) (Nat.cast_nonneg n)
  linarith [abs_sub (condSampleMean (fun d ↦ (N₀ d s₁ : ℝ) * (N₀ d s₂ : ℝ)) A)
    (condSampleMean (fun d ↦ (N₀ d s₁ : ℝ)) A * condSampleMean (fun d ↦ (N₀ d s₂ : ℝ)) A)]

private lemma abs_condSampleVar_fiber_le {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) (n : ℕ) (s : ι) :
    |condSampleVar (fun d ↦ (N₀ d s : ℝ))
      (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n)| ≤ 2 * (n : ℝ) ^ 2 := by
  have heq : condSampleVar (fun d ↦ (N₀ d s : ℝ))
      (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n) =
      condSampleCov (fun d ↦ (N₀ d s : ℝ)) (fun d ↦ (N₀ d s : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n) := by
    rw [condSampleVar_def, condSampleCov_def]; simp_rw [sq]
  rw [heq]; exact abs_condSampleCov_fiber_le N₀ n s s

private lemma abs_popCov_fiber_le {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] (n : ℕ) (s₁ s₂ : ι) :
    |cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
      P[|{k | totalCount k = n}]]| ≤ 2 * (n : ℝ) ^ 2 := by
  set E : Set (ι → ℕ) := {k | totalCount k = n}
  by_cases hnP : P E = 0
  · have hQ0 : P[|E] = 0 := by
      rw [← Measure.measure_univ_eq_zero, cond_apply (.of_discrete), Set.inter_univ, hnP, mul_zero]
    rw [hQ0]; simp
  · have : IsProbabilityMeasure P[|E] := cond_isProbabilityMeasure hnP
    have huniv : (P[|E]).real Set.univ = 1 := by simp [measureReal_def]
    have hcoord (s : ι) (k : ι → ℕ) (hk : k ∈ E) : ‖(k s : ℝ)‖ ≤ (n : ℝ) := by
      rw [Real.norm_natCast]
      exact_mod_cast (show k s ≤ totalCount k by
        rw [totalCount_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ s)).trans (le_of_eq hk)
    have hmem (s : ι) : MemLp (fun k : ι → ℕ ↦ (k s : ℝ)) 2 P[|E] :=
      MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (n : ℝ)
        ((ae_cond_mem (.of_discrete (s := E))).mono fun k hk ↦ hcoord s k hk)
    have hi12 : |∫ k, (k s₁ : ℝ) * (k s₂ : ℝ) ∂P[|E]| ≤ (n : ℝ) ^ 2 := by
      simpa only [Real.norm_eq_abs, huniv, mul_one] using norm_integral_le_of_norm_le_const
        (μ := P[|E]) (f := fun k : ι → ℕ ↦ (k s₁ : ℝ) * (k s₂ : ℝ)) (C := (n : ℝ) ^ 2)
        ((ae_cond_mem (.of_discrete (s := E))).mono fun k hk ↦ by
          rw [norm_mul, sq]
          exact mul_le_mul (hcoord s₁ k hk) (hcoord s₂ k hk) (norm_nonneg _) (Nat.cast_nonneg n))
    have hi (s : ι) : |∫ k, (k s : ℝ) ∂P[|E]| ≤ (n : ℝ) := by
      simpa only [Real.norm_eq_abs, huniv, mul_one] using norm_integral_le_of_norm_le_const
        (μ := P[|E]) (f := fun k : ι → ℕ ↦ (k s : ℝ)) (C := (n : ℝ))
        ((ae_cond_mem (.of_discrete (s := E))).mono fun k hk ↦ hcoord s k hk)
    rw [covariance_eq_sub (hmem s₁) (hmem s₂)]
    have hmul : |(∫ k, (k s₁ : ℝ) ∂P[|E]) * (∫ k, (k s₂ : ℝ) ∂P[|E])| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hi s₁) (hi s₂) (abs_nonneg _) (Nat.cast_nonneg n)
    simpa only [Pi.mul_apply] using (abs_sub _ _).trans (by linarith)

private lemma abs_popVar_fiber_le {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] (n : ℕ) (s : ι) :
    |Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]]| ≤ 2 * (n : ℝ) ^ 2 := by
  rw [← covariance_self (measurable_of_countable _).aemeasurable]; exact abs_popCov_fiber_le P n s s

private lemma abs_bilinearOverdispAt_le {ι : Type*} [Fintype ι] {α β : ι → ℝ} {γ η : ι → ι → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hα : ∀ s, |α s| ≤ M) (hβ : ∀ s, |β s| ≤ M)
    (hγ : ∀ s₁ s₂, |γ s₁ s₂| ≤ M) (hη : ∀ s₁ s₂, |η s₁ s₂| ≤ M) {n : ℕ} (hn : 2 ≤ n)
    {v : ι → ℝ} {cv : ι → ι → ℝ} (hv : ∀ s, |v s| ≤ 2 * (n : ℝ) ^ 2)
    (hcv : ∀ s₁ s₂, |cv s₁ s₂| ≤ 2 * (n : ℝ) ^ 2) :
    |bilinearOverdispAt α β γ η n v cv| ≤
      2 * (((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * (M * (2 + M))) := by
  classical
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsq_le : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
  have hterm {x y z : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ 2 * (n : ℝ) ^ 2) (hz : |z| ≤ M) :
      |x * (y - (n : ℝ) * z)| ≤ M * (2 + M) * (n : ℝ) ^ 2 := by
    rw [abs_mul]
    have hnz : |(n : ℝ) * z| ≤ M * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      nlinarith [mul_le_mul_of_nonneg_left hn_sq hM0]
    have hyz : |y - (n : ℝ) * z| ≤ (2 + M) * (n : ℝ) ^ 2 := by linarith [abs_sub y ((n : ℝ) * z)]
    calc |x| * |y - (n : ℝ) * z| ≤ M * ((2 + M) * (n : ℝ) ^ 2) :=
          mul_le_mul hx hyz (abs_nonneg _) hM0
      _ = M * (2 + M) * (n : ℝ) ^ 2 := by ring
  rw [bilinearOverdispAt_def, abs_mul, abs_of_pos (one_div_pos.mpr hden)]
  have hdiag : |∑ s : ι, α s * (v s - (n : ℝ) * β s)| ≤
      (Fintype.card ι : ℝ) * (M * (2 + M) * (n : ℝ) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
      (g := fun _ ↦ M * (2 + M) * (n : ℝ) ^ 2) fun s _ ↦ hterm (hα s) (hv s) (hβ s)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hoff : |∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
      γ s₁ s₂ * (-cv s₁ s₂ - (n : ℝ) * η s₁ s₂)| ≤
      (Fintype.card ι : ℝ) ^ 2 * (M * (2 + M) * (n : ℝ) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card ι : ℝ) * (M * (2 + M) * (n : ℝ) ^ 2))
      fun s₁ _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
      (g := fun _ ↦ M * (2 + M) * (n : ℝ) ^ 2) fun s₂ _ ↦
        hterm (hγ s₁ s₂) (by simpa using hcv s₁ s₂) (hη s₁ s₂)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le Finset.univ (· ≠ s₁)) (by positivity)
  set C := ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * (M * (2 + M))
  have hC0 : 0 ≤ C := by positivity
  have hsum_le : |(∑ s : ι, α s * (v s - (n : ℝ) * β s)) +
      ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁),
        γ s₁ s₂ * (-cv s₁ s₂ - (n : ℝ) * η s₁ s₂)| ≤ C * (n : ℝ) ^ 2 := by
    have h := abs_add_le (∑ s : ι, α s * (v s - (n : ℝ) * β s))
      (∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.filter (· ≠ s₁), γ s₁ s₂ * (-cv s₁ s₂ - (n : ℝ) * η s₁ s₂))
    linarith [show (Fintype.card ι : ℝ) * (M * (2 + M) * (n : ℝ) ^ 2) +
      (Fintype.card ι : ℝ) ^ 2 * (M * (2 + M) * (n : ℝ) ^ 2) = C * (n : ℝ) ^ 2 by ring]
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hsq_le hC0]

private lemma tendsto_tsum_prob_weights {w : ℕ → ℝ} {wD : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {aD : ℕ → ℕ → ℝ} (hw_nonneg : ∀ n, 2 ≤ n → 0 ≤ w n)
    (hw_sum : (∑' n : ℕ, if 2 ≤ n then w n else 0) = 1)
    (hwD_nonneg : ∀ D n, 2 ≤ n → 0 ≤ wD D n)
    (hwD_summable : ∀ D, Summable (fun n : ℕ ↦ if 2 ≤ n then wD D n else 0))
    (hwD_sum : ∀ D, (∑' n : ℕ, if 2 ≤ n then wD D n else 0) ≤ 1)
    (hw_tendsto : ∀ n, 2 ≤ n → Tendsto (fun D ↦ wD D n) atTop (𝓝 (w n)))
    (ha_tendsto : ∀ n, 2 ≤ n → w n ≠ 0 → Tendsto (fun D ↦ aD D n) atTop (𝓝 (a n)))
    {B : ℝ} (hB0 : 0 ≤ B) (ha_le : ∀ n, 2 ≤ n → |a n| ≤ B)
    (haD_le : ∀ᶠ D in atTop, ∀ n, 2 ≤ n → |aD D n| ≤ B) :
    Tendsto (fun D ↦ ∑' n : ℕ, if 2 ≤ n then wD D n * aD D n else 0)
      atTop (𝓝 (∑' n : ℕ, if 2 ≤ n then w n * a n else 0)) := by
  set g : ℕ → ℝ := fun n ↦ if 2 ≤ n then w n else 0
  set gD : ℕ → ℕ → ℝ := fun D n ↦ if 2 ≤ n then wD D n else 0
  set u : ℕ → ℝ := fun n ↦ if 2 ≤ n then w n * a n else 0
  set uD : ℕ → ℕ → ℝ := fun D n ↦ if 2 ≤ n then wD D n * aD D n else 0
  have hg_sum : Summable g := by
    by_contra hns; linarith [tsum_eq_zero_of_not_summable hns, hw_sum]
  set B1 : ℝ := B + 1
  have hB1 : 0 < B1 := by positivity
  have hu_le (n : ℕ) : ‖u n‖ ≤ B1 * g n := by
    dsimp only [u, g]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n hn),
        mul_comm B1]
      exact mul_le_mul_of_nonneg_left ((ha_le n hn).trans (by linarith)) (hw_nonneg n hn)
    · simp [hn]
  have hu_sum : Summable u := (hg_sum.mul_left B1).of_norm_bounded hu_le
  have hu_tendsto (n : ℕ) : Tendsto (fun D ↦ uD D n) atTop (𝓝 (u n)) := by
    dsimp only [uD, u]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]; by_cases hwn : w n = 0
      · rw [hwn, zero_mul]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa [hwn] using (hw_tendsto n hn).const_mul B1))
        filter_upwards [haD_le] with D hD
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwD_nonneg D n hn), mul_comm B1]
        exact mul_le_mul_of_nonneg_left ((hD n hn).trans (by linarith)) (hwD_nonneg D n hn)
      · exact (hw_tendsto n hn).mul (ha_tendsto n hn hwn)
    · simp [hn]
  have hg_tendsto (n : ℕ) : Tendsto (fun D ↦ gD D n) atTop (𝓝 (g n)) := by
    dsimp only [gD, g]; by_cases hn : 2 ≤ n <;> simp [hn, hw_tendsto]
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / (4 * B1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_sum.hasSum.tendsto_sum_nat δ hδ
  have htail_g : (∑' k : ℕ, g (k + N)) ≤ δ := by
    have hsplit := hg_sum.sum_add_tsum_nat_add N
    have hd := hN N le_rfl
    rw [Real.dist_eq, hw_sum] at hd; rw [hw_sum] at hsplit; linarith [(abs_lt.mp hd).1]
  have hev_g := Metric.tendsto_atTop.mp
    (tendsto_sum_finset (Finset.range N) fun n _ ↦ hg_tendsto n) δ hδ
  have hev_u := Metric.tendsto_atTop.mp
    (tendsto_sum_finset (Finset.range N) fun n _ ↦ hu_tendsto n) (ε / 4) (by linarith)
  rcases Filter.eventually_atTop.mp haD_le, hev_g, hev_u with ⟨⟨D₀, hD₀⟩, ⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩
  refine ⟨max D₀ (max D₁ D₂), fun D hD ↦ ?_⟩
  have hD0 : D₀ ≤ D := le_trans (le_max_left _ _) hD
  have hD1 : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD2 : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have huD_le (n : ℕ) : ‖uD D n‖ ≤ B1 * gD D n := by
    dsimp only [uD, gD]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwD_nonneg D n hn),
        mul_comm B1]
      exact mul_le_mul_of_nonneg_left ((hD₀ D hD0 n hn).trans (by linarith)) (hwD_nonneg D n hn)
    · simp [hn]
  have huD_sum : Summable (uD D) := ((hwD_summable D).mul_left B1).of_norm_bounded huD_le
  have htail_gD : (∑' k : ℕ, gD D (k + N)) ≤ 2 * δ := by
    have hsplitD := (hwD_summable D).sum_add_tsum_nat_add N
    have hsplit := hg_sum.sum_add_tsum_nat_add N
    have hdD := hD₁ D hD1
    rw [hw_sum] at hsplit; rw [Real.dist_eq] at hdD
    linarith [hwD_sum D, htail_g, (abs_lt.mp hdD).1]
  have htail_u : ‖∑' k : ℕ, u (k + N)‖ ≤ ε / 4 := by
    have hb := tsum_of_norm_bounded (((summable_nat_add_iff N).mpr hg_sum).mul_left B1).hasSum
      (fun k ↦ hu_le (k + N))
    rw [tsum_mul_left] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left htail_g hB1.le).trans_eq
      (by dsimp only [δ]; field_simp [hB1.ne']))
  have htail_uD : ‖∑' k : ℕ, uD D (k + N)‖ ≤ ε / 2 := by
    have hb := tsum_of_norm_bounded
      (((summable_nat_add_iff N).mpr (hwD_summable D)).mul_left B1).hasSum
      (fun k ↦ huD_le (k + N))
    rw [tsum_mul_left] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left htail_gD hB1.le).trans_eq
      (by dsimp only [δ]; field_simp [hB1.ne']; ring))
  rw [← huD_sum.sum_add_tsum_nat_add N, ← hu_sum.sum_add_tsum_nat_add N, Real.dist_eq]
  have hdu := hD₂ D hD2
  rw [Real.dist_eq] at hdu; rw [Real.norm_eq_abs] at htail_u htail_uD
  have hsub_eq : (∑ n ∈ Finset.range N, uD D n + ∑' k, uD D (k + N)) -
      (∑ n ∈ Finset.range N, u n + ∑' k, u (k + N)) =
      ((∑ n ∈ Finset.range N, uD D n - ∑ n ∈ Finset.range N, u n) +
        ∑' k, uD D (k + N)) - ∑' k, u (k + N) := by ring
  rw [hsub_eq]
  linarith [abs_sub ((∑ n ∈ Finset.range N, uD D n - ∑ n ∈ Finset.range N, u n) +
    ∑' k, uD D (k + N)) (∑' k, u (k + N)),
    abs_add_le (∑ n ∈ Finset.range N, uD D n - ∑ n ∈ Finset.range N, u n) (∑' k, uD D (k + N)),
    (abs_lt.mp hdu).2]

private lemma tendsto_ae_empCondCountWeight_all {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 2 ≤ n → Tendsto (fun D : ℕ ↦ empCondCountWeight (fun j : Fin D ↦ K j ω) n)
      atTop (𝓝 ((P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n})) := by
  refine ae_all_iff.mpr fun n ↦ ?_
  by_cases hn2 : 2 ≤ n
  · have h := tendsto_ae_condSampleMean_event (p := fun k ↦ 2 ≤ totalCount k) hlaw hindep hident
      hpos (g := fun k ↦ if totalCount k = n then (1 : ℝ) else 0) (C := 1)
      (fun k _ ↦ by by_cases hk : totalCount k = n <;> simp [hk])
    have hint : ∫ k, (if totalCount k = n then (1 : ℝ) else 0) ∂P[|{k | 2 ≤ totalCount k}] =
        (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} := by
      have heq : (fun k : ι → ℕ ↦ if totalCount k = n then (1 : ℝ) else 0) =
          ({k | totalCount k = n} : Set (ι → ℕ)).indicator (1 : (ι → ℕ) → ℝ) := by
        ext k; by_cases hk : totalCount k = n <;> simp [hk]
      rw [heq, integral_indicator_one (.of_discrete)]
    filter_upwards [h] with ω hω _
    rw [hint] at hω
    refine hω.congr fun D ↦ ?_
    rw [condSampleMean_def, empCondCountWeight_def]; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · exact Eventually.of_forall fun _ h ↦ (hn2 h).elim

private lemma tendsto_ae_tsum_bilinearOverdisp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0) {wD : ℕ → Ω → ℕ → ℝ}
    (hwD_nonneg : ∀ D ω n, 2 ≤ n → 0 ≤ wD D ω n)
    (hwD_summable : ∀ D ω, Summable (fun n : ℕ ↦ if 2 ≤ n then wD D ω n else 0))
    (hwD_sum : ∀ D ω, (∑' n : ℕ, if 2 ≤ n then wD D ω n else 0) ≤ 1)
    (hw_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, 2 ≤ n → Tendsto (fun D : ℕ ↦ wD D ω n)
      atTop (𝓝 ((P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n})))
    {α β : ι → ℝ} {γ η : ι → ι → ℝ}
    {αHat βHat : ℕ → Ω → ι → ℝ} {γHat ηHat : ℕ → Ω → ι → ι → ℝ}
    (hα : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D ↦ αHat D ω s) atTop (𝓝 (α s)))
    (hβ : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D ↦ βHat D ω s) atTop (𝓝 (β s)))
    (hγ : ∀ s₁ s₂, ∀ᵐ ω ∂μ, Tendsto (fun D ↦ γHat D ω s₁ s₂) atTop (𝓝 (γ s₁ s₂)))
    (hη : ∀ s₁ s₂, ∀ᵐ ω ∂μ, Tendsto (fun D ↦ ηHat D ω s₁ s₂) atTop (𝓝 (η s₁ s₂))) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ ∑' n : ℕ, if 2 ≤ n then wD D ω n *
      bilinearOverdispAt (αHat D ω) (βHat D ω) (γHat D ω) (ηHat D ω) n
        (fun s ↦ condSampleVar (fun j : Fin D ↦ (K j ω s : ℝ))
          (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n))
        (fun s₁ s₂ ↦ condSampleCov (fun j : Fin D ↦ (K j ω s₁ : ℝ))
          (fun j : Fin D ↦ (K j ω s₂ : ℝ))
          (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n)) else 0)
      atTop (𝓝 (∑' n : ℕ, if 2 ≤ n then
        (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} *
          bilinearOverdispAt α β γ η n
            (fun s ↦ Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])
            (fun s₁ s₂ ↦ cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
              P[|{k | totalCount k = n}]]) else 0)) := by
  classical
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have hcov_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, P {k | totalCount k = n} ≠ 0 → ∀ s₁ s₂ : ι,
      Tendsto (fun D : ℕ ↦ condSampleCov (fun j : Fin D ↦ (K j ω s₁ : ℝ))
        (fun j : Fin D ↦ (K j ω s₂ : ℝ))
        (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n))
        atTop (𝓝 (cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
          P[|{k | totalCount k = n}]])) :=
    ae_all_iff.mpr fun n ↦ by
      by_cases hnP : P {k | totalCount k = n} = 0
      · exact Eventually.of_forall fun _ h ↦ (h hnP).elim
      · exact (ae_all_iff.mpr fun s₁ ↦ ae_all_iff.mpr fun s₂ ↦
          tendsto_ae_condSampleCov_fiber hlaw hindep hident hnP s₁ s₂).mono fun _ h _ ↦ h
  set Sα := ∑ i : ι, |α i|; set Sβ := ∑ i : ι, |β i|
  set Sγ := ∑ i : ι, ∑ j : ι, |γ i j|; set Sη := ∑ i : ι, ∑ j : ι, |η i j|
  set M : ℝ := Sα + Sβ + Sγ + Sη + 1
  have hS0 : 0 ≤ Sα ∧ 0 ≤ Sβ ∧ 0 ≤ Sγ ∧ 0 ≤ Sη :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hM0 : 0 ≤ M := by positivity
  have h1_le (u : ι → ℝ) (s : ι) : |u s| ≤ ∑ i : ι, |u i| :=
    Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
  have h2_le (u : ι → ι → ℝ) (s₁ s₂ : ι) : |u s₁ s₂| ≤ ∑ i : ι, ∑ j : ι, |u i j| :=
    (Finset.single_le_sum (f := fun j ↦ |u s₁ j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ s₂)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : ι, |u i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s₁))
  have hα_le (s : ι) : |α s| ≤ M - 1 := by
    dsimp only [M]; linarith [h1_le α s, hS0.2.1, hS0.2.2.1, hS0.2.2.2]
  have hβ_le (s : ι) : |β s| ≤ M - 1 := by
    dsimp only [M]; linarith [h1_le β s, hS0.1, hS0.2.2.1, hS0.2.2.2]
  have hγ_le (s₁ s₂ : ι) : |γ s₁ s₂| ≤ M - 1 := by
    dsimp only [M]; linarith [h2_le γ s₁ s₂, hS0.1, hS0.2.1, hS0.2.2.2]
  have hη_le (s₁ s₂ : ι) : |η s₁ s₂| ≤ M - 1 := by
    dsimp only [M]; linarith [h2_le η s₁ s₂, hS0.1, hS0.2.1, hS0.2.2.1]
  have hev_bd {uHat : ℕ → ℝ} {u : ℝ} (ht : Tendsto uHat atTop (𝓝 u)) (hu : |u| ≤ M - 1) :
      ∀ᶠ D in atTop, |uHat D| ≤ M :=
    (Metric.tendsto_nhds.mp ht 1 one_pos).mono fun D hD ↦ by
      rw [Real.dist_eq] at hD; linarith [abs_sub_abs_le_abs_sub (uHat D) u, (abs_lt.mp hD).2]
  filter_upwards [hw_ae, hcov_ae, ae_all_iff.mpr hα, ae_all_iff.mpr hβ,
    ae_all_iff.mpr fun s₁ ↦ ae_all_iff.mpr (hγ s₁),
    ae_all_iff.mpr fun s₁ ↦ ae_all_iff.mpr (hη s₁)] with ω hwω hcovω hαω hβω hγω hηω
  have hev_M : ∀ᶠ D in atTop, (∀ s, |αHat D ω s| ≤ M) ∧ (∀ s, |βHat D ω s| ≤ M) ∧
      (∀ s₁ s₂, |γHat D ω s₁ s₂| ≤ M) ∧ (∀ s₁ s₂, |ηHat D ω s₁ s₂| ≤ M) := by
    filter_upwards [Filter.eventually_all.mpr fun s ↦ hev_bd (hαω s) (hα_le s),
      Filter.eventually_all.mpr fun s ↦ hev_bd (hβω s) (hβ_le s),
      Filter.eventually_all.mpr fun s₁ ↦ Filter.eventually_all.mpr fun s₂ ↦
        hev_bd (hγω s₁ s₂) (hγ_le s₁ s₂),
      Filter.eventually_all.mpr fun s₁ ↦ Filter.eventually_all.mpr fun s₂ ↦
        hev_bd (hηω s₁ s₂) (hη_le s₁ s₂)] with _ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  refine tendsto_tsum_prob_weights (fun _ _ ↦ measureReal_nonneg)
    (tsum_cond_two_le_eq_one P hpos) (fun D n hn ↦ hwD_nonneg D ω n hn)
    (fun D ↦ hwD_summable D ω) (fun D ↦ hwD_sum D ω) hwω (fun n _ hwn ↦ ?_) (by positivity)
    (fun n hn ↦ abs_bilinearOverdispAt_le hM0 (fun s ↦ (hα_le s).trans (by linarith))
      (fun s ↦ (hβ_le s).trans (by linarith)) (fun s₁ s₂ ↦ (hγ_le s₁ s₂).trans (by linarith))
      (fun s₁ s₂ ↦ (hη_le s₁ s₂).trans (by linarith)) hn
      (abs_popVar_fiber_le P n) (abs_popCov_fiber_le P n))
    (hev_M.mono fun D ⟨h1, h2, h3, h4⟩ n hn ↦ abs_bilinearOverdispAt_le hM0 h1 h2 h3 h4 hn
      (abs_condSampleVar_fiber_le _ n) (abs_condSampleCov_fiber_le _ n))
  have hnP : P {k | totalCount k = n} ≠ 0 := fun h0 ↦
    hwn (by simp [measureReal_def, cond_absolutelyContinuous h0])
  simp_rw [bilinearOverdispAt_def]
  refine tendsto_const_nhds.mul (Tendsto.add ?_ ?_)
  · refine tendsto_sum_finset _ fun s _ ↦ (hαω s).mul ?_
    have hvar_s : Tendsto (fun D : ℕ ↦ condSampleVar (fun j : Fin D ↦ (K j ω s : ℝ))
        (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n))
        atTop (𝓝 (Var[fun k : ι → ℕ ↦ (k s : ℝ); P[|{k | totalCount k = n}]])) := by
      have hcs (D : ℕ) : condSampleVar (fun j : Fin D ↦ (K j ω s : ℝ))
          (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n) =
          condSampleCov (fun j : Fin D ↦ (K j ω s : ℝ)) (fun j : Fin D ↦ (K j ω s : ℝ))
            (Finset.univ.filter fun j : Fin D ↦ totalCount (K j ω) = n) := by
        rw [condSampleVar_def, condSampleCov_def]; simp_rw [sq]
      simp_rw [hcs]; rw [← covariance_self (measurable_of_countable _).aemeasurable]
      exact hcovω n hnP s s
    exact hvar_s.sub (tendsto_const_nhds.mul (hβω s))
  · refine tendsto_sum_finset _ fun s₁ _ ↦ tendsto_sum_finset _ fun s₂ _ ↦ (hγω s₁ s₂).mul ?_
    exact (hcovω n hnP s₁ s₂).neg.sub (tendsto_const_nhds.mul (hηω s₁ s₂))

/-- Almost-sure consistency of `pluginCompConcFinal` on general i.i.d. droplet samples
for any consistent frequency estimator `fHat` (`compositional_plugin.tex:408`). -/
theorem tendsto_ae_pluginCompConcFinal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0)
    {f : ι → ℝ} (hf1 : ∀ s, f s < 1) {fHat : ℕ → Ω → ι → ℝ}
    (hfHat : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ fHat D ω s) atTop (𝓝 (f s))) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ pluginCompConcFinal (fun j : Fin D ↦ K j ω) (fHat D ω))
      atTop (𝓝 (effectiveCompConcFinal f P)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hθ_ae := tendsto_ae_tsum_bilinearOverdisp hlaw hindep hident hpos
    (wD := fun D ω ↦ empCondCountWeight (fun j : Fin D ↦ K j ω))
    (fun _ _ n _ ↦ empCondCountWeight_nonneg _ n) (fun _ _ ↦ summable_empCondCountWeight _)
    (fun _ _ ↦ tsum_empCondCountWeight_le_one _)
    (tendsto_ae_empCondCountWeight_all hlaw hindep hident hpos)
    (αHat := fun D ω s ↦ fHat D ω s / (1 - fHat D ω s))
    (βHat := fun D ω s ↦ fHat D ω s * (1 - fHat D ω s)) (γHat := fun _ _ _ _ ↦ 1)
    (ηHat := fun D ω s₁ s₂ ↦ fHat D ω s₁ * fHat D ω s₂)
    (fun s ↦ (hfHat s).mono fun _ h ↦ h.div (tendsto_const_nhds.sub h) (sub_pos.mpr (hf1 s)).ne')
    (fun s ↦ (hfHat s).mono fun _ h ↦ h.mul (tendsto_const_nhds.sub h))
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (fun s₁ s₂ ↦ ((hfHat s₁).and (hfHat s₂)).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2)
  filter_upwards [hθ_ae] with ω hθ
  have hθ' : Tendsto (fun D : ℕ ↦ pluginCompInvOverdisp (fun j : Fin D ↦ K j ω) (fHat D ω))
      atTop (𝓝 (compInvOverdispFreq f P)) := by
    simp_rw [pluginCompInvOverdisp_eq_pluginCompInvOverdispWith, pluginCompInvOverdispWith_def,
      compInvOverdispFreqAt_eq_bilinear]
    rw [compInvOverdispFreq_def]; simp_rw [compInvOverdispFreqAt_eq_bilinear]; exact hθ
  simp_rw [pluginCompConcFinal_def]; rw [effectiveCompConcFinal_def]
  exact ((continuous_compConcFromInvOverdisp hS).continuousAt.tendsto.comp hθ').congr fun _ ↦ rfl

/-- Almost-sure consistency of `(pluginCompConcFinal ...).toReal` on `ℝ` when `0 < θ`
(in particular when `0 < θ < 1`). -/
theorem tendsto_ae_toReal_pluginCompConcFinal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0)
    {f : ι → ℝ} (hf1 : ∀ s, f s < 1) {fHat : ℕ → Ω → ι → ℝ}
    (hfHat : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ fHat D ω s) atTop (𝓝 (f s)))
    (hθ0 : 0 < compInvOverdispFreq f P) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦
      (pluginCompConcFinal (fun j : Fin D ↦ K j ω) (fHat D ω)).toReal)
      atTop (𝓝 (effectiveCompConcFinal f P).toReal) := by
  have hne_top : effectiveCompConcFinal f P ≠ ⊤ := by
    rw [effectiveCompConcFinal_def, compConcFromInvOverdisp_def,
      ite_eq_right_iff.mpr fun h ↦ absurd hθ0 (not_lt_of_ge h)]
    split_ifs <;> simp
  filter_upwards [tendsto_ae_pluginCompConcFinal hlaw hindep hident hpos hf1 hfHat] with ω hω
  exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp hω

/-- In-probability consistency (`TendstoInMeasure`) of `(pluginCompConcFinal ...).toReal` with
`fHat = pluginFreq` on general i.i.d. droplet samples when `0 < θ < 1` (and more generally
`0 < θ`). -/
theorem tendstoInMeasure_toReal_pluginCompConcFinal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0) (hf1 : ∀ s, effectiveFreq P s < 1)
    (hθ0 : 0 < compInvOverdispFreq (effectiveFreq P) P) :
    TendstoInMeasure μ (fun (D : ℕ) ω ↦ (pluginCompConcFinal (fun j : Fin D ↦ K j ω)
      (pluginFreq (fun j : Fin D ↦ K j ω))).toReal)
      atTop (fun _ ↦ (effectiveCompConcFinal (effectiveFreq P) P).toReal) := by
  have hpos1 : P {k | 1 ≤ totalCount k} ≠ 0 :=
    mt (measure_mono_null fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; omega) hpos
  refine tendstoInMeasure_of_tendsto_ae (fun D ↦ ?_)
    (tendsto_ae_toReal_pluginCompConcFinal hlaw hindep hident hpos hf1
      (fun s ↦ tendsto_ae_pluginFreq hlaw hindep hident hpos1 s) hθ0)
  exact ((measurable_of_countable (fun N₀ : Fin D → ι → ℕ ↦
    (pluginCompConcFinal N₀ (pluginFreq N₀)).toReal)).comp_aemeasurable
    (AEMeasurable.of_eval fun j ↦ (hident j).aemeasurable_fst)).aestronglyMeasurable

/-- Almost-sure consistency of `pluginCompConcWeightedFinal` for arbitrary weights `(cDiag, cOff)`
on general i.i.d. droplet samples (`compositional_plugin.tex:408`). -/
theorem tendsto_ae_pluginCompConcWeightedFinal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0)
    {f : ι → ℝ} (hf_pos : ∀ s, 0 < f s) (hf1 : ∀ s, f s < 1) {fHat : ℕ → Ω → ι → ℝ}
    (hfHat : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ fHat D ω s) atTop (𝓝 (f s))) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦
      pluginCompConcWeightedFinal cDiag cOff (fun j : Fin D ↦ K j ω) (fHat D ω))
      atTop (𝓝 (effectiveCompConcWeightedFinal cDiag cOff f P)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hθ_ae := tendsto_ae_tsum_bilinearOverdisp hlaw hindep hident hpos
    (wD := fun D ω ↦ empCondCountWeight (fun j : Fin D ↦ K j ω))
    (fun _ _ n _ ↦ empCondCountWeight_nonneg _ n) (fun _ _ ↦ summable_empCondCountWeight _)
    (fun _ _ ↦ tsum_empCondCountWeight_le_one _)
    (tendsto_ae_empCondCountWeight_all hlaw hindep hident hpos)
    (αHat := fun D ω s ↦ cDiag s / (fHat D ω s * (1 - fHat D ω s)))
    (βHat := fun D ω s ↦ fHat D ω s * (1 - fHat D ω s))
    (γHat := fun D ω s₁ s₂ ↦ cOff s₁ s₂ / (fHat D ω s₁ * fHat D ω s₂))
    (ηHat := fun D ω s₁ s₂ ↦ fHat D ω s₁ * fHat D ω s₂)
    (fun s ↦ (hfHat s).mono fun _ h ↦ tendsto_const_nhds.div
      (h.mul (tendsto_const_nhds.sub h)) (mul_pos (hf_pos s) (sub_pos.mpr (hf1 s))).ne')
    (fun s ↦ (hfHat s).mono fun _ h ↦ h.mul (tendsto_const_nhds.sub h))
    (fun s₁ s₂ ↦ ((hfHat s₁).and (hfHat s₂)).mono fun _ ⟨h1, h2⟩ ↦
      tendsto_const_nhds.div (h1.mul h2) (mul_pos (hf_pos s₁) (hf_pos s₂)).ne')
    (fun s₁ s₂ ↦ ((hfHat s₁).and (hfHat s₂)).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2)
  filter_upwards [hθ_ae] with ω hθ
  have hθ' : Tendsto (fun D : ℕ ↦
      pluginCompInvOverdispWeighted cDiag cOff (fun j : Fin D ↦ K j ω) (fHat D ω))
      atTop (𝓝 (compInvOverdispWeighted cDiag cOff f P)) := by
    simp_rw [pluginCompInvOverdispWeighted_eq_tsum, compInvOverdispWeightedAt_eq_bilinear]
    rw [compInvOverdispWeighted_def]; simp_rw [compInvOverdispWeightedAt_eq_bilinear]; exact hθ
  simp_rw [pluginCompConcWeightedFinal_def]; rw [effectiveCompConcWeightedFinal_def]
  exact ((continuous_compConcFromInvOverdisp hS).continuousAt.tendsto.comp hθ').congr fun _ ↦ rfl

/-- In-probability consistency (`TendstoInMeasure`) of `(pluginCompConcWeightedFinal ...).toReal`
with `fHat = pluginFreq` for arbitrary weights `(cDiag, cOff)` (`compositional_plugin.tex:408`). -/
theorem tendstoInMeasure_toReal_pluginCompConcWeightedFinal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (cDiag : ι → ℝ) (cOff : ι → ι → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0)
    (hf_pos : ∀ s, 0 < effectiveFreq P s) (hf1 : ∀ s, effectiveFreq P s < 1)
    (hθ0 : 0 < compInvOverdispWeighted cDiag cOff (effectiveFreq P) P) :
    TendstoInMeasure μ (fun (D : ℕ) ω ↦ (pluginCompConcWeightedFinal cDiag cOff
      (fun j : Fin D ↦ K j ω) (pluginFreq (fun j : Fin D ↦ K j ω))).toReal)
      atTop (fun _ ↦
        (effectiveCompConcWeightedFinal cDiag cOff (effectiveFreq P) P).toReal) := by
  have hpos1 : P {k | 1 ≤ totalCount k} ≠ 0 :=
    mt (measure_mono_null fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; omega) hpos
  have hne_top : effectiveCompConcWeightedFinal cDiag cOff (effectiveFreq P) P ≠ ⊤ := by
    rw [effectiveCompConcWeightedFinal_def, compConcFromInvOverdisp_def,
      ite_eq_right_iff.mpr fun h ↦ absurd hθ0 (not_lt_of_ge h)]; split_ifs <;> simp
  refine tendstoInMeasure_of_tendsto_ae (fun D ↦ ?_)
    ((tendsto_ae_pluginCompConcWeightedFinal cDiag cOff hlaw hindep hident hpos hf_pos hf1
      (fun s ↦ tendsto_ae_pluginFreq hlaw hindep hident hpos1 s)).mono fun _ hω ↦
      (ENNReal.continuousAt_toReal hne_top).tendsto.comp hω)
  exact ((measurable_of_countable (fun N₀ : Fin D → ι → ℕ ↦
    (pluginCompConcWeightedFinal cDiag cOff N₀ (pluginFreq N₀)).toReal)).comp_aemeasurable
    (AEMeasurable.of_eval fun j ↦ (hident j).aemeasurable_fst)).aestronglyMeasurable

/-- Compatibility of `pluginCompConcFinalWith` using known population conditional count weights
with `effectiveCompConcFinal` on general i.i.d. droplet samples. -/
theorem tendsto_ae_pluginCompConcFinalWith_popWeight {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 2 ≤ totalCount k} ≠ 0)
    {f : ι → ℝ} (hf1 : ∀ s, f s < 1) {fHat : ℕ → Ω → ι → ℝ}
    (hfHat : ∀ s, ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ fHat D ω s) atTop (𝓝 (f s))) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ pluginCompConcFinalWith (fun j : Fin D ↦ K j ω)
      (fun n ↦ (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n}) (fHat D ω))
      atTop (𝓝 (effectiveCompConcFinal f P)) := by
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpop_sum : Summable (fun n : ℕ ↦ if 2 ≤ n then
      (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n} else 0) := by
    by_contra hns; linarith [tsum_eq_zero_of_not_summable hns, tsum_cond_two_le_eq_one P hpos]
  have hθ_ae := tendsto_ae_tsum_bilinearOverdisp hlaw hindep hident hpos
    (wD := fun _ _ n ↦ (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n})
    (fun _ _ _ _ ↦ measureReal_nonneg) (fun _ _ ↦ hpop_sum)
    (fun _ _ ↦ (tsum_cond_two_le_eq_one P hpos).le)
    (Eventually.of_forall fun _ _ _ ↦ tendsto_const_nhds)
    (αHat := fun D ω s ↦ fHat D ω s / (1 - fHat D ω s))
    (βHat := fun D ω s ↦ fHat D ω s * (1 - fHat D ω s)) (γHat := fun _ _ _ _ ↦ 1)
    (ηHat := fun D ω s₁ s₂ ↦ fHat D ω s₁ * fHat D ω s₂)
    (fun s ↦ (hfHat s).mono fun _ h ↦ h.div (tendsto_const_nhds.sub h) (sub_pos.mpr (hf1 s)).ne')
    (fun s ↦ (hfHat s).mono fun _ h ↦ h.mul (tendsto_const_nhds.sub h))
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (fun s₁ s₂ ↦ ((hfHat s₁).and (hfHat s₂)).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2)
  filter_upwards [hθ_ae] with ω hθ
  have hθ' : Tendsto (fun D : ℕ ↦ pluginCompInvOverdispWith (fun j : Fin D ↦ K j ω)
      (fun n ↦ (P[|{k | 2 ≤ totalCount k}]).real {k | totalCount k = n}) (fHat D ω))
      atTop (𝓝 (compInvOverdispFreq f P)) := by
    simp_rw [pluginCompInvOverdispWith_def, compInvOverdispFreqAt_eq_bilinear]
    rw [compInvOverdispFreq_def]; simp_rw [compInvOverdispFreqAt_eq_bilinear]; exact hθ
  simp_rw [pluginCompConcFinalWith_def]; rw [effectiveCompConcFinal_def]
  exact ((continuous_compConcFromInvOverdisp hS).continuousAt.tendsto.comp hθ').congr fun _ ↦ rfl

/-- Count-conditioned proxy frequency `𝔼[k s | totalCount k = n] / n`
(`compositional_plugin.tex:424`, `eq:proxy_frequency`). -/
def proxyFreq {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ)) (n : ℕ) (s : ι) : ℝ :=
  (∫ k, (k s : ℝ) ∂P[|{k | totalCount k = n}]) / (n : ℝ)

theorem proxyFreq_def {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ)) (n : ℕ) (s : ι) :
    proxyFreq P n s = (∫ k, (k s : ℝ) ∂P[|{k | totalCount k = n}]) / (n : ℝ) := (rfl)

/-- For `n ≥ 1`, `proxyFreq` on a hierarchical Dirichlet-Multinomial law equals `f s`
(`eq:proxy_frequency`). -/
theorem proxyFreq_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : μ {n} ≠ 0) (s : ι) :
    proxyFreq (hierarchicalCountMeasure μ
      (fun m ↦ dirichletMultinomialMeasure m (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))) n s =
      f s := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [proxyFreq_def, integral_eval_cond_hierarchical_dirichletMultinomial hzetaC hf_pos hf_sum hn,
    mul_div_cancel_left₀ _ hn0]

/-- Frequency-free conditional variance overdispersion inversion under
`dirichletMultinomialMeasure` (`compositional_plugin.tex:435`,
`eq:frequency_less_effective_variance_overdispersion`). -/
theorem freqFree_variance_inversion {ι : Type*} [Fintype ι] [Nonempty ι] {zetaC : ℝ}
    {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {n : ℕ} (hn : 2 ≤ n) {s : ι} (hfs1 : f s < 1) :
    let Q := dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)
    let m := ∫ k : ι → ℕ, (k s : ℝ) ∂Q
    (1 / ((n : ℝ) - 1)) *
      (((n : ℝ) * Var[fun k : ι → ℕ ↦ (k s : ℝ); Q] - m * ((n : ℝ) - m)) /
        (m * ((n : ℝ) - m))) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfs0 : f s ≠ 0 := (hf_pos s).ne'
  have h1fs : 1 - f s ≠ 0 := (sub_pos.mpr hfs1).ne'
  rw [integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s,
    ← dirMult_variance_inversion hzetaC hf_pos hf_sum hn hfs1]
  set v := Var[fun k : ι → ℕ ↦ (k s : ℝ);
    dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1, hfs0, h1fs]

/-- Frequency-free conditional covariance overdispersion inversion under
`dirichletMultinomialMeasure` (`compositional_plugin.tex:460`,
`eq:frequency_less_effective_covariance_overdispersion`). -/
theorem freqFree_covariance_inversion {ι : Type*} [Fintype ι] [Nonempty ι] {zetaC : ℝ}
    {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    {n : ℕ} (hn : 2 ≤ n) {s₁ s₂ : ι} (hs : s₁ ≠ s₂) :
    let Q := dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)
    let m₁ := ∫ k : ι → ℕ, (k s₁ : ℝ) ∂Q
    let m₂ := ∫ k : ι → ℕ, (k s₂ : ℝ) ∂Q
    (1 / ((n : ℝ) - 1)) *
      ((-(n : ℝ) * cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ); Q] - m₁ * m₂) /
        (m₁ * m₂)) =
      1 / (1 + zetaC * (Fintype.card ι : ℝ)) := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : f s₁ ≠ 0 := (hf_pos s₁).ne'
  have hf2 : f s₂ ≠ 0 := (hf_pos s₂).ne'
  rw [integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s₁,
    integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s₂,
    ← dirMult_covariance_inversion hzetaC hf_pos hf_sum hn hs]
  set cv := cov[fun k : ι → ℕ ↦ (k s₁ : ℝ), fun k ↦ (k s₂ : ℝ);
    dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1, hf1, hf2]

end CompositionalConcentration

end

end Papers.arxiv_2210_09080
