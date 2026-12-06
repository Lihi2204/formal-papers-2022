/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.ErrataAssump2Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Adaptedness, Conditional Distributions, and Variance Limit for the Assumption 2 Model

Proves filtration adaptedness, independence, exact conditional noise moments
(`E[(ε_k^+ - ε_k^-)² | ℱ_k] = 2 - 1/(k+1) → 2`), equicontinuous conditional noise variance
(`HasEquicontinuousSpsaCondVar`), and uniform half-space sampling laws for the 1-dimensional
rare-spike SPSA1-A model built in `Papers/arxiv_2203_03075/ErrataAssump2Model.lean`.

## Main declarations

* `Papers.arxiv_2203_03075.errataAssump2_adapted`: filtration adaptedness and measurabilities.
* `Papers.arxiv_2203_03075.errataAssump2_xi_indep`: independence of `errataAssump2Xi k` from
  `errataAssump2Filt k`.
* `Papers.arxiv_2203_03075.errataAssump2_eps_condExp`: conditional mean `0` and conditional
  variance `2 - 1 / (k + 1)` for `errataAssump2EpsPlus k - errataAssump2EpsMinus k`.
* `Papers.arxiv_2203_03075.errataAssump2_hasEquicontinuousCondVar`: verification of
  `HasEquicontinuousSpsaCondVar`.
* `Papers.arxiv_2203_03075.errataAssump2_xiHat_supp_and_cond`: half-space support and uniform
  conditional law for `errataAssump2XiHat k`.

## Source correspondence

* Section 2.2, Proposition 2 (, L346–348) and Appendix D (`SPSA1-A-arxiv.tex`,
  L675–722) in `SPSA1-A-arxiv.tex` (`arXiv:2203.03075v1`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2203_03075

private local instance instNeZeroErrataFactorCard (p : ℕ × Fin 3) :
    NeZero (errataFactorCard p) :=
  ⟨(errataFactorCard_pos p).ne'⟩

private local instance instIsProbabilityMeasureErrataCoord (p : ℕ × Fin 3) :
    IsProbabilityMeasure (errataCoordMeas p) := by
  rw [errataCoordMeas_def]; infer_instance

/-! ### 1. Measurability, Independence, and Conditional Distributions -/

private lemma measurable_pickHalfSpace1 (u : ℕ) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ pickHalfSpace1 v u) := by
  have hp : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hs1 : MeasurableSet {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} :=
    measurableSet_lt measurable_const hp
  have hs2 : MeasurableSet {v : EuclideanSpace ℝ (Fin 1) | v 0 < 0} :=
    measurableSet_lt hp measurable_const
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)

private lemma measurable_pickHalfSpace1_pair (k : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Fin (errataFactorCard (k, 2)) ↦
      pickHalfSpace1 p.1 p.2.val) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 1) × Fin (errataFactorCard (k, 2)) ↦
        pickHalfSpace1 p.1 p.2.val) =
      fun p ↦ ∑ u : Fin (errataFactorCard (k, 2)),
        if p.2 = u then pickHalfSpace1 p.1 u.val else 0 := by
    funext ⟨v, u₀⟩
    symm
    refine (Finset.sum_eq_single u₀ (fun u _ hne ↦ by simp [hne.symm]) (by simp)).trans ?_
    simp
  rw [heq]
  refine Finset.measurable_sum _ fun u _ ↦ ?_
  exact Measurable.ite (measurable_snd (measurableSet_singleton u))
    ((measurable_pickHalfSpace1 u.val).comp measurable_fst) measurable_const

private lemma errata_g_xiHat_step (k : ℕ)
    (hx : StronglyMeasurable[errataAssump2Filt k] (errataAssump2XHat k)) :
    StronglyMeasurable[TauCeti.Probability.blockSigma errataAssump2Coord
        ({p : ℕ × Fin 3 | p.1 < k} ∪ {(k, 0), (k, 1)})]
        (errataAssump2GProcess k) ∧
      StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2XiHat k) ∧
      StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2XHat (k + 1)) := by
  let S_g : Set (ℕ × Fin 3) := {p : ℕ × Fin 3 | p.1 < k} ∪ {(k, 0), (k, 1)}
  have hcoord_meas : ∀ (S : Set (ℕ × Fin 3)) {p : ℕ × Fin 3}, p ∈ S →
      Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S] (fun ω ↦ ω p) :=
    fun S p hp ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := errataAssump2Coord) hp
  have hm_x : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_g]
      (errataAssump2XHat k) :=
    (hx.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left)).measurable
  have hm_xi : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_g]
      (errataAssump2Xi k) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp ?_
    rw [@measurable_pi_iff ErrataAssump2Omega _ _
      (TauCeti.Probability.blockSigma errataAssump2Coord S_g) _]
    intro i
    fin_cases i
    exact (Measurable.of_discrete :
      Measurable (fun b : Fin (errataFactorCard (k, 0)) ↦ if b.val = 0 then (1 : ℝ) else -1)).comp
      (hcoord_meas S_g (by simp [S_g]))
  have hm_ep : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_g]
      (errataAssump2EpsPlus k) :=
    (Measurable.of_discrete :
      Measurable (fun m : Fin (errataFactorCard (k, 1)) ↦ errataEpsVal k m.val)).comp
      (hcoord_meas S_g (by simp [S_g]))
  have hm_em : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_g]
      (errataAssump2EpsMinus k) :=
    measurable_const
  have hm_g : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_g]
      (errataAssump2GProcess k) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp ?_
    rw [@measurable_pi_iff ErrataAssump2Omega _ _
      (TauCeti.Probability.blockSigma errataAssump2Coord S_g) _]
    intro i
    have hfp := errataLogCoshF_measurable.comp (hm_x.add (hm_xi.const_smul (errataAssump2C k)))
    have hfm := errataLogCoshF_measurable.comp (hm_x.sub (hm_xi.const_smul (errataAssump2C k)))
    exact ((((hfp.add hm_ep).sub (hfm.add hm_em)).div_const (2 * errataAssump2C k)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hm_xi |>.inv))
  have hsub_g : S_g ⊆ {p : ℕ × Fin 3 | p.1 < k + 1} := fun p hp ↦ by
    rcases hp with hm' | h
    · exact Nat.lt_succ_of_lt hm'
    · rcases h with rfl | rfl <;> exact Nat.lt_succ_self _
  have hm_x' : Measurable[errataAssump2Filt (k + 1)] (errataAssump2XHat k) :=
    hm_x.mono (TauCeti.Probability.blockSigma_mono hsub_g) le_rfl
  have hm_g' : Measurable[errataAssump2Filt (k + 1)] (errataAssump2GProcess k) :=
    hm_g.mono (TauCeti.Probability.blockSigma_mono hsub_g) le_rfl
  have hm_u : Measurable[errataAssump2Filt (k + 1)] (fun ω ↦ ω (k, 2)) :=
    hcoord_meas {p : ℕ × Fin 3 | p.1 < k + 1} (Nat.lt_succ_self k)
  have hm_xiHat : Measurable[errataAssump2Filt (k + 1)] (errataAssump2XiHat k) := by
    have hxi_eq : errataAssump2XiHat k =
        (fun p : EuclideanSpace ℝ (Fin 1) × Fin (errataFactorCard (k, 2)) ↦
          pickHalfSpace1 p.1 p.2.val) ∘
          (fun ω ↦ (errataAssump2GProcess k ω, ω (k, 2))) := rfl
    rw [hxi_eq]
    exact (measurable_pickHalfSpace1_pair k).comp (hm_g'.prodMk hm_u)
  have hm_rho : Measurable[errataAssump2Filt (k + 1)]
      (fun ω ↦ (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    exact ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hm_g'
  have hstep_eq : errataAssump2XHat (k + 1) = fun ω ↦
      errataAssump2XHat k ω -
        (errataAssump2A k * (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹) •
          (errataAssump2GProcess k ω + errataAssump2XiHat k ω) := by
    ext ω i
    change (spsa1AStep (errataAssump2XHat k ω) (errataAssump2GProcess k ω)
      (errataAssump2XiHat k ω) (errataAssump2A k)) i = _
    rw [spsa1AStep_eq, spsa1ADir_def, smul_smul]
  refine ⟨hm_g.stronglyMeasurable, hm_xiHat.stronglyMeasurable, ?_⟩
  rw [hstep_eq]
  exact (hm_x'.sub
    ((hm_rho.const_mul (errataAssump2A k)).smul (hm_g'.add hm_xiHat))).stronglyMeasurable

private lemma errataAssump2_xHat_adapted (k : ℕ) :
    StronglyMeasurable[errataAssump2Filt k] (errataAssump2XHat k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih => exact (errata_g_xiHat_step k ih).2.2

/-- Block-`σ` measurability of `errataAssump2GProcess k` on `{p | p.1 < k} ∪ {(k, 0), (k, 1)}`. -/
lemma errataAssump2_g_blockSigma (k : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma errataAssump2Coord
      ({p : ℕ × Fin 3 | p.1 < k} ∪ {(k, 0), (k, 1)})]
      (errataAssump2GProcess k) :=
  (errata_g_xiHat_step k (errataAssump2_xHat_adapted k)).1

/-- Adaptedness and global measurabilities for the Assumption 2 counterexample processes. -/
theorem errataAssump2_adapted :
    (∀ k, StronglyMeasurable[errataAssump2Filt k] (errataAssump2XHat k)) ∧
      (∀ k, StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2GProcess k)) ∧
      (∀ k, StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2XiHat k)) ∧
      (∀ k, Measurable (errataAssump2Xi k)) ∧
      (∀ k, Measurable (errataAssump2EpsPlus k)) ∧
      (∀ k, Measurable (errataAssump2EpsMinus k)) := by
  have hg_F : ∀ k, StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2GProcess k) :=
    fun k ↦ (errataAssump2_g_blockSigma k).mono (TauCeti.Probability.blockSigma_mono fun p hp ↦ by
      rcases hp with hm | h
      · exact Nat.lt_succ_of_lt hm
      · rcases h with rfl | rfl <;> exact Nat.lt_succ_self _)
  have hxi_m : ∀ k, Measurable (errataAssump2Xi k) := fun k ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    exact (Measurable.of_discrete :
      Measurable (fun b : Fin (errataFactorCard (k, 0)) ↦ if b.val = 0 then (1 : ℝ) else -1)).comp
      (errata_pi_apply_meas (k, 0))
  have hep_m : ∀ k, Measurable (errataAssump2EpsPlus k) := fun k ↦
    (Measurable.of_discrete :
      Measurable (fun m : Fin (errataFactorCard (k, 1)) ↦ errataEpsVal k m.val)).comp
      (errata_pi_apply_meas (k, 1))
  exact ⟨errataAssump2_xHat_adapted, hg_F,
    fun k ↦ (errata_g_xiHat_step k (errataAssump2_xHat_adapted k)).2.1, hxi_m, hep_m,
    fun _ ↦ measurable_const⟩

/-- Independence of `errataAssump2Xi k` from `errataAssump2Filt k`. -/
theorem errataAssump2_xi_indep (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance)
      (errataAssump2Filt k) errataAssump2P := by
  let S_xi : Set (ℕ × Fin 3) := {(k, 0)}
  have hdisj : Disjoint S_xi {p : ℕ × Fin 3 | p.1 < k} :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rw [Set.mem_singleton_iff] at hp₁; subst hp₁; exact Nat.lt_irrefl k hp₂
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint errataAssump2Coord_iIndepFun
    errata_pi_apply_meas hdisj
  have hle : MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance ≤
      TauCeti.Probability.blockSigma errataAssump2Coord S_xi := by
    refine Measurable.comap_le ?_
    rw [@measurable_pi_iff ErrataAssump2Omega _ _
      (TauCeti.Probability.blockSigma errataAssump2Coord S_xi) _]
    intro i
    fin_cases i
    exact (Measurable.of_discrete :
      Measurable (fun b : Fin (errataFactorCard (k, 0)) ↦ if b.val = 0 then (1 : ℝ) else -1)).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := errataAssump2Coord)
        (Set.mem_singleton (k, (0 : Fin 3))))
  exact ProbabilityTheory.indep_of_indep_of_le hind hle le_rfl

/-- Pointwise absolute bound `|errataAssump2EpsPlus k ω| ≤ √(k + 1)`. -/
lemma abs_errataAssump2EpsPlus_le (k : ℕ) (ω : ErrataAssump2Omega) :
    |errataAssump2EpsPlus k ω| ≤ Real.sqrt (k + 1) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (k + 1) := Real.one_le_sqrt.mpr (by linarith)
  simp only [errataAssump2EpsPlus_def, errataEpsVal_def]
  split_ifs
  · exact (abs_of_nonneg (Real.sqrt_nonneg _)).le
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [abs_one]; exact h1
  · rw [abs_neg, abs_one]; exact h1

/-- Conditional mean zero and convergent conditional variance `2 - 1 / (k + 1)` for `ε_k^+ - ε_k^-`.
-/
theorem errataAssump2_eps_condExp (k : ℕ) :
    errataAssump2P[fun ω ↦ errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω |
        errataAssump2Filt k ⊔
          MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance] =ᵐ[
        errataAssump2P] 0 ∧
      errataAssump2P[fun ω ↦ (errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) ^ 2 |
        errataAssump2Filt k] =ᵐ[errataAssump2P] (fun _ ↦ 2 - 1 / ((k : ℝ) + 1)) ∧
      errataAssump2P[fun ω ↦ (errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) ^ 2 |
        errataAssump2Filt k ⊔
          MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance] =ᵐ[
        errataAssump2P] fun _ ↦ 2 - 1 / ((k : ℝ) + 1) := by
  let S_eps : Set (ℕ × Fin 3) := {(k, 1)}
  let S_past : Set (ℕ × Fin 3) := {p : ℕ × Fin 3 | p.1 < k} ∪ {(k, 0)}
  have hdisj1 : Disjoint S_eps S_past := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rw [Set.mem_singleton_iff] at hp₁; subst hp₁
    rcases hp₂ with h | h
    · exact Nat.lt_irrefl k h
    · simp at h
  have hdisj2 : Disjoint S_eps {p : ℕ × Fin 3 | p.1 < k} := hdisj1.mono_right Set.subset_union_left
  have hsig_past : errataAssump2Filt k ⊔
      MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance ≤
      TauCeti.Probability.blockSigma errataAssump2Coord S_past := by
    refine sup_le (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
      (Measurable.comap_le ?_)
    rw [@measurable_pi_iff ErrataAssump2Omega _ _
      (TauCeti.Probability.blockSigma errataAssump2Coord S_past) _]
    intro i; fin_cases i
    exact (Measurable.of_discrete :
      Measurable (fun b : Fin (errataFactorCard (k, 0)) ↦ if b.val = 0 then (1 : ℝ) else -1)).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := errataAssump2Coord)
        (by simp [S_past]))
  have hsig_le : TauCeti.Probability.blockSigma errataAssump2Coord S_past ≤
      (inferInstance : MeasurableSpace ErrataAssump2Omega) :=
    TauCeti.Probability.blockSigma_le S_past fun p _ ↦ errata_pi_apply_meas p
  have hsig_eps_le : TauCeti.Probability.blockSigma errataAssump2Coord S_eps ≤
      (inferInstance : MeasurableSpace ErrataAssump2Omega) :=
    TauCeti.Probability.blockSigma_le S_eps fun p _ ↦ errata_pi_apply_meas p
  have hm_diff : StronglyMeasurable[TauCeti.Probability.blockSigma errataAssump2Coord S_eps]
      (fun ω ↦ errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) := by
    have hp : Measurable[TauCeti.Probability.blockSigma errataAssump2Coord S_eps]
        (errataAssump2EpsPlus k) :=
      (Measurable.of_discrete :
        Measurable (fun m : Fin (errataFactorCard (k, 1)) ↦ errataEpsVal k m.val)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := errataAssump2Coord)
          (Set.mem_singleton (k, (1 : Fin 3))))
    exact (hp.sub measurable_const).stronglyMeasurable
  have hm_diff_sq : StronglyMeasurable[TauCeti.Probability.blockSigma errataAssump2Coord S_eps]
      (fun ω ↦ (errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) ^ 2) :=
    hm_diff.pow 2
  have hind1 : Indep (TauCeti.Probability.blockSigma errataAssump2Coord S_eps)
      (errataAssump2Filt k ⊔
        MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance)
      errataAssump2P :=
    ProbabilityTheory.indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint errataAssump2Coord_iIndepFun
        errata_pi_apply_meas hdisj1) le_rfl hsig_past
  have hind2 : Indep (TauCeti.Probability.blockSigma errataAssump2Coord S_eps)
      (errataAssump2Filt k) errataAssump2P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint errataAssump2Coord_iIndepFun
      errata_pi_apply_meas hdisj2
  have hsub0 : (fun ω ↦ errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) =
      errataAssump2EpsPlus k := funext fun ω ↦ by simp [errataAssump2EpsMinus_def]
  have hsub0_sq : (fun ω ↦ (errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω) ^ 2) =
      fun ω ↦ errataAssump2EpsPlus k ω ^ 2 := funext fun ω ↦ by simp [errataAssump2EpsMinus_def]
  have hce1 := condExp_indep_eq hsig_eps_le (hsig_past.trans hsig_le) hm_diff hind1
  have hce2 := condExp_indep_eq hsig_eps_le (errataAssump2Filt.le k) hm_diff_sq hind2
  have hce3 := condExp_indep_eq hsig_eps_le (hsig_past.trans hsig_le) hm_diff_sq hind1
  obtain ⟨hm1, hm2⟩ := errataEpsPlus_moments k
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hce1] with ω hω
    rw [hω, hsub0, hm1]; rfl
  · filter_upwards [hce2] with ω hω
    rw [hω, hsub0_sq, hm2]
  · filter_upwards [hce3] with ω hω
    rw [hω, hsub0_sq, hm2]

/-- Equicontinuous conditional variance (`HasEquicontinuousSpsaCondVar`) for the rare-spike
counterexample model (`v k _ _ = 2 - 1 / (k + 1)` on `Metric.closedBall 0 1`). -/
theorem errataAssump2_hasEquicontinuousCondVar :
    HasEquicontinuousSpsaCondVar errataAssump2P errataAssump2Filt errataAssump2C errataAssump2Xi
      errataAssump2EpsPlus errataAssump2EpsMinus := by
  refine ⟨fun k _ _ ↦ 2 - 1 / ((k : ℝ) + 1), Metric.closedBall 0 1, isCompact_closedBall 0 1,
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isConnected
      (Metric.nonempty_closedBall.mpr zero_le_one),
    Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_,
    fun _ _ ↦ stronglyMeasurable_const,
    fun k ↦ (errataAssump2_eps_condExp k).2.2,
    ae_of_all _ fun _ ↦ ⟨0, fun _ _ ↦ continuousOn_const, fun ε hε ↦ ⟨1, one_pos,
      fun _ _ _ _ _ ↦ by simpa using hε⟩⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (errataAssump2C_pos k).le]
  have hxi_norm : ‖errataAssump2Xi k ω‖ = 1 := by
    have hmem : (errataAssump2Xi k ω).ofLp ∈ signVectors 1 := mem_signVectors_iff.mpr fun i ↦ by
      fin_cases i; simp only [errataAssump2Xi_def, WithLp.ofLp_toLp]
      split_ifs <;> simp
    simpa using norm_toLp_signVectors hmem
  rw [hxi_norm, mul_one]
  exact (errataAssump2C_le_half k).trans (by norm_num)

/-- Half-space membership and uniform conditional average weights for `pickHalfSpace1`. -/
lemma pickHalfSpace1_mem_and_avg (k : ℕ) (v : EuclideanSpace ℝ (Fin 1)) :
    (∀ u : ℕ, (pickHalfSpace1 v u).ofLp ∈ halfSpaceSigns 1 v) ∧
      (∀ d ∈ signVectors 1,
        ∑ u : Fin (errataFactorCard (k, 2)),
          (if (pickHalfSpace1 v u.val).ofLp = d then (1 : ℝ) else 0) * (1 / 2 : ℝ) =
          if d ∈ halfSpaceSigns 1 v then ((halfSpaceSigns 1 v).card : ℝ)⁻¹ else 0) := by
  have hp_sign : ∀ u : ℕ, (pickHalfSpace1 v u).ofLp ∈ signVectors 1 := fun u ↦
    mem_signVectors_iff.mpr fun i ↦ by
      fin_cases i
      simp only [pickHalfSpace1_def, WithLp.ofLp_toLp]
      split_ifs <;> simp
  have hp_hs : ∀ u : ℕ, (pickHalfSpace1 v u).ofLp ∈ halfSpaceSigns 1 v := fun u ↦ by
    refine mem_halfSpaceSigns_iff.mpr ⟨hp_sign u, ?_⟩
    simp only [pickHalfSpace1_def, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    split_ifs with h1 h2
    · rw [one_mul]; exact h1.le
    · have : -1 * v 0 = -v 0 := by ring
      rw [this]; linarith
    · have hv0 : v 0 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      rw [hv0, mul_zero]
    · have hv0 : v 0 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      rw [hv0, mul_zero]
  refine ⟨hp_hs, fun d hd ↦ ?_⟩
  have hcard2 : errataFactorCard (k, 2) = 2 := by simp [errataFactorCard_def]
  let u0 : Fin (errataFactorCard (k, 2)) := ⟨0, by rw [hcard2]; omega⟩
  let u1 : Fin (errataFactorCard (k, 2)) := ⟨1, by rw [hcard2]; omega⟩
  have hu_univ : (Finset.univ : Finset (Fin (errataFactorCard (k, 2)))) = {u0, u1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      u0, u1, true_iff]
    have hlt : u.val < 2 := lt_of_lt_of_eq u.isLt hcard2
    omega
  have hu_ne : u0 ∉ ({u1} : Finset (Fin (errataFactorCard (k, 2)))) := by
    simp [u0, u1, Fin.ext_iff]
  have hsum : ∑ u : Fin (errataFactorCard (k, 2)),
      (if (pickHalfSpace1 v u.val).ofLp = d then (1 : ℝ) else 0) * (1 / 2 : ℝ) =
      (if (pickHalfSpace1 v 0).ofLp = d then (1 : ℝ) else 0) * (1 / 2 : ℝ) +
        (if (pickHalfSpace1 v 1).ofLp = d then (1 : ℝ) else 0) * (1 / 2 : ℝ) := by
    rw [hu_univ, Finset.sum_insert hu_ne, Finset.sum_singleton]
  rw [hsum]
  have hd_cases : d = (fun _ : Fin 1 ↦ (1 : ℝ)) ∨ d = (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    rcases mem_signVectors_iff.mp hd 0 with h | h
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  have h_pos_eq : ((pickHalfSpace1 v 0).ofLp = fun _ ↦ (1 : ℝ)) ↔ 0 ≤ v 0 := by
    simp only [pickHalfSpace1_def, WithLp.ofLp_toLp]
    constructor
    · intro h
      have h0 := congrFun h 0
      dsimp only [Matrix.cons_val_zero] at h0
      split_ifs at h0 with ha hb
      · exact ha.le
      · norm_num at h0
      · exact (le_antisymm (not_lt.mp ha) (not_lt.mp hb)).ge
    · intro h
      ext i; fin_cases i
      rcases lt_or_eq_of_le h with hlt | heq
      · simp [hlt]
      · simp [heq]
  have hs_pos : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ signVectors 1 :=
    mem_signVectors_iff.mpr fun _ ↦ Or.inl rfl
  have hs_neg : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ signVectors 1 :=
    mem_signVectors_iff.mpr fun _ ↦ Or.inr rfl
  rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
  · have hhs : halfSpaceSigns 1 v = {fun _ : Fin 1 ↦ (-1 : ℝ)} := by
      ext e; simp only [mem_halfSpaceSigns_iff, Finset.mem_singleton, dotProduct, Fin.sum_univ_one]
      constructor
      · rintro ⟨he, hdot⟩
        rcases mem_signVectors_iff.mp he 0 with h | h
        · rw [h, one_mul] at hdot; linarith
        · ext i; fin_cases i; exact h
      · rintro rfl; refine ⟨hs_neg, ?_⟩; dsimp only; linarith
    have hp0 : (pickHalfSpace1 v 0).ofLp = fun _ ↦ (-1 : ℝ) := by
      ext i; fin_cases i; simp [pickHalfSpace1_def, hlt, not_lt.mpr hlt.le]
    have hp1 : (pickHalfSpace1 v 1).ofLp = fun _ ↦ (-1 : ℝ) := by
      ext i; fin_cases i; simp [pickHalfSpace1_def, hlt, not_lt.mpr hlt.le]
    rw [hp0, hp1, hhs]
    rcases hd_cases with rfl | rfl
    · have hne : (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ fun _ ↦ (1 : ℝ) := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp [hne, hne.symm]
    · simp; norm_num
  · have hhs : halfSpaceSigns 1 v = signVectors 1 := by
      ext e; simp only [mem_halfSpaceSigns_iff, dotProduct, Fin.sum_univ_one, heq, mul_zero,
        le_refl, and_true]
    have hp0 : (pickHalfSpace1 v 0).ofLp = fun _ ↦ (1 : ℝ) := by
      ext i; fin_cases i; simp [pickHalfSpace1_def, heq]
    have hp1 : (pickHalfSpace1 v 1).ofLp = fun _ ↦ (-1 : ℝ) := by
      ext i; fin_cases i; simp [pickHalfSpace1_def, heq]
    rw [hp0, hp1, hhs, ite_eq_left hd, card_signVectors]
    rcases hd_cases with rfl | rfl
    · have hne : (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ fun _ ↦ (1 : ℝ) := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp [hne]
    · have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ fun _ ↦ (-1 : ℝ) := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp [hne]
  · have hhs : halfSpaceSigns 1 v = {fun _ : Fin 1 ↦ (1 : ℝ)} := by
      ext e; simp only [mem_halfSpaceSigns_iff, Finset.mem_singleton, dotProduct, Fin.sum_univ_one]
      constructor
      · rintro ⟨he, hdot⟩
        rcases mem_signVectors_iff.mp he 0 with h | h
        · ext i; fin_cases i; exact h
        · rw [h] at hdot; linarith
      · rintro rfl; refine ⟨hs_pos, ?_⟩; dsimp only; linarith
    have hp0 : (pickHalfSpace1 v 0).ofLp = fun _ ↦ (1 : ℝ) := h_pos_eq.mpr hgt.le
    have hp1 : (pickHalfSpace1 v 1).ofLp = fun _ ↦ (1 : ℝ) := by
      ext i; fin_cases i; simp [pickHalfSpace1_def, hgt]
    rw [hp0, hp1, hhs]
    rcases hd_cases with rfl | rfl
    · simp; norm_num
    · have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ fun _ ↦ (-1 : ℝ) := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp [hne, hne.symm]

/-- Half-space support and exact uniform conditional distribution for `errataAssump2XiHat k`. -/
theorem errataAssump2_xiHat_supp_and_cond (k : ℕ) :
    (∀ᵐ ω ∂errataAssump2P,
        (errataAssump2XiHat k ω).ofLp ∈ halfSpaceSigns 1 (errataAssump2GProcess k ω)) ∧
      (∀ d ∈ signVectors 1,
        errataAssump2P[fun ω' ↦ if (errataAssump2XiHat k ω').ofLp = d then (1 : ℝ) else 0 |
          errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] =ᵐ[
          errataAssump2P]
        fun ω ↦ if d ∈ halfSpaceSigns 1 (errataAssump2GProcess k ω) then
          ((halfSpaceSigns 1 (errataAssump2GProcess k ω)).card : ℝ)⁻¹ else 0) := by
  refine ⟨ae_of_all _ fun ω ↦ (pickHalfSpace1_mem_and_avg k _).1 _ , fun d hd ↦ ?_⟩
  let S_g : Set (ℕ × Fin 3) := {p : ℕ × Fin 3 | p.1 < k} ∪ {(k, 0), (k, 1)}
  have hdisj : Disjoint {(k, (2 : Fin 3))} S_g := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rw [Set.mem_singleton_iff] at hp₁; subst hp₁
    rcases hp₂ with h | (h | h) <;> first | exact Nat.lt_irrefl k h | simp at h
  have hmg_le_Sg : errataAssump2Filt k ⊔
      MeasurableSpace.comap (errataAssump2GProcess k) inferInstance ≤
      TauCeti.Probability.blockSigma errataAssump2Coord S_g :=
    sup_le (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
      (errataAssump2_g_blockSigma k).measurable.comap_le
  have hSg_le : TauCeti.Probability.blockSigma errataAssump2Coord S_g ≤
      (inferInstance : MeasurableSpace ErrataAssump2Omega) :=
    TauCeti.Probability.blockSigma_le S_g fun p _ ↦ errata_pi_apply_meas p
  have hind_u : Indep (TauCeti.Probability.blockSigma errataAssump2Coord {(k, 2)})
      (errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance)
      errataAssump2P :=
    ProbabilityTheory.indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint errataAssump2Coord_iIndepFun
        errata_pi_apply_meas hdisj) le_rfl hmg_le_Sg
  have hB_meas : ∀ u : Fin (errataFactorCard (k, 2)),
      StronglyMeasurable[TauCeti.Probability.blockSigma errataAssump2Coord {(k, 2)}]
        (fun ω' : ErrataAssump2Omega ↦ if ω' (k, 2) = u then (1 : ℝ) else 0) := fun u ↦ by
    have hu := TauCeti.Probability.measurable_blockSigma_of_mem (Z := errataAssump2Coord)
      (S := {(k, (2 : Fin 3))}) (Set.mem_singleton _)
    exact (Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const
      measurable_const).stronglyMeasurable
  have hB_int : ∀ u : Fin (errataFactorCard (k, 2)),
      Integrable (fun ω' : ErrataAssump2Omega ↦ if ω' (k, 2) = u then (1 : ℝ) else 0)
        errataAssump2P := fun u ↦
    Integrable.of_bound
      ((hB_meas u).mono (TauCeti.Probability.blockSigma_le _
        fun p _ ↦ errata_pi_apply_meas p)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  have hB_int_val : ∀ u : Fin (errataFactorCard (k, 2)),
      ∫ ω' : ErrataAssump2Omega, (if ω' (k, 2) = u then (1 : ℝ) else 0) ∂errataAssump2P =
        (1 / 2 : ℝ) := fun u ↦ by
    have heval : errataAssump2P.map (fun ω' : ErrataAssump2Omega ↦ ω' (k, 2)) =
        errataCoordMeas (k, 2) := by
      rw [errataAssump2P_def]; exact Measure.infinitePi_map_eval errataCoordMeas (k, 2)
    have hm_ind :
        Measurable (fun x : Fin (errataFactorCard (k, 2)) ↦ if x = u then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    have hid :
        ∫ ω' : ErrataAssump2Omega, (if ω' (k, 2) = u then (1 : ℝ) else 0) ∂errataAssump2P =
        ∫ x : Fin (errataFactorCard (k, 2)), (if x = u then (1 : ℝ) else 0)
          ∂(errataAssump2P.map fun ω' : ErrataAssump2Omega ↦ ω' (k, 2)) :=
      (integral_map (errata_pi_apply_meas (k, 2)).aemeasurable
        hm_ind.stronglyMeasurable.aestronglyMeasurable).symm
    have hcard : (Fintype.card (Fin (errataFactorCard (k, 2))) : ℝ) = 2 := by
      simp [errataFactorCard_def]
    rw [hid, heval, errataCoordMeas_def, TauCeti.Probability.integral_uniformOn_univ, hcard,
      smul_eq_mul]
    simp [one_div]
  have hdecomp : (fun ω' : ErrataAssump2Omega ↦
        if (errataAssump2XiHat k ω').ofLp = d then (1 : ℝ) else 0) =
      fun ω' ↦ ∑ u : Fin (errataFactorCard (k, 2)),
        (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
          (if ω' (k, 2) = u then (1 : ℝ) else 0) := funext fun ω' ↦ by
    simp only [errataAssump2XiHat_def, mul_ite, mul_one, mul_zero]
    symm
    refine (Finset.sum_eq_single (ω' (k, 2)) (fun _ _ hne ↦ by simp [hne.symm])
      (by simp)).trans ?_
    rw [ite_eq_left rfl]; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hA_meas : ∀ u : Fin (errataFactorCard (k, 2)),
      StronglyMeasurable[errataAssump2Filt k ⊔
        MeasurableSpace.comap (errataAssump2GProcess k) inferInstance]
        (fun ω' ↦ if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then
          (1 : ℝ) else 0) := fun u ↦ by
    have hg_m : Measurable[errataAssump2Filt k ⊔
        MeasurableSpace.comap (errataAssump2GProcess k) inferInstance]
        (errataAssump2GProcess k) :=
      measurable_iff_comap_le.mpr le_sup_right
    have hcomp : Measurable[errataAssump2Filt k ⊔
        MeasurableSpace.comap (errataAssump2GProcess k) inferInstance]
        (fun ω' ↦ (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp) :=
      ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pickHalfSpace1 u.val)).comp hg_m
    exact (Measurable.ite (measurableSet_eq_fun hcomp measurable_const) measurable_const
      measurable_const).stronglyMeasurable
  have hterm_int : ∀ u : Fin (errataFactorCard (k, 2)),
      Integrable (fun ω' : ErrataAssump2Omega ↦
        (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
          (if ω' (k, 2) = u then (1 : ℝ) else 0)) errataAssump2P := fun u ↦
    Integrable.of_bound
      (((hA_meas u).mono (hmg_le_Sg.trans hSg_le)).mul
        ((hB_meas u).mono (TauCeti.Probability.blockSigma_le _
          fun p _ ↦ errata_pi_apply_meas p))).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  have hce_sum : errataAssump2P[fun ω' : ErrataAssump2Omega ↦
        ∑ u : Fin (errataFactorCard (k, 2)),
          (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 2) = u then (1 : ℝ) else 0) |
        errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] =ᵐ[
        errataAssump2P]
      fun ω ↦ ∑ u : Fin (errataFactorCard (k, 2)), errataAssump2P[fun ω' : ErrataAssump2Omega ↦
        (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
          (if ω' (k, 2) = u then (1 : ℝ) else 0) |
        errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω := by
    have haux : ∀ S : Finset (Fin (errataFactorCard (k, 2))),
        Integrable (fun ω' : ErrataAssump2Omega ↦ ∑ u ∈ S,
          (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 2) = u then (1 : ℝ) else 0)) errataAssump2P ∧
        errataAssump2P[fun ω' : ErrataAssump2Omega ↦ ∑ u ∈ S,
          (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 2) = u then (1 : ℝ) else 0) |
          errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] =ᵐ[
          errataAssump2P]
        fun ω ↦ ∑ u ∈ S, errataAssump2P[fun ω' : ErrataAssump2Omega ↦
          (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 2) = u then (1 : ℝ) else 0) |
          errataAssump2Filt k ⊔
            MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨integrable_zero _ _ errataAssump2P, EventuallyEq.of_eq condExp_zero⟩
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ⟨(hterm_int a).add ih.1, ?_⟩
        have hadd := condExp_add (hterm_int a) ih.1
          (errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance)
        filter_upwards [hadd, ih.2] with ω h1 h2
        change errataAssump2P[(fun ω' ↦ (if (pickHalfSpace1 (errataAssump2GProcess k ω')
              a.val).ofLp = d then (1 : ℝ) else 0) * (if ω' (k, 2) = a then (1 : ℝ) else 0)) +
            (fun ω' ↦ ∑ u ∈ s, (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d
              then (1 : ℝ) else 0) * (if ω' (k, 2) = u then (1 : ℝ) else 0)) |
            errataAssump2Filt k ⊔
              MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω = _
        rw [h1]
        change errataAssump2P[fun ω' ↦ (if (pickHalfSpace1 (errataAssump2GProcess k ω')
              a.val).ofLp = d then (1 : ℝ) else 0) * (if ω' (k, 2) = a then (1 : ℝ) else 0) |
            errataAssump2Filt k ⊔
              MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω +
            errataAssump2P[fun ω' ↦ ∑ u ∈ s,
              (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then
                (1 : ℝ) else 0) * (if ω' (k, 2) = u then (1 : ℝ) else 0) |
              errataAssump2Filt k ⊔
                MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω = _
        rw [h2]
    exact (haux Finset.univ).2
  have hterm_ce : ∀ u : Fin (errataFactorCard (k, 2)),
      errataAssump2P[fun ω' : ErrataAssump2Omega ↦
        (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
          (if ω' (k, 2) = u then (1 : ℝ) else 0) |
        errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] =ᵐ[
        errataAssump2P]
      fun ω ↦ (if (pickHalfSpace1 (errataAssump2GProcess k ω) u.val).ofLp = d then
        (1 : ℝ) else 0) * (1 / 2 : ℝ) := fun u ↦ by
    have hp := condExp_mul_of_stronglyMeasurable_left (hA_meas u) (hterm_int u) (hB_int u)
    have hi := condExp_indep_eq
      (TauCeti.Probability.blockSigma_le _ fun p _ ↦ errata_pi_apply_meas p)
      (hmg_le_Sg.trans hSg_le) (hB_meas u) hind_u
    filter_upwards [hp, hi] with ω h1 h2
    change errataAssump2P[(fun ω' ↦ if (pickHalfSpace1 (errataAssump2GProcess k ω')
          u.val).ofLp = d then (1 : ℝ) else 0) * (fun ω' ↦ if ω' (k, 2) = u then (1 : ℝ) else 0) |
        errataAssump2Filt k ⊔
          MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω = _
    rw [h1]
    change (if (pickHalfSpace1 (errataAssump2GProcess k ω) u.val).ofLp = d then (1 : ℝ) else 0) *
      errataAssump2P[fun ω' ↦ if ω' (k, 2) = u then (1 : ℝ) else 0 |
        errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω = _
    rw [h2, hB_int_val u]
  filter_upwards [hce_sum, ae_all_iff.mpr hterm_ce] with ω hsum hterm
  rw [hdecomp, hsum]
  calc ∑ u : Fin (errataFactorCard (k, 2)), errataAssump2P[fun ω' ↦
          (if (pickHalfSpace1 (errataAssump2GProcess k ω') u.val).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 2) = u then (1 : ℝ) else 0) |
          errataAssump2Filt k ⊔
            MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] ω
      = ∑ u : Fin (errataFactorCard (k, 2)),
          (if (pickHalfSpace1 (errataAssump2GProcess k ω) u.val).ofLp = d then (1 : ℝ) else 0) *
            (1 / 2 : ℝ) := Finset.sum_congr rfl fun u _ ↦ hterm u
    _ = if d ∈ halfSpaceSigns 1 (errataAssump2GProcess k ω) then
          ((halfSpaceSigns 1 (errataAssump2GProcess k ω)).card : ℝ)⁻¹ else 0 :=
        (pickHalfSpace1_mem_and_avg k (errataAssump2GProcess k ω)).2 d hd

end Papers.arxiv_2203_03075
