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

public import Papers.arxiv_2203_03075.ErrataAssump2Cond

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Counterexample to Replacing Assumption 2' by Assumption 2 in Proposition 2

Using the 1-dimensional rare-spike SPSA1-A model and conditional moment laws constructed in
`Papers/arxiv_2203_03075/ErrataAssump2Model.lean` and
`Papers/arxiv_2203_03075/ErrataAssump2Cond.lean` (`errataLogCoshF x = log (cosh (x 0))` on
`EuclideanSpace ℝ (Fin 1)` with noise `ε_k^+` taking values `±√(k+1)` with probability `1/(k+1)`
and `±1` otherwise), this file proves that **all** standing assumptions of Proposition 2
(, `SPSA1-A-arxiv.tex`, L346) hold when Assumption 2' is
literally replaced by Assumption 2, including `x̂_k → 0` a.s. (Proposition 1),
`E[(ε_k^+ - ε_k^-)² | ℱ_k] = 2 - 1/(k+1) → 2`, and equicontinuous conditional noise variance
(`HasEquicontinuousSpsaCondVar`), while **both** Assumption 2' (`HasBoundedSpsaNoiseMoment`)
**and** Fabian's unconditional Lindeberg condition `(2.2.3)` (`SPSA1-A-arxiv.tex`, L712) fail.

## Main declarations

* `Papers.arxiv_2203_03075.errataAssump2_hasBoundedSpsaNoise`,
  `Papers.arxiv_2203_03075.errataAssump2_isBoundedAndVisitsBasinIO`,
  `Papers.arxiv_2203_03075.errataAssump2_hasUniformThirdDeriv`,
  `Papers.arxiv_2203_03075.errataAssump2_tendsto_ae`: Assumption 2 (`L²`-boundedness),
  Robbins–Siegmund trajectory boundedness, uniform `C³` regularity, and Proposition 1 convergence.
* `Papers.arxiv_2203_03075.errataAssump2_not_hasBoundedSpsaNoiseMoment`,
  `Papers.arxiv_2203_03075.errataAssump2_not_lindeberg`: refutations of Assumption 2' and
  Fabian's Lindeberg condition `(2.2.3)` at `r = 1 / 4`.
* `Papers.arxiv_2203_03075.assump2_replacement_counterexample`: joint bundle of all Proposition 2
  hypotheses under the Assumption 2 replacement together with Proposition 1 convergence and both
  refutations.

## Source correspondence

* Section 2.2, Assumption 2' (, L338–341), Proposition 2 (, L346),
  and Appendix D `(2.2.3)` (L710–722) in `SPSA1-A-arxiv.tex`
  (`arXiv:2203.03075v1`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2203_03075

/-! ### 1. Per-Step Bounds, `L²` Stability, Assumption 2, and Proposition 1 -/

private lemma errataAssump2Xi_mem_and_norm (k : ℕ) (ω : ErrataAssump2Omega) :
    (errataAssump2Xi k ω).ofLp ∈ signVectors 1 ∧ ‖errataAssump2Xi k ω‖ = 1 := by
  have hmem : (errataAssump2Xi k ω).ofLp ∈ signVectors 1 := mem_signVectors_iff.mpr fun i ↦ by
    fin_cases i; simp only [errataAssump2Xi_def, WithLp.ofLp_toLp]
    split_ifs <;> simp
  exact ⟨hmem, by simpa using norm_toLp_signVectors hmem⟩

private lemma norm_errataAssump2GHat_le (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (ω : ErrataAssump2Omega) :
    ‖errataAssump2GHat x k ω‖ ≤ 1 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) := by
  have hc_pos := errataAssump2C_pos k
  have hxi := errataAssump2Xi_mem_and_norm k ω
  have hsmul : errataAssump2GHat x k ω =
      (((errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) -
        errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω)) +
        errataAssump2EpsPlus k ω) / (2 * errataAssump2C k)) • errataAssump2Xi k ω := by
    rw [errataAssump2GHat_def, spsaGradEst_eq_smul _ _ _ (mem_signVectors_iff.mp hxi.1)]
    congr 1; simp [errataAssump2EpsMinus_def]; ring
  have hlip : |errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) -
      errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω)| ≤ 2 * errataAssump2C k := by
    have hdist := errataLogCoshF_lipschitz.dist_le_mul
      (x + errataAssump2C k • errataAssump2Xi k ω) (x - errataAssump2C k • errataAssump2Xi k ω)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      show (x + errataAssump2C k • errataAssump2Xi k ω) -
        (x - errataAssump2C k • errataAssump2Xi k ω) =
        (2 * errataAssump2C k) • errataAssump2Xi k ω by module,
      norm_smul, Real.norm_of_nonneg (by positivity), hxi.2, mul_one] at hdist
    exact hdist
  rw [hsmul, norm_smul, Real.norm_eq_abs, hxi.2, mul_one, abs_div,
    abs_of_pos (by positivity : 0 < 2 * errataAssump2C k)]
  calc |(errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) -
          errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω)) +
          errataAssump2EpsPlus k ω| / (2 * errataAssump2C k)
      ≤ (|errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) -
          errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω)| +
          |errataAssump2EpsPlus k ω|) / (2 * errataAssump2C k) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ ≤ (2 * errataAssump2C k + |errataAssump2EpsPlus k ω|) / (2 * errataAssump2C k) := by gcongr
    _ = 1 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) := by
        field_simp [hc_pos.ne']

private lemma norm_errataAssump2XHat_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖errataAssump2XHat k ω‖ ≤ M := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨M, hM, hk_le⟩ := ih
    have hc_pos := errataAssump2C_pos k
    have ha_nn := (errataAssump2A_pos k).le
    refine ⟨M + errataAssump2A k * (2 + Real.sqrt (k + 1) / (2 * errataAssump2C k)),
      by positivity, fun ω ↦ ?_⟩
    have hrho := spsa1ARhoK_nonneg (errataAssump2GProcess k ω)
    have hinv_le : (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    have hinv_nn : 0 ≤ (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹ :=
      inv_nonneg.mpr (by linarith)
    have hxiHat_norm : ‖errataAssump2XiHat k ω‖ = 1 := by
      have hmem := (mem_halfSpaceSigns_iff.mp
        ((pickHalfSpace1_mem_and_avg k (errataAssump2GProcess k ω)).1 (ω (k, 2)).val)).1
      simpa [errataAssump2XiHat_def] using norm_toLp_signVectors hmem
    have hdir_le : ‖spsa1ADir (errataAssump2GProcess k ω) (errataAssump2XiHat k ω)‖ ≤
        2 + Real.sqrt (k + 1) / (2 * errataAssump2C k) := by
      rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg hinv_nn]
      refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ((norm_add_le _ _).trans ?_)
      rw [hxiHat_norm]
      have hg := norm_errataAssump2GHat_le (errataAssump2XHat k ω) k ω
      rw [← errataAssump2GProcess_def] at hg
      have hep : |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) ≤
          Real.sqrt (k + 1) / (2 * errataAssump2C k) :=
        div_le_div_of_nonneg_right (abs_errataAssump2EpsPlus_le k ω) (by positivity)
      linarith
    change ‖spsa1AStep (errataAssump2XHat k ω) (errataAssump2GProcess k ω)
      (errataAssump2XiHat k ω) (errataAssump2A k)‖ ≤ _
    rw [spsa1AStep_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha_nn]
    exact add_le_add (hk_le ω) (mul_le_mul_of_nonneg_left hdir_le ha_nn)

private lemma integrable_errataAssump2XHat_norm_sq (k : ℕ) :
    Integrable (fun ω ↦ ‖errataAssump2XHat k ω‖ ^ 2) errataAssump2P := by
  obtain ⟨Mk, _, hMk⟩ := norm_errataAssump2XHat_le k
  exact Integrable.of_bound
    (((errataAssump2_adapted.1 k).norm.pow 2).mono
      (errataAssump2Filt.le k)).aestronglyMeasurable (Mk ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMk ω) 2)

private lemma integrable_errataAssump2F_plus (k : ℕ) :
    Integrable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω +
      errataAssump2C k • errataAssump2Xi k ω)) errataAssump2P := by
  obtain ⟨M, _, hM⟩ := norm_errataAssump2XHat_le k
  have hm : Measurable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω +
      errataAssump2C k • errataAssump2Xi k ω)) :=
    errataLogCoshF_measurable.comp
      (((errataAssump2_adapted.1 k).mono (errataAssump2Filt.le k)).measurable.add
        ((errataAssump2_adapted.2.2.2.1 k).const_smul (errataAssump2C k)))
  refine Integrable.of_bound hm.aestronglyMeasurable (M + 1 / 2) (ae_of_all _ fun ω ↦ ?_)
  have hnb := errataLogCoshF_nonneg_and_le_norm
    (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω)
  rw [Real.norm_of_nonneg hnb.1]
  refine hnb.2.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg (errataAssump2C_pos k).le,
    (errataAssump2Xi_mem_and_norm k ω).2, mul_one]
  exact add_le_add (hM ω) (errataAssump2C_le_half k)

private lemma integrable_errataAssump2F_minus (k : ℕ) :
    Integrable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω -
      errataAssump2C k • errataAssump2Xi k ω)) errataAssump2P := by
  obtain ⟨M, _, hM⟩ := norm_errataAssump2XHat_le k
  have hm : Measurable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω -
      errataAssump2C k • errataAssump2Xi k ω)) :=
    errataLogCoshF_measurable.comp
      (((errataAssump2_adapted.1 k).mono (errataAssump2Filt.le k)).measurable.sub
        ((errataAssump2_adapted.2.2.2.1 k).const_smul (errataAssump2C k)))
  refine Integrable.of_bound hm.aestronglyMeasurable (M + 1 / 2) (ae_of_all _ fun ω ↦ ?_)
  have hnb := errataLogCoshF_nonneg_and_le_norm
    (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)
  rw [Real.norm_of_nonneg hnb.1]
  refine hnb.2.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg (errataAssump2C_pos k).le,
    (errataAssump2Xi_mem_and_norm k ω).2, mul_one]
  exact add_le_add (hM ω) (errataAssump2C_le_half k)

private lemma integrable_errataAssump2EpsPlus (k : ℕ) :
    Integrable (errataAssump2EpsPlus k) errataAssump2P :=
  Integrable.of_bound (errataAssump2_adapted.2.2.2.2.1 k).aestronglyMeasurable (Real.sqrt (k + 1))
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_errataAssump2EpsPlus_le k ω)

private lemma integrable_errataAssump2EpsPlus_sq (k : ℕ) :
    Integrable (fun ω ↦ errataAssump2EpsPlus k ω ^ 2) errataAssump2P :=
  Integrable.of_bound ((errataAssump2_adapted.2.2.2.2.1 k).pow_const 2).aestronglyMeasurable
    ((k : ℝ) + 1) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_errataAssump2EpsPlus_le k ω) 2).trans_eq
        (Real.sq_sqrt (by positivity)))

private lemma errataAssump2_isMartingaleDifference :
    IsMartingaleDifference
      (spsaNoise errataAssump2P errataAssump2XHat errataAssump2GProcess errataAssump2XiHat)
      errataAssump2Filt errataAssump2P :=
  isMartingaleDifference_spsaNoise errataLogCoshF_measurable errataAssump2_adapted.1
    errataAssump2_adapted.2.1 errataAssump2_adapted.2.2.2.1 errataAssump2_xi_indep
    errataAssump2_xi_law integrable_errataAssump2F_plus integrable_errataAssump2F_minus
    integrable_errataAssump2EpsPlus (fun _ ↦ integrable_zero _ _ _)
    (fun k ↦ (errataAssump2_eps_condExp k).1) (fun _ _ ↦ rfl) errataAssump2_adapted.2.2.1
    (fun k ↦ (errataAssump2_xiHat_supp_and_cond k).1)
    (fun k ↦ (errataAssump2_xiHat_supp_and_cond k).2)

private lemma spsaDetGradAvg_errataLogCoshF {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spsaDetGradAvg errataLogCoshF c x = WithLp.toLp 2
      ![(Real.log (Real.cosh (x 0 + c)) - Real.log (Real.cosh (x 0 - c))) / (2 * c)] := by
  let d0 : Fin 1 → ℝ := fun _ ↦ 1
  let d1 : Fin 1 → ℝ := fun _ ↦ -1
  have hset : signVectors 1 = {d0, d1} := by
    ext d; simp only [mem_signVectors_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      rcases hd 0 with h | h
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl) i <;> simp [d0, d1]
  have hne : d0 ∉ ({d1} : Finset (Fin 1 → ℝ)) := by
    simp only [Finset.mem_singleton]
    intro h
    have h0 := congrFun h 0
    simp only [d0, d1] at h0
    norm_num at h0
  rw [spsaDetGradAvg_def, hset, Finset.sum_insert hne, Finset.sum_singleton]
  ext i; fin_cases i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    Matrix.cons_val_fin_one]
  have hp0 : (x + c • WithLp.toLp 2 d0) 0 = x 0 + c := by simp [d0]
  have hm0 : (x - c • WithLp.toLp 2 d0) 0 = x 0 - c := by simp [d0]
  have hp1 : (x + c • WithLp.toLp 2 d1) 0 = x 0 - c := by simp [d1, sub_eq_add_neg]
  have hm1 : (x - c • WithLp.toLp 2 d1) 0 = x 0 + c := by simp [d1, sub_eq_add_neg]
  simp only [errataLogCoshF_def, hp0, hm0, hp1, hm1, d0, d1]
  field_simp [hc.ne']; ring

private lemma errataDetGradAvg_props {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ ⟪x, spsaDetGradAvg errataLogCoshF c x⟫_ℝ ∧
      ‖spsaDetGradAvg errataLogCoshF c x‖ ≤ 1 := by
  rw [spsaDetGradAvg_errataLogCoshF hc x]
  have hmono := errataLogCosh_mono_diff (x 0) c hc.le
  have hlip : |Real.log (Real.cosh (x 0 + c)) - Real.log (Real.cosh (x 0 - c))| ≤ 2 * c := by
    have h := errataLogCoshF_lipschitz.dist_le_mul (WithLp.toLp 2 ![x 0 + c])
      (WithLp.toLp 2 ![x 0 - c])
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq] at h
    have hnorm : Real.sqrt (∑ i : Fin 1, ‖(WithLp.toLp 2 ![x 0 + c] -
        WithLp.toLp 2 ![x 0 - c]) i‖ ^ 2) = 2 * c := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Matrix.cons_val_zero,
        show (x 0 + c) - (x 0 - c) = 2 * c by ring, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)]
      exact Real.sqrt_sq (by positivity)
    rwa [hnorm] at h
  refine ⟨?_, ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero, Finset.sum_singleton]
    rw [mul_comm, ← mul_div_assoc]
    exact div_nonneg hmono (by positivity)
  · rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.cons_val_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * c)]
    rw [Real.sqrt_sq (by positivity)]
    exact (div_le_one (by positivity)).mpr hlip

private noncomputable def errataAStep (k : ℕ) (ω : ErrataAssump2Omega) :
    EuclideanSpace ℝ (Fin 1) :=
  errataAssump2XHat k ω - errataAssump2A k • spsaDetGradAvg errataLogCoshF (errataAssump2C k)
    (errataAssump2XHat k ω)

private noncomputable def errataBStep (k : ℕ) (ω : ErrataAssump2Omega) :
    EuclideanSpace ℝ (Fin 1) :=
  -(errataAssump2A k) • spsaNoise errataAssump2P errataAssump2XHat errataAssump2GProcess
    errataAssump2XiHat k ω

private lemma errataAStep_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[errataAssump2Filt k] (errataAStep k) := by
  have hx := errataAssump2_adapted.1 k
  have hdet : Measurable (spsaDetGradAvg errataLogCoshF (errataAssump2C k)) := by
    change Measurable fun x ↦ spsaDetGradAvg errataLogCoshF (errataAssump2C k) x
    simp_rw [spsaDetGradAvg_def]
    refine Measurable.const_smul
      (Finset.measurable_sum (M := EuclideanSpace ℝ (Fin 1)) (signVectors 1) fun d _ ↦ ?_)
      ((2 ^ 1 : ℝ)⁻¹)
    exact (((errataLogCoshF_measurable.comp
        ((measurable_id (α := EuclideanSpace ℝ (Fin 1))).add measurable_const)).sub
      (errataLogCoshF_measurable.comp
        ((measurable_id (α := EuclideanSpace ℝ (Fin 1))).sub measurable_const))).div_const
      (2 * errataAssump2C k)).smul_const (WithLp.toLp 2 d)
  exact hx.sub (((hdet.comp hx.measurable).stronglyMeasurable).const_smul (errataAssump2A k))

private lemma errata_ae_xHat_succ_eq (k : ℕ) :
    errataAssump2XHat (k + 1) =ᵐ[errataAssump2P]
      fun ω ↦ errataAStep k ω + errataBStep k ω := by
  have hg_m := ((errataAssump2_adapted.2.1 k).mono (errataAssump2Filt.le (k + 1))).measurable
  have hg_int := integrable_spsaGradEst k hg_m
    (ae_mem_signVectors_of_map_eq (errataAssump2_adapted.2.2.2.1 k) (errataAssump2_xi_law k))
    (integrable_errataAssump2F_plus k) (integrable_errataAssump2F_minus k)
    (integrable_errataAssump2EpsPlus k) (integrable_zero _ _ _) (fun _ ↦ rfl)
  have hbias := spsaBias_ae_eq_detGradAvg errataLogCoshF_measurable k
    (errataAssump2_adapted.1 k) hg_m hg_int (errataAssump2_adapted.2.2.2.1 k)
    (errataAssump2_xi_indep k) (errataAssump2_xi_law k) (integrable_errataAssump2F_plus k)
    (integrable_errataAssump2F_minus k) (integrable_errataAssump2EpsPlus k)
    (integrable_zero _ _ _ : Integrable (errataAssump2EpsMinus k) errataAssump2P)
    (errataAssump2_eps_condExp k).1 (fun _ ↦ rfl)
    ((errataAssump2_adapted.2.2.1 k).mono (errataAssump2Filt.le (k + 1)))
    (errataAssump2_xiHat_supp_and_cond k).1 (errataAssump2_xiHat_supp_and_cond k).2
  filter_upwards [hbias] with ω hω
  change spsa1AStep (errataAssump2XHat k ω) (errataAssump2GProcess k ω)
    (errataAssump2XiHat k ω) (errataAssump2A k) = _
  rw [spsa1AStep_decomposition errataLogCoshF errataAssump2P errataAssump2A errataAssump2XHat
    errataAssump2GProcess errataAssump2XiHat k ω, hω]
  dsimp only [errataAStep, errataBStep]
  module

private lemma errata_ae_condExp_dir_eq_detGradAvg (k : ℕ) :
    errataAssump2P[fun ω' ↦ spsa1ADir (errataAssump2GProcess k ω') (errataAssump2XiHat k ω') |
      MeasurableSpace.comap (errataAssump2XHat k) inferInstance] =ᵐ[errataAssump2P]
      fun ω ↦ spsaDetGradAvg errataLogCoshF (errataAssump2C k) (errataAssump2XHat k ω) := by
  have hg_m := ((errataAssump2_adapted.2.1 k).mono (errataAssump2Filt.le (k + 1))).measurable
  have hg_int := integrable_spsaGradEst k hg_m
    (ae_mem_signVectors_of_map_eq (errataAssump2_adapted.2.2.2.1 k) (errataAssump2_xi_law k))
    (integrable_errataAssump2F_plus k) (integrable_errataAssump2F_minus k)
    (integrable_errataAssump2EpsPlus k) (integrable_zero _ _ _) (fun _ ↦ rfl)
  exact (condExp_dir_given_xHat_eq_detGradAvg errataLogCoshF_measurable k
    (errataAssump2_adapted.1 k) hg_m hg_int (errataAssump2_adapted.2.2.2.1 k)
    (errataAssump2_xi_indep k) (errataAssump2_xi_law k) (integrable_errataAssump2F_plus k)
    (integrable_errataAssump2F_minus k) (integrable_errataAssump2EpsPlus k)
    (integrable_zero _ _ _ : Integrable (errataAssump2EpsMinus k) errataAssump2P)
    (errataAssump2_eps_condExp k).1 (fun _ ↦ rfl)
    ((errataAssump2_adapted.2.2.1 k).mono (errataAssump2Filt.le (k + 1)))
    (errataAssump2_xiHat_supp_and_cond k).1 (errataAssump2_xiHat_supp_and_cond k).2).2

private lemma errata_norm_spsa1ADir_le (k : ℕ) (ω : ErrataAssump2Omega) :
    ‖spsa1ADir (errataAssump2GProcess k ω) (errataAssump2XiHat k ω)‖ ≤
      2 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) := by
  have hrho := spsa1ARhoK_nonneg (errataAssump2GProcess k ω)
  have hinv_le : (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  have hinv_nn : 0 ≤ (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hxiHat_norm : ‖errataAssump2XiHat k ω‖ = 1 := by
    have hmem := (mem_halfSpaceSigns_iff.mp
      ((pickHalfSpace1_mem_and_avg k (errataAssump2GProcess k ω)).1 (ω (k, 2)).val)).1
    simpa [errataAssump2XiHat_def] using norm_toLp_signVectors hmem
  rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg hinv_nn]
  refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ((norm_add_le _ _).trans ?_)
  rw [hxiHat_norm]
  have hg := norm_errataAssump2GHat_le (errataAssump2XHat k ω) k ω
  rw [← errataAssump2GProcess_def] at hg
  linarith [hg]

private lemma errata_xHat_sq_condExp_le (k : ℕ) :
    errataAssump2P[fun ω ↦ ‖errataAssump2XHat (k + 1) ω‖ ^ 2 | errataAssump2Filt k] ≤ᵐ[
        errataAssump2P]
      fun ω ↦ ‖errataAssump2XHat k ω‖ ^ 2 +
        (19 * errataAssump2A k ^ 2 + (errataAssump2A k / errataAssump2C k) ^ 2) := by
  have hmd := errataAssump2_isMartingaleDifference
  obtain ⟨M, _, hM⟩ := norm_errataAssump2XHat_le k
  obtain ⟨M1, _, hM1⟩ := norm_errataAssump2XHat_le (k + 1)
  have ha_pos := errataAssump2A_pos k
  have hc_pos := errataAssump2C_pos k
  have hdet_bdd : ∀ ω, ‖spsaDetGradAvg errataLogCoshF (errataAssump2C k) (errataAssump2XHat k ω)‖ ≤
      1 := fun ω ↦ (errataDetGradAvg_props hc_pos _).2
  have hA_bdd : ∀ ω, ‖errataAStep k ω‖ ≤ M + errataAssump2A k := fun ω ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
    exact add_le_add (hM ω) (mul_le_of_le_one_right ha_pos.le (hdet_bdd ω))
  have hA_sq_bdd : ∀ ω, ‖errataAStep k ω‖ ^ 2 ≤
      ‖errataAssump2XHat k ω‖ ^ 2 + errataAssump2A k ^ 2 := fun ω ↦ by
      rw [errataAStep, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ha_pos.le, mul_pow]
      have hin := mul_nonneg (by positivity : 0 ≤ 2 * errataAssump2A k)
        (errataDetGradAvg_props hc_pos (errataAssump2XHat k ω)).1
      have hsq : errataAssump2A k ^ 2 *
          ‖spsaDetGradAvg errataLogCoshF (errataAssump2C k) (errataAssump2XHat k ω)‖ ^ 2 ≤
          errataAssump2A k ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hdet_bdd ω)) (sq_nonneg _)
      linarith
  have hB_ae_sq : (fun ω ↦ ‖errataBStep k ω‖ ^ 2) ≤ᵐ[errataAssump2P]
      fun ω ↦ 18 * errataAssump2A k ^ 2 +
        (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * errataAssump2EpsPlus k ω ^ 2 := by
    filter_upwards [errata_ae_condExp_dir_eq_detGradAvg k] with ω hce
    have hnoise_le : ‖spsaNoise errataAssump2P errataAssump2XHat errataAssump2GProcess
        errataAssump2XiHat k ω‖ ≤ 3 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) := by
      rw [spsaNoise_def, hce]
      refine (norm_sub_le _ _).trans ?_
      linarith [errata_norm_spsa1ADir_le k ω, hdet_bdd ω]
    have hB_le : ‖errataBStep k ω‖ ≤
        errataAssump2A k * (3 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k)) := by
      rw [errataBStep, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha_pos.le]
      exact mul_le_mul_of_nonneg_left hnoise_le ha_pos.le
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hB_le 2
    have h2 : (errataAssump2A k * (3 + |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k))) ^ 2 ≤
        2 * (3 * errataAssump2A k) ^ 2 +
          2 * (errataAssump2A k * (|errataAssump2EpsPlus k ω| / (2 * errataAssump2C k))) ^ 2 := by
      rw [mul_add]
      nlinarith [sq_nonneg (3 * errataAssump2A k -
        errataAssump2A k * (|errataAssump2EpsPlus k ω| / (2 * errataAssump2C k)))]
    refine (h1.trans h2).trans_eq ?_
    simp only [mul_pow, div_pow, sq_abs]
    field_simp [hc_pos.ne']; ring
  have hB_meas : Measurable (errataBStep k) :=
    ((isMartingaleDifference_iff.mp hmd).1 k |>.mono (errataAssump2Filt.le (k + 1))).measurable
      |>.const_smul (-(errataAssump2A k))
  have hB_ae_bdd : ∀ᵐ ω ∂errataAssump2P,
      ‖errataBStep k ω‖ ≤ errataAssump2A k * (3 + Real.sqrt (k + 1) / (2 * errataAssump2C k)) := by
    filter_upwards [errata_ae_condExp_dir_eq_detGradAvg k] with ω hce
    rw [errataBStep, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha_pos.le, spsaNoise_def,
      hce]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha_pos.le
    have hep := div_le_div_of_nonneg_right (abs_errataAssump2EpsPlus_le k ω)
      (by positivity : 0 ≤ 2 * errataAssump2C k)
    linarith [errata_norm_spsa1ADir_le k ω, hdet_bdd ω]
  have hB_int : Integrable (errataBStep k) errataAssump2P :=
    Integrable.of_bound hB_meas.aestronglyMeasurable
      (errataAssump2A k * (3 + Real.sqrt (k + 1) / (2 * errataAssump2C k))) hB_ae_bdd
  have hB_ce0 : errataAssump2P[errataBStep k | errataAssump2Filt k] =ᵐ[errataAssump2P] 0 := by
    have hsm := condExp_smul (-(errataAssump2A k))
      (spsaNoise errataAssump2P errataAssump2XHat errataAssump2GProcess errataAssump2XiHat k)
      (errataAssump2Filt k) (μ := errataAssump2P)
    filter_upwards [hsm, (isMartingaleDifference_iff.mp hmd).2.2 k] with ω h1 h2
    change errataAssump2P[-(errataAssump2A k) • spsaNoise errataAssump2P errataAssump2XHat
      errataAssump2GProcess errataAssump2XiHat k | errataAssump2Filt k] ω = 0
    rw [h1]
    change -(errataAssump2A k) • errataAssump2P[spsaNoise errataAssump2P errataAssump2XHat
      errataAssump2GProcess errataAssump2XiHat k | errataAssump2Filt k] ω = 0
    rw [h2, Pi.zero_apply, smul_zero]
  let MB := errataAssump2A k * (3 + Real.sqrt (k + 1) / (2 * errataAssump2C k))
  have hcross_eq : (fun ω ↦ 2 * ⟪errataAStep k ω, errataBStep k ω⟫_ℝ) =
      fun ω ↦ (2 * errataAStep k ω 0) * errataBStep k ω 0 := funext fun ω ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
    ring
  have hA0_sm : StronglyMeasurable[errataAssump2Filt k] (fun ω ↦ 2 * errataAStep k ω 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable
      (errataAStep_stronglyMeasurable k)).const_mul 2
  have hB0_meas : Measurable (fun ω ↦ errataBStep k ω 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp hB_meas
  have hB0_int : Integrable (fun ω ↦ errataBStep k ω 0) errataAssump2P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.integrable_comp hB_int
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪errataAStep k ω, errataBStep k ω⟫_ℝ)
      errataAssump2P := by
    rw [hcross_eq]
    refine Integrable.of_bound
      (((hA0_sm.mono (errataAssump2Filt.le k)).measurable.mul hB0_meas).aestronglyMeasurable)
      ((2 * (M + errataAssump2A k)) * MB) ?_
    filter_upwards [hB_ae_bdd] with ω hBω
    have ha0 : |2 * errataAStep k ω 0| ≤ 2 * (M + errataAssump2A k) := by
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ 0).trans (hA_bdd ω)) two_pos.le
    have hb0 : |errataBStep k ω 0| ≤ MB := (PiLp.norm_apply_le _ 0).trans hBω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ha0 hb0 (abs_nonneg _) (by positivity)
  have hcross_ce0 : errataAssump2P[fun ω ↦ 2 * ⟪errataAStep k ω, errataBStep k ω⟫_ℝ |
      errataAssump2Filt k] =ᵐ[errataAssump2P] 0 := by
    have hcross_int' : Integrable (fun ω ↦ (2 * errataAStep k ω 0) * errataBStep k ω 0)
        errataAssump2P := hcross_eq ▸ hcross_int
    have hp := condExp_mul_of_stronglyMeasurable_left hA0_sm hcross_int' hB0_int
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp_condExp_comm
      hB_int (m := errataAssump2Filt k)
    filter_upwards [condExp_congr_ae (EventuallyEq.of_eq hcross_eq), hp, hcomm, hB_ce0] with
        ω hc h1 h2 h3
    rw [hc]
    change errataAssump2P[(fun ω' ↦ 2 * errataAStep k ω' 0) * (fun ω' ↦ errataBStep k ω' 0) |
      errataAssump2Filt k] ω = 0
    rw [h1]
    have h2' : errataAssump2P[fun ω' ↦ errataBStep k ω' 0 | errataAssump2Filt k] ω =
        (errataAssump2P[errataBStep k | errataAssump2Filt k] ω) 0 := h2.symm
    change (2 * errataAStep k ω 0) * errataAssump2P[fun ω' ↦ errataBStep k ω' 0 |
      errataAssump2Filt k] ω = 0
    rw [h2', h3, Pi.zero_apply, PiLp.zero_apply, mul_zero]
  have hx_sq_sm : ∀ j, StronglyMeasurable[errataAssump2Filt j]
      (fun ω ↦ ‖errataAssump2XHat j ω‖ ^ 2) := fun j ↦ (errataAssump2_adapted.1 j).norm.pow 2
  have hx_sq_int : ∀ j, Integrable (fun ω ↦ ‖errataAssump2XHat j ω‖ ^ 2) errataAssump2P :=
    integrable_errataAssump2XHat_norm_sq
  have hA_sq_sm : StronglyMeasurable[errataAssump2Filt k] (fun ω ↦ ‖errataAStep k ω‖ ^ 2) :=
    (errataAStep_stronglyMeasurable k).norm.pow 2
  have hA_sq_int : Integrable (fun ω ↦ ‖errataAStep k ω‖ ^ 2) errataAssump2P :=
    Integrable.of_bound ((hA_sq_sm.mono (errataAssump2Filt.le k)).aestronglyMeasurable)
      ((M + errataAssump2A k) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hA_bdd ω) 2)
  have hMaj_int : Integrable (fun ω ↦ 18 * errataAssump2A k ^ 2 +
      (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * errataAssump2EpsPlus k ω ^ 2)
      errataAssump2P :=
    (integrable_const _).add ((integrable_errataAssump2EpsPlus_sq k).const_mul _)
  have hRhs_int : Integrable (fun ω ↦ ‖errataAStep k ω‖ ^ 2 +
      2 * ⟪errataAStep k ω, errataBStep k ω⟫_ℝ + (18 * errataAssump2A k ^ 2 +
      (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * errataAssump2EpsPlus k ω ^ 2))
      errataAssump2P := (hA_sq_int.add hcross_int).add hMaj_int
  have hpt : (fun ω ↦ ‖errataAssump2XHat (k + 1) ω‖ ^ 2) ≤ᵐ[errataAssump2P]
      fun ω ↦ ‖errataAStep k ω‖ ^ 2 + 2 * ⟪errataAStep k ω, errataBStep k ω⟫_ℝ +
        (18 * errataAssump2A k ^ 2 + (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
          errataAssump2EpsPlus k ω ^ 2) := by
    filter_upwards [errata_ae_xHat_succ_eq k, hB_ae_sq] with ω hsucc hB
    rw [hsucc, norm_add_sq_real]; linarith
  have hce_mono := condExp_mono (m := errataAssump2Filt k) (hx_sq_int (k + 1)) hRhs_int hpt
  have hce_add1 := condExp_add (hA_sq_int.add hcross_int) hMaj_int (errataAssump2Filt k)
  have hce_add2 := condExp_add hA_sq_int hcross_int (errataAssump2Filt k)
  have hce_add3 := condExp_add (integrable_const (18 * errataAssump2A k ^ 2))
    ((integrable_errataAssump2EpsPlus_sq k).const_mul
      ((1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2)) (errataAssump2Filt k)
  have hce_smul := condExp_smul ((1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2)
    (fun ω ↦ errataAssump2EpsPlus k ω ^ 2) (errataAssump2Filt k) (μ := errataAssump2P)
  have hself1 : errataAssump2P[fun ω ↦ ‖errataAStep k ω‖ ^ 2 | errataAssump2Filt k] =
      fun ω ↦ ‖errataAStep k ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (errataAssump2Filt.le k) hA_sq_sm hA_sq_int
  have hself_c : errataAssump2P[fun _ : ErrataAssump2Omega ↦ 18 * errataAssump2A k ^ 2 |
      errataAssump2Filt k] = fun _ ↦ 18 * errataAssump2A k ^ 2 :=
    condExp_of_stronglyMeasurable (errataAssump2Filt.le k) stronglyMeasurable_const
      (integrable_const _)
  have heps_ce : errataAssump2P[fun ω ↦ errataAssump2EpsPlus k ω ^ 2 | errataAssump2Filt k] =ᵐ[
      errataAssump2P] fun _ ↦ 2 - 1 / ((k : ℝ) + 1) := by
    filter_upwards [(errataAssump2_eps_condExp k).2.1] with ω hω
    simpa only [errataAssump2EpsMinus_def, sub_zero] using hω
  filter_upwards [hce_mono, hce_add1, hce_add2, hce_add3, hce_smul, hcross_ce0, heps_ce] with
      ω hm ha1 ha2 ha3 hsm hc0 hep
  have hmaj_eq : errataAssump2P[fun ω' ↦ 18 * errataAssump2A k ^ 2 +
        (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * errataAssump2EpsPlus k ω' ^ 2 |
        errataAssump2Filt k] ω =
      18 * errataAssump2A k ^ 2 + (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
        (2 - 1 / ((k : ℝ) + 1)) := by
    change errataAssump2P[(fun _ ↦ 18 * errataAssump2A k ^ 2) + (fun ω' ↦
        (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * errataAssump2EpsPlus k ω' ^ 2) |
        errataAssump2Filt k] ω = _
    rw [ha3]
    change errataAssump2P[fun _ ↦ 18 * errataAssump2A k ^ 2 | errataAssump2Filt k] ω +
      errataAssump2P[((1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2) •
        (fun ω' ↦ errataAssump2EpsPlus k ω' ^ 2) | errataAssump2Filt k] ω = _
    rw [hself_c, hsm, Pi.smul_apply, smul_eq_mul, hep]
  have hle_exp : errataAssump2P[fun ω' ↦ ‖errataAssump2XHat (k + 1) ω'‖ ^ 2 |
      errataAssump2Filt k] ω ≤
      ‖errataAStep k ω‖ ^ 2 + (18 * errataAssump2A k ^ 2 +
        (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 * (2 - 1 / ((k : ℝ) + 1))) := by
    calc errataAssump2P[fun ω' ↦ ‖errataAssump2XHat (k + 1) ω'‖ ^ 2 | errataAssump2Filt k] ω
        ≤ (errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 | errataAssump2Filt k] ω +
            errataAssump2P[fun ω' ↦ 2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ |
              errataAssump2Filt k] ω) +
          errataAssump2P[fun ω' ↦ 18 * errataAssump2A k ^ 2 +
            (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
              errataAssump2EpsPlus k ω' ^ 2 | errataAssump2Filt k] ω := by
          have h1 : errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 +
              2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ + (18 * errataAssump2A k ^ 2 +
                (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
                  errataAssump2EpsPlus k ω' ^ 2) | errataAssump2Filt k] ω =
              (errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 | errataAssump2Filt k] ω +
                errataAssump2P[fun ω' ↦ 2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ |
                  errataAssump2Filt k] ω) +
              errataAssump2P[fun ω' ↦ 18 * errataAssump2A k ^ 2 +
                (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
                  errataAssump2EpsPlus k ω' ^ 2 | errataAssump2Filt k] ω := by
            have ha1' : errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 +
                2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ +
                  (18 * errataAssump2A k ^ 2 +
                    (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
                      errataAssump2EpsPlus k ω' ^ 2) | errataAssump2Filt k] ω =
                errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 +
                  2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ | errataAssump2Filt k] ω +
                errataAssump2P[fun ω' ↦ 18 * errataAssump2A k ^ 2 +
                  (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
                    errataAssump2EpsPlus k ω' ^ 2 | errataAssump2Filt k] ω := ha1
            have ha2' : errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 +
                2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ | errataAssump2Filt k] ω =
                errataAssump2P[fun ω' ↦ ‖errataAStep k ω'‖ ^ 2 | errataAssump2Filt k] ω +
                errataAssump2P[fun ω' ↦ 2 * ⟪errataAStep k ω', errataBStep k ω'⟫_ℝ |
                  errataAssump2Filt k] ω := ha2
            rw [ha1', ha2']
          exact hm.trans_eq h1
      _ = ‖errataAStep k ω‖ ^ 2 + (18 * errataAssump2A k ^ 2 +
            (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
              (2 - 1 / ((k : ℝ) + 1))) := by
          rw [hself1, hc0, Pi.zero_apply, add_zero, hmaj_eq]
  have hk_nn : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hvar_le2 : (1 / 2 : ℝ) * (errataAssump2A k / errataAssump2C k) ^ 2 *
      (2 - 1 / ((k : ℝ) + 1)) ≤ (errataAssump2A k / errataAssump2C k) ^ 2 := by
    nlinarith [sq_nonneg (errataAssump2A k / errataAssump2C k)]
  linarith [hA_sq_bdd ω]

private lemma errataAssump2_xHat_norm_sq_bdd :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ k, ∫ ω, ‖errataAssump2XHat k ω‖ ^ 2 ∂errataAssump2P ≤ B₂ := by
  have hsum_step : Summable (fun m : ℕ ↦
      19 * errataAssump2A m ^ 2 + (errataAssump2A m / errataAssump2C m) ^ 2) :=
    (errataAssump2_isSpsa1AGainSchedule.summable_sq.mul_left 19).add
      errataAssump2_isSpsa1AGainSchedule.2.2.2.2.2
  refine ⟨∑' m : ℕ, (19 * errataAssump2A m ^ 2 + (errataAssump2A m / errataAssump2C m) ^ 2),
    tsum_nonneg fun m ↦ by positivity, fun k ↦ ?_⟩
  have hfin : ∀ k, ∫ ω, ‖errataAssump2XHat k ω‖ ^ 2 ∂errataAssump2P ≤
      ∑ m ∈ Finset.range k,
        (19 * errataAssump2A m ^ 2 + (errataAssump2A m / errataAssump2C m) ^ 2) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hce_int : Integrable (errataAssump2P[fun ω ↦ ‖errataAssump2XHat (k + 1) ω‖ ^ 2 |
          errataAssump2Filt k]) errataAssump2P := integrable_condExp
      have hx_sq_int_k := integrable_errataAssump2XHat_norm_sq k
      have hrhs_int : Integrable (fun ω ↦ ‖errataAssump2XHat k ω‖ ^ 2 +
          (19 * errataAssump2A k ^ 2 + (errataAssump2A k / errataAssump2C k) ^ 2))
          errataAssump2P :=
        hx_sq_int_k.add (integrable_const _)
      have hint_mono := integral_mono_ae hce_int hrhs_int (errata_xHat_sq_condExp_le k)
      rw [integral_condExp (errataAssump2Filt.le k), integral_add hx_sq_int_k (integrable_const _),
        integral_const, probReal_univ, one_smul] at hint_mono
      rw [Finset.sum_range_succ]; linarith
  exact (hfin k).trans (hsum_step.sum_le_tsum (Finset.range k) fun m _ ↦ by positivity)

/-- Assumption 2 (`HasBoundedSpsaNoise`) holds for the rare-spike counterexample model. -/
theorem errataAssump2_hasBoundedSpsaNoise :
    HasBoundedSpsaNoise errataAssump2P errataLogCoshF errataAssump2C errataAssump2XHat
      errataAssump2Xi errataAssump2EpsPlus errataAssump2EpsMinus := by
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := errataAssump2_xHat_norm_sq_bdd
  refine ⟨2, by norm_num, 2 * B₂ + 1, by positivity, fun k ↦ ?_⟩
  have heps_int : Integrable (fun ω ↦ errataAssump2EpsPlus k ω ^ 2) errataAssump2P :=
    integrable_errataAssump2EpsPlus_sq k
  have heps_le : ∫ ω, errataAssump2EpsPlus k ω ^ 2 ∂errataAssump2P ≤ 2 := by
    rw [(errataEpsPlus_moments k).2]
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hem_int : Integrable (fun ω ↦ errataAssump2EpsMinus k ω ^ 2) errataAssump2P := by
    simp [errataAssump2EpsMinus_def]
  have hem_le : ∫ ω, errataAssump2EpsMinus k ω ^ 2 ∂errataAssump2P ≤ 2 := by
    simp [errataAssump2EpsMinus_def]
  have hf_sq : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      Integrable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω +
        (sgn * errataAssump2C k) • errataAssump2Xi k ω) ^ 2) errataAssump2P ∧
      ∫ ω, errataLogCoshF (errataAssump2XHat k ω +
        (sgn * errataAssump2C k) • errataAssump2Xi k ω) ^ 2 ∂errataAssump2P ≤ 2 * B₂ + 1 :=
    fun sgn hsgn ↦ by
      obtain ⟨Mk, _, hMk⟩ := norm_errataAssump2XHat_le k
      have hm_f : Measurable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω +
          (sgn * errataAssump2C k) • errataAssump2Xi k ω)) :=
        errataLogCoshF_measurable.comp
          (((errataAssump2_adapted.1 k).mono (errataAssump2Filt.le k)).measurable.add
            ((errataAssump2_adapted.2.2.2.1 k).const_smul (sgn * errataAssump2C k)))
      have hint_f : Integrable (fun ω ↦ errataLogCoshF (errataAssump2XHat k ω +
          (sgn * errataAssump2C k) • errataAssump2Xi k ω) ^ 2) errataAssump2P :=
        Integrable.of_bound (hm_f.pow_const 2).aestronglyMeasurable ((Mk + 1 / 2) ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hnb := errataLogCoshF_nonneg_and_le_norm
              (errataAssump2XHat k ω + (sgn * errataAssump2C k) • errataAssump2Xi k ω)
            have hle : errataLogCoshF (errataAssump2XHat k ω +
                (sgn * errataAssump2C k) • errataAssump2Xi k ω) ≤ Mk + 1 / 2 := by
              refine hnb.2.trans ((norm_add_le _ _).trans ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_mul,
                (by rcases hsgn with rfl | rfl <;> norm_num : |sgn| = 1), one_mul,
                abs_of_pos (errataAssump2C_pos k), (errataAssump2Xi_mem_and_norm k ω).2, mul_one]
              exact add_le_add (hMk ω) (errataAssump2C_le_half k)
            exact pow_le_pow_left₀ hnb.1 hle 2)
      have hint_x := integrable_errataAssump2XHat_norm_sq k
      have hpt : ∀ ω, errataLogCoshF (errataAssump2XHat k ω +
          (sgn * errataAssump2C k) • errataAssump2Xi k ω) ^ 2 ≤
          2 * ‖errataAssump2XHat k ω‖ ^ 2 + 1 := fun ω ↦ by
        have hnb := errataLogCoshF_nonneg_and_le_norm
          (errataAssump2XHat k ω + (sgn * errataAssump2C k) • errataAssump2Xi k ω)
        have hnorm : ‖errataAssump2XHat k ω +
            (sgn * errataAssump2C k) • errataAssump2Xi k ω‖ ≤ ‖errataAssump2XHat k ω‖ + 1 / 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            (by rcases hsgn with rfl | rfl <;> norm_num : |sgn| = 1), one_mul,
            abs_of_pos (errataAssump2C_pos k), (errataAssump2Xi_mem_and_norm k ω).2, mul_one]
          exact add_le_add le_rfl (errataAssump2C_le_half k)
        have hsq := pow_le_pow_left₀ hnb.1 (hnb.2.trans hnorm) 2
        nlinarith [sq_nonneg (‖errataAssump2XHat k ω‖ - 1 / 2)]
      have hint_2x : Integrable (fun ω ↦ 2 * ‖errataAssump2XHat k ω‖ ^ 2) errataAssump2P :=
        hint_x.const_mul 2
      have hint_rhs : Integrable (fun ω ↦ 2 * ‖errataAssump2XHat k ω‖ ^ 2 + 1) errataAssump2P :=
        hint_2x.add (integrable_const 1)
      refine ⟨hint_f, (integral_mono hint_f hint_rhs hpt).trans ?_⟩
      rw [integral_add hint_2x (integrable_const 1), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      linarith [hB₂ k]
  have hp := hf_sq 1 (Or.inl rfl)
  have hm := hf_sq (-1) (Or.inr rfl)
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] at hm
  exact ⟨heps_int, hem_int, hp.1, hm.1, heps_le, hem_le, hp.2, hm.2⟩

private lemma exists_norm_le_of_norm_sq_tendsto {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℝ} (hx : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 v)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ‖x k‖ ≤ R := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (lt_add_one v)))
  let R0 : ℝ := Real.sqrt (max 0 (v + 1))
  let M : ℝ := ((Finset.range (N + 1)).image (fun k ↦ ‖x k‖)).max'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩)
  refine ⟨max R0 M, le_trans (Real.sqrt_nonneg _) (le_max_left R0 M), fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hsq : ‖x k‖ ^ 2 ≤ max 0 (v + 1) := (hN k hk).le.trans (le_max_right 0 (v + 1))
    have hR0 : ‖x k‖ ≤ R0 := by
      have hn : ‖x k‖ ^ 2 ≤ R0 ^ 2 := by
        simpa only [R0, Real.sq_sqrt (le_max_left 0 (v + 1))] using hsq
      nlinarith [norm_nonneg (x k), Real.sqrt_nonneg (max 0 (v + 1))]
    exact hR0.trans (le_max_left R0 M)
  · have hlt : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hlt)).trans (le_max_right R0 M)

/-- Almost-sure boundedness and infinitely-often basin visits (`IsBoundedAndVisitsBasinIO`) via
Robbins–Siegmund's almost-supermartingale convergence theorem. -/
theorem errataAssump2_isBoundedAndVisitsBasinIO :
    IsBoundedAndVisitsBasinIO errataAssump2P errataLogCoshFlow 0 errataAssump2XHat := by
  let V : ℕ → ErrataAssump2Omega → ℝ := fun k ω ↦ ‖errataAssump2XHat k ω‖ ^ 2
  let β : ℕ → ErrataAssump2Omega → ℝ := fun _ _ ↦ 0
  let D : ℕ → ErrataAssump2Omega → ℝ := fun _ _ ↦ 0
  let ξ : ℕ → ErrataAssump2Omega → ℝ :=
    fun k _ ↦ 19 * errataAssump2A k ^ 2 + (errataAssump2A k / errataAssump2C k) ^ 2
  have hRS : IsAlmostSupermartingale V β D ξ errataAssump2Filt errataAssump2P := by
    refine isAlmostSupermartingale_iff.mpr ⟨fun k ↦ (errataAssump2_adapted.1 k).norm.pow 2,
      fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_const, integrable_errataAssump2XHat_norm_sq,
      fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _, fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
      fun _ ↦ ae_of_all _ fun _ ↦ le_rfl, fun _ ↦ ae_of_all _ fun _ ↦ by positivity, fun k ↦ ?_⟩
    · filter_upwards [errata_xHat_sq_condExp_le k] with ω hω
      simpa only [V, β, D, ξ, zero_add, sub_zero, add_zero, one_mul] using hω
  have hβ_sum : ∀ᵐ ω ∂errataAssump2P, Summable (fun k ↦ β k ω) :=
    ae_of_all _ fun _ ↦ summable_zero
  have hξ_sum : ∀ᵐ ω ∂errataAssump2P, Summable (fun k ↦ ξ k ω) :=
    ae_of_all _ fun _ ↦ (errataAssump2_isSpsa1AGainSchedule.summable_sq.mul_left 19).add
      errataAssump2_isSpsa1AGainSchedule.2.2.2.2.2
  have hconv := (hRS.ae_summable_and_exists_tendsto hβ_sum hξ_sum).2
  filter_upwards [hconv] with ω ⟨v, _, hv⟩
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_norm_sq_tendsto hv
  refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1)) |>.mpr
      ⟨R, fun x hx ↦ ?_⟩,
    Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_, fun K ↦ ⟨K, le_rfl, ?_⟩⟩
  · rcases hx with ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR k
  · rw [errataLogCosh_isAsymptoticallyStable_and_basin.2]; exact Set.subset_univ _
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hR K

/-- Uniform `C³` regularity (`HasUniformThirdDerivAlongIterates`) along `errataAssump2XHat`. -/
theorem errataAssump2_hasUniformThirdDeriv :
    HasUniformThirdDerivAlongIterates errataAssump2P errataLogCoshF errataAssump2XHat := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [errataAssump2_isBoundedAndVisitsBasinIO] with ω ⟨hbdd, _⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1)) |>.mp hbdd
  have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 3 errataLogCoshF z‖)
      (Metric.closedBall 0 (max 0 R + 1)) :=
    (errataLogCoshF_contDiff.continuous_iteratedFDeriv (m := 3) (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max 0 R + 1)).bddAbove_image hcont
  refine ⟨0, (errataLogCoshF_contDiff.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).contDiffOn,
    max 0 C, le_max_left 0 C, fun z hz ↦ ?_⟩
  rw [Set.mem_iUnion₂] at hz
  obtain ⟨m, _, hm_ball⟩ := hz
  have hm_cb : errataAssump2XHat m ω ∈ Metric.closedBall 0 R := hR (Set.mem_range_self m)
  have hz_cb : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max 0 R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hm_cb ⊢
    have hzd : dist z (errataAssump2XHat m ω) < 1 := Metric.mem_ball.mp hm_ball
    calc ‖z‖ ≤ dist z (errataAssump2XHat m ω) + ‖errataAssump2XHat m ω‖ := by
          simpa only [dist_zero_right] using dist_triangle z (errataAssump2XHat m ω) 0
      _ ≤ 1 + R := add_le_add hzd.le hm_cb
      _ ≤ max 0 R + 1 := by linarith [le_max_right (0 : ℝ) R]
  exact (hC (Set.mem_image_of_mem _ hz_cb)).trans (le_max_right 0 C)

/-- Proposition 1 (, almost-sure convergence `x̂_k → 0`) holds for the
Assumption 2 replacement counterexample model. -/
theorem errataAssump2_tendsto_ae :
    ∀ᵐ ω ∂errataAssump2P, Tendsto (fun k ↦ errataAssump2XHat k ω) atTop (𝓝 0) :=
  spsa1A_tendsto_ae errataLogCoshF_measurable errataAssump2_adapted.1 errataAssump2_adapted.2.1
    errataAssump2_adapted.2.2.2.1 errataAssump2_xi_indep errataAssump2_xi_law
    errataAssump2_adapted.2.2.2.2.1 errataAssump2_adapted.2.2.2.2.2
    (fun k ↦ (errataAssump2_eps_condExp k).1) (fun _ _ ↦ rfl) errataAssump2_adapted.2.2.1
    (fun k ↦ (errataAssump2_xiHat_supp_and_cond k).1)
    (fun k ↦ (errataAssump2_xiHat_supp_and_cond k).2)
    (fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    errataAssump2_isSpsa1AGainSchedule errataAssump2_hasBoundedSpsaNoise
    errataAssump2_hasUniformThirdDeriv errataLogCosh_isAsymptoticallyStable_and_basin.1
    errataAssump2_isBoundedAndVisitsBasinIO

/-! ### 3. Refutations of Assumption 2' and Fabian's Lindeberg Condition `(2.2.3)` -/

/-- Assumption 2' (`HasBoundedSpsaNoiseMoment`) fails on the rare-spike model: for every `δ > 0`,
`E[|ε_k^+|^{2+δ}] ≥ (1/2) (k+1)^{δ/2} → ∞`. -/
theorem errataAssump2_not_hasBoundedSpsaNoiseMoment :
    ¬ HasBoundedSpsaNoiseMoment errataAssump2P errataLogCoshF errataAssump2C errataAssump2XHat
      errataAssump2Xi errataAssump2EpsPlus errataAssump2EpsMinus := by
  rintro ⟨δ, hδ, α₀, _, _, _, hbdd⟩
  have hlower : ∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (δ / 2) ≤ α₀ := fun k ↦ by
    have hle := (hbdd k).2.2.2.2.1
    have hint := errataEps_coord_integral k (fun m ↦ |errataEpsVal k m| ^ (2 + δ))
    change ∫ ω, |errataAssump2EpsPlus k ω| ^ (2 + δ) ∂errataAssump2P = _ at hint
    let m₀ : Fin (errataFactorCard (k, 1)) := ⟨0, errataFactorCard_pos (k, 1)⟩
    have hterm : |errataEpsVal k m₀.val| ^ (2 + δ) ≤
        ∑ m : Fin (errataFactorCard (k, 1)), |errataEpsVal k m.val| ^ (2 + δ) :=
      Finset.single_le_sum (f := fun m : Fin (errataFactorCard (k, 1)) ↦
          |errataEpsVal k m.val| ^ (2 + δ))
        (fun m _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ m₀)
    have hm0_val : |errataEpsVal k m₀.val| ^ (2 + δ) = ((k : ℝ) + 1) ^ (1 + δ / 2) := by
      have h0 : m₀.val = 0 := rfl
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [h0, show errataEpsVal k 0 = Real.sqrt (k + 1) by simp [errataEpsVal_def],
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hk1.le]
      congr 1; ring
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (δ / 2) =
        (2 * ((k : ℝ) + 1))⁻¹ * ((k : ℝ) + 1) ^ (1 + δ / 2) := by
      rw [show (1 : ℝ) + δ / 2 = 1 + (δ / 2) from rfl, Real.rpow_add hk1_pos, Real.rpow_one]
      field_simp [hk1_pos.ne']
    rw [hmul, ← hm0_val]
    have hmult := mul_le_mul_of_nonneg_left hterm
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * ((k : ℝ) + 1)))
    rw [← hint] at hmult
    exact hmult.trans hle
  have htop : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (δ / 2)) atTop atTop :=
    ((tendsto_rpow_atTop (half_pos hδ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (by norm_num)
  obtain ⟨k, hk⟩ := (htop.eventually_gt_atTop α₀).exists
  exact (lt_irrefl α₀ (lt_of_lt_of_le hk (hlower k)))

/-- Fabian's unconditional Lindeberg condition `(2.2.3)` (`SPSA1-A-arxiv.tex`, L712) fails at
`r = 1 / 4` on the rare-spike model. -/
theorem errataAssump2_not_lindeberg :
    ¬ ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ (1 : ℝ) ≤
          ‖spsaScaledNoise errataAssump2P (1 / 4) errataAssump2XHat errataAssump2GProcess
            errataAssump2XiHat k ω‖ ^ 2 then
        ‖spsaScaledNoise errataAssump2P (1 / 4) errataAssump2XHat errataAssump2GProcess
          errataAssump2XiHat k ω‖ ^ 2
      else 0 ∂errataAssump2P) atTop (𝓝 0) := by
  intro h
  have h14 := h (1 / 4) (by norm_num)
  let V := spsaScaledNoise errataAssump2P (1 / 4) errataAssump2XHat errataAssump2GProcess
    errataAssump2XiHat
  have hlower : ∀ k : ℕ, 256 ≤ k → (9 / 32 : ℝ) ≤ ∫ ω,
      if (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0
      ∂errataAssump2P := fun k hk ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hc_pos := errataAssump2C_pos k
    let indVal : ℕ → ℝ := fun m ↦ if m < 2 then 1 else 0
    have hm_meas : Measurable (fun ω : ErrataAssump2Omega ↦ indVal (ω (k, 1)).val) :=
      (Measurable.of_discrete :
        Measurable (fun m : Fin (errataFactorCard (k, 1)) ↦ indVal m.val)).comp
        (errata_pi_apply_meas (k, 1))
    have hint_base : Integrable (fun ω : ErrataAssump2Omega ↦ indVal (ω (k, 1)).val)
        errataAssump2P :=
      Integrable.of_bound hm_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        dsimp only [indVal]; split_ifs <;> norm_num)
    have hint_mul : Integrable (fun ω ↦ ((9 / 16 : ℝ) * (k : ℝ)) * indVal (ω (k, 1)).val)
        errataAssump2P :=
      hint_base.const_mul ((9 / 16 : ℝ) * (k : ℝ))
    have hind_int : ∫ ω, ((9 / 16 : ℝ) * (k : ℝ)) * indVal (ω (k, 1)).val ∂errataAssump2P =
        ((9 / 16 : ℝ) * (k : ℝ)) * (1 / ((k : ℝ) + 1)) := by
      rw [integral_const_mul, errataEps_coord_integral k indVal]
      have hcard : errataFactorCard (k, 1) = 2 * (k + 1) := by simp [errataFactorCard_def]
      have hsum : ∑ m : Fin (errataFactorCard (k, 1)), indVal m.val = 2 := by
        rw [(Fin.sum_univ_eq_sum_range indVal (errataFactorCard (k, 1))).trans (by rw [hcard])]
        have hsplit : Finset.range (2 * (k + 1)) =
            insert 0 (insert 1 (Finset.Ico 2 (2 * (k + 1)))) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h01 : (0 : ℕ) ∉ insert (1 : ℕ) (Finset.Ico 2 (2 * (k + 1))) := by simp
        have h12 : (1 : ℕ) ∉ Finset.Ico 2 (2 * (k + 1)) := by simp
        rw [hsplit, Finset.sum_insert h01, Finset.sum_insert h12,
          Finset.sum_eq_zero fun m hm ↦ by
            have h2 := (Finset.mem_Ico.mp hm).1
            dsimp only [indVal]; simp [not_lt.mpr h2]]
        simp [indVal]; norm_num
      rw [hsum]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      congr 1; field_simp [hk1_ne]
    have hV_sm : StronglyMeasurable (V k) := by
      have hg_m := ((errataAssump2_adapted.2.1 k).mono (errataAssump2Filt.le (k + 1))).measurable
      have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v.ofLp‖) :=
        continuous_norm.comp (PiLp.continuous_ofLp 2 _)
      have hw : Measurable (fun ω ↦ (1 + spsa1ARhoK (errataAssump2GProcess k ω))⁻¹) :=
        ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
      have hD_sm : StronglyMeasurable
          (fun ω ↦ spsa1ADir (errataAssump2GProcess k ω) (errataAssump2XiHat k ω)) :=
        hw.stronglyMeasurable.smul (((errataAssump2_adapted.2.1 k).mono
          (errataAssump2Filt.le (k + 1))).add
          ((errataAssump2_adapted.2.2.1 k).mono (errataAssump2Filt.le (k + 1))))
      have hmx_le : MeasurableSpace.comap (errataAssump2XHat k) inferInstance ≤
          (inferInstance : MeasurableSpace ErrataAssump2Omega) :=
        ((errataAssump2_adapted.1 k).mono (errataAssump2Filt.le k)).measurable.comap_le
      exact (hD_sm.sub (stronglyMeasurable_condExp.mono hmx_le)).const_smul
        ((k : ℝ) ^ (-(1 / 4 : ℝ)))
    have hV_int : Integrable (fun ω ↦
        if (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0)
        errataAssump2P := by
      let Bv : ℝ := (k : ℝ) ^ (-(1 / 4 : ℝ)) * (3 + Real.sqrt (k + 1) / (2 * errataAssump2C k))
      have hm_ite : Measurable (fun ω ↦
          if (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hV_sm.measurable.norm.pow_const 2))
          (hV_sm.measurable.norm.pow_const 2) measurable_const
      refine Integrable.of_bound hm_ite.aestronglyMeasurable (Bv ^ 2) ?_
      filter_upwards [errata_ae_condExp_dir_eq_detGradAvg k] with ω hce
      have hdet := (errataDetGradAvg_props hc_pos (errataAssump2XHat k ω)).2
      have hdir := errata_norm_spsa1ADir_le k ω
      have hep : |errataAssump2EpsPlus k ω| / (2 * errataAssump2C k) ≤
          Real.sqrt (k + 1) / (2 * errataAssump2C k) :=
        div_le_div_of_nonneg_right (abs_errataAssump2EpsPlus_le k ω) (by positivity)
      have hV_le : ‖V k ω‖ ≤ Bv := by
        dsimp only [V, Bv]
        rw [spsaScaledNoise_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
          spsaNoise_def, hce]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_)
          (Real.rpow_nonneg hk_pos.le _)
        linarith
      have hnn : 0 ≤ (if (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2
          else 0) := by
        split_ifs <;> positivity
      rw [Real.norm_of_nonneg hnn]
      split_ifs
      · exact pow_le_pow_left₀ (norm_nonneg _) hV_le 2
      · positivity
    have hpt : (fun ω ↦ ((9 / 16 : ℝ) * (k : ℝ)) * indVal (ω (k, 1)).val) ≤ᵐ[errataAssump2P]
        fun ω ↦ if (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 := by
      filter_upwards [errata_ae_condExp_dir_eq_detGradAvg k] with ω hce
      by_cases hspike : (ω (k, 1)).val < 2
      · have hspike' : (ω (k, 1)).val = 0 ∨ (ω (k, 1)).val = 1 := by omega
        have heps_abs : |errataAssump2EpsPlus k ω| = Real.sqrt (k + 1) := by
          rcases hspike' with h0 | h1
          · simp [errataAssump2EpsPlus_def, errataEpsVal_def, h0]
          · simp [errataAssump2EpsPlus_def, errataEpsVal_def, h1]
        have hk_pow_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
          have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
            rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          have hle := Real.rpow_le_rpow (by norm_num)
            (by exact_mod_cast hk : (256 : ℝ) ≤ (k : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          linarith
        have hk_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt k := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ^ 2 ≤ k))
        have hg_ge : (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (k + 1) - 1 ≤
            ‖errataAssump2GProcess k ω‖ := by
          have hxi := errataAssump2Xi_mem_and_norm k ω
          have hsmul : errataAssump2GProcess k ω =
              (((errataLogCoshF (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) -
                errataLogCoshF (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)) +
                errataAssump2EpsPlus k ω) / (2 * errataAssump2C k)) • errataAssump2Xi k ω := by
            change errataAssump2GHat (errataAssump2XHat k ω) k ω = _
            rw [errataAssump2GHat_def, spsaGradEst_eq_smul _ _ _ (mem_signVectors_iff.mp hxi.1)]
            congr 1; simp [errataAssump2EpsMinus_def]; ring
          have hlip : |errataLogCoshF (errataAssump2XHat k ω +
                errataAssump2C k • errataAssump2Xi k ω) -
              errataLogCoshF (errataAssump2XHat k ω -
                errataAssump2C k • errataAssump2Xi k ω)| ≤ 2 * errataAssump2C k := by
            have hdist := errataLogCoshF_lipschitz.dist_le_mul
              (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω)
              (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
              show (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) -
                (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω) =
                (2 * errataAssump2C k) • errataAssump2Xi k ω by module,
              norm_smul, Real.norm_of_nonneg (by positivity), hxi.2, mul_one] at hdist
            exact hdist
          have h2ck : 2 * errataAssump2C k = ((k : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
            rw [errataAssump2C_of_pos hk1]; ring
          rw [hsmul, norm_smul, Real.norm_eq_abs, hxi.2, mul_one, abs_div,
            abs_of_pos (by positivity : 0 < 2 * errataAssump2C k)]
          have htri : |errataAssump2EpsPlus k ω| - |errataLogCoshF (errataAssump2XHat k ω +
                errataAssump2C k • errataAssump2Xi k ω) -
              errataLogCoshF (errataAssump2XHat k ω -
                errataAssump2C k • errataAssump2Xi k ω)| ≤
              |(errataLogCoshF (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) -
                errataLogCoshF (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)) +
                errataAssump2EpsPlus k ω| := by
            simpa only [abs_neg, sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub
              (errataAssump2EpsPlus k ω)
              (-(errataLogCoshF (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) -
                errataLogCoshF (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)))
          have hnum : Real.sqrt (k + 1) - 2 * errataAssump2C k ≤
              |(errataLogCoshF (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) -
                errataLogCoshF (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω)) +
                errataAssump2EpsPlus k ω| := by linarith
          calc (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (k + 1) - 1
              = (Real.sqrt (k + 1) - 2 * errataAssump2C k) / (2 * errataAssump2C k) := by
                  rw [h2ck]; field_simp [(Real.rpow_pos_of_pos hk_pos (1 / 4)).ne']
            _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
        set s := ‖errataAssump2GProcess k ω‖
        have hsqrt1_ge16 : (16 : ℝ) ≤ Real.sqrt (k + 1) :=
          hk_sqrt_ge16.trans (Real.sqrt_le_sqrt (by linarith))
        have hs_gt1 : 1 < s := by nlinarith
        have hofLp_eq : ‖(errataAssump2GProcess k ω).ofLp‖ = s := by
          dsimp only [s]
          rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, Pi.norm_def]
          simp [Finset.univ_unique]
        have hrho1 : spsa1ARho 1 = 1 := by rw [spsa1ARho_odd (by decide)]; norm_num
        have hrho_k : spsa1ARhoK (errataAssump2GProcess k ω) = s⁻¹ := by
          rw [spsa1ARhoK_def, hrho1, hofLp_eq, one_div]
        have hxiHat_norm : ‖errataAssump2XiHat k ω‖ = 1 := by
          have hmem := (mem_halfSpaceSigns_iff.mp
            ((pickHalfSpace1_mem_and_avg k (errataAssump2GProcess k ω)).1 (ω (k, 2)).val)).1
          simpa [errataAssump2XiHat_def] using norm_toLp_signVectors hmem
        have hdir_ge : s - 2 ≤
            ‖spsa1ADir (errataAssump2GProcess k ω) (errataAssump2XiHat k ω)‖ := by
          rw [spsa1ADir_def, norm_smul, hrho_k,
            Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + s⁻¹))]
          have hadd_ge : s - 1 ≤ ‖errataAssump2GProcess k ω + errataAssump2XiHat k ω‖ := by
            have := norm_sub_norm_le (errataAssump2GProcess k ω) (-errataAssump2XiHat k ω)
            simpa only [norm_neg, sub_neg_eq_add, hxiHat_norm] using this
          have hinv_alg : s - 2 ≤ (1 + s⁻¹)⁻¹ * (s - 1) := by
            have hs0 : 0 < s := by linarith
            have hs1 : 0 < s + 1 := by linarith
            rw [show (1 + s⁻¹)⁻¹ * (s - 1) = s * (s - 1) / (s + 1) by field_simp [hs0.ne']]
            exact (le_div_iff₀ hs1).mpr (by nlinarith)
          exact hinv_alg.trans (mul_le_mul_of_nonneg_left hadd_ge
            (inv_nonneg.mpr (by positivity : 0 ≤ 1 + s⁻¹)))
        have hnoise_ge : (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (k + 1) - 4 ≤
            ‖spsaNoise errataAssump2P errataAssump2XHat errataAssump2GProcess
              errataAssump2XiHat k ω‖ := by
          have htri := norm_sub_norm_le
            (spsa1ADir (errataAssump2GProcess k ω) (errataAssump2XiHat k ω))
            (spsaDetGradAvg errataLogCoshF (errataAssump2C k) (errataAssump2XHat k ω))
          have hdet := (errataDetGradAvg_props hc_pos (errataAssump2XHat k ω)).2
          rw [spsaNoise_def, hce]
          linarith
        have hV_ge : (3 / 4 : ℝ) * Real.sqrt k ≤ ‖V k ω‖ := by
          have hkr_pos : 0 < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
          have hkn_eq : (k : ℝ) ^ (-(1 / 4 : ℝ)) = ((k : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
            Real.rpow_neg hk_pos.le _
          have hkn_le : 4 * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
            rw [hkn_eq, mul_comm, inv_mul_le_iff₀ hkr_pos, mul_one]; exact hk_pow_ge4
          have hV1 : Real.sqrt (k + 1) - 4 * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ‖V k ω‖ := by
            dsimp only [V]
            rw [spsaScaledNoise_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
            have hmul :=
              mul_le_mul_of_nonneg_left hnoise_ge (Real.rpow_nonneg hk_pos.le (-(1 / 4 : ℝ)))
            refine le_trans (le_of_eq ?_) hmul
            rw [mul_sub, ← mul_assoc, hkn_eq, inv_mul_cancel₀ hkr_pos.ne', one_mul]; ring
          have hsqrt_le : Real.sqrt k ≤ Real.sqrt (k + 1) := Real.sqrt_le_sqrt (by linarith)
          linarith
        have hVsq : (9 / 16 : ℝ) * (k : ℝ) ≤ ‖V k ω‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hV_ge 2
          rw [mul_pow, Real.sq_sqrt hk_pos.le] at hsq
          linarith
        have hthr : (1 / 4 : ℝ) * (k : ℝ) ^ (1 : ℝ) ≤ ‖V k ω‖ ^ 2 := by
          rw [Real.rpow_one]; linarith
        simp only [hthr, ↓reduceIte, indVal, hspike, mul_one]
        exact hVsq
      · simp only [indVal, hspike, ↓reduceIte, mul_zero]
        split_ifs <;> positivity
    have hmono := integral_mono_ae hint_mul hV_int hpt
    rw [hind_int] at hmono
    have h932 : (9 / 32 : ℝ) ≤ ((9 / 16 : ℝ) * (k : ℝ)) * (1 / ((k : ℝ) + 1)) := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hk1_pos]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    exact h932.trans hmono
  obtain ⟨k, hk_ge, hk_lt⟩ := ((eventually_ge_atTop 256).and
    (h14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 9 / 32)))).exists
  exact (lt_irrefl (9 / 32 : ℝ) (lt_of_le_of_lt (hlower k hk_ge) hk_lt))

/-- **Joint counterexample to replacing Assumption 2' by Assumption 2 in Proposition 2**
(`SPSA1-A-arxiv.tex:346`): the 1-dimensional `log (cosh (x 0))` model with rare-spike symmetric
noise `±√(k+1)` of probability `1/(k+1)` satisfies **every** standing hypothesis of Proposition 2
when Assumption 2 (`HasBoundedSpsaNoise`) replaces Assumption 2' (`HasBoundedSpsaNoiseMoment`)—
including Proposition 1 convergence (`x̂_k → 0` a.s.), convergent conditional noise variance
(`E[(ε_k^+ - ε_k^-)² | ℱ_k] → 2`), and equicontinuous conditional variance—yet violates both
Assumption 2' (`¬ HasBoundedSpsaNoiseMoment`) and Fabian's Lindeberg condition `(2.2.3)`
(`SPSA1-A-arxiv.tex:712`) at `r = 1 / 4`. -/
theorem assump2_replacement_counterexample :
    IsSpsa1AGainSchedule errataAssump2A errataAssump2C ∧
    (∀ k ≥ 1, errataAssump2A k = (1 / 2 : ℝ) / (k : ℝ) ^ (1 : ℝ)) ∧
    (∀ k ≥ 1, errataAssump2C k = (1 / 2 : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ)) ∧
    (0 ≤ 3 * (1 / 4 : ℝ) - (1 : ℝ) / 2) ∧
    (∀ k, StronglyMeasurable[errataAssump2Filt k] (errataAssump2XHat k)) ∧
    (∀ k, StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2GProcess k)) ∧
    (∀ k, Measurable (errataAssump2Xi k)) ∧
    (∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance)
      (errataAssump2Filt k) errataAssump2P) ∧
    (∀ k, errataAssump2P.map (fun ω ↦ (errataAssump2Xi k ω).ofLp) = rademacherSignVecMeasure 1) ∧
    (∀ k, Measurable (errataAssump2EpsPlus k)) ∧
    (∀ k, Measurable (errataAssump2EpsMinus k)) ∧
    (∀ k, errataAssump2P[fun ω ↦ errataAssump2EpsPlus k ω - errataAssump2EpsMinus k ω |
      errataAssump2Filt k ⊔
        MeasurableSpace.comap (fun ω ↦ (errataAssump2Xi k ω).ofLp) inferInstance] =ᵐ[
      errataAssump2P] 0) ∧
    (∀ k ω, errataAssump2GProcess k ω = spsaGradEst
      (errataLogCoshF (errataAssump2XHat k ω + errataAssump2C k • errataAssump2Xi k ω) +
        errataAssump2EpsPlus k ω)
      (errataLogCoshF (errataAssump2XHat k ω - errataAssump2C k • errataAssump2Xi k ω) +
        errataAssump2EpsMinus k ω) (errataAssump2C k) (errataAssump2Xi k ω)) ∧
    (∀ k, StronglyMeasurable[errataAssump2Filt (k + 1)] (errataAssump2XiHat k)) ∧
    (∀ k, ∀ᵐ ω ∂errataAssump2P,
      (errataAssump2XiHat k ω).ofLp ∈ halfSpaceSigns 1 (errataAssump2GProcess k ω)) ∧
    (∀ k, ∀ d ∈ signVectors 1,
      errataAssump2P[fun ω' ↦ if (errataAssump2XiHat k ω').ofLp = d then (1 : ℝ) else 0 |
        errataAssump2Filt k ⊔ MeasurableSpace.comap (errataAssump2GProcess k) inferInstance] =ᵐ[
        errataAssump2P]
      fun ω ↦ if d ∈ halfSpaceSigns 1 (errataAssump2GProcess k ω) then
        ((halfSpaceSigns 1 (errataAssump2GProcess k ω)).card : ℝ)⁻¹ else 0) ∧
    (∀ k, ∀ᵐ ω ∂errataAssump2P, errataAssump2XHat (k + 1) ω =
      spsa1AStep (errataAssump2XHat k ω) (errataAssump2GProcess k ω) (errataAssump2XiHat k ω)
        (errataAssump2A k)) ∧
    HasBoundedSpsaNoise errataAssump2P errataLogCoshF errataAssump2C errataAssump2XHat
      errataAssump2Xi errataAssump2EpsPlus errataAssump2EpsMinus ∧
    HasUniformThirdDerivAlongIterates errataAssump2P errataLogCoshF errataAssump2XHat ∧
    IsAsymptoticallyStableEquilibrium errataLogCoshF errataLogCoshFlow 0 ∧
    IsBoundedAndVisitsBasinIO errataAssump2P errataLogCoshFlow 0 errataAssump2XHat ∧
    (∀ᵐ ω ∂errataAssump2P, Tendsto (fun k ↦ errataAssump2P[fun ω' ↦
      (errataAssump2EpsPlus k ω' - errataAssump2EpsMinus k ω') ^ 2 | errataAssump2Filt k] ω)
      atTop (𝓝 (2 : ℝ))) ∧
    HasEquicontinuousSpsaCondVar errataAssump2P errataAssump2Filt errataAssump2C errataAssump2Xi
      errataAssump2EpsPlus errataAssump2EpsMinus ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1 ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) * Optimization.hessianMatrix errataLogCoshF 0 *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = (1 / 2 : ℝ)⁻¹ • Matrix.diagonal ![(1 / 2 : ℝ)]) ∧
    (∀ i : Fin 1, spsaBetaPlus 1 (1 / 4) < 2 * (![(1 / 2 : ℝ)] i)) ∧
    (∀ᵐ ω ∂errataAssump2P, Tendsto (fun k ↦ errataAssump2XHat k ω) atTop (𝓝 0)) ∧
    ¬ HasBoundedSpsaNoiseMoment errataAssump2P errataLogCoshF errataAssump2C errataAssump2XHat
      errataAssump2Xi errataAssump2EpsPlus errataAssump2EpsMinus ∧
    ¬ ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ (1 : ℝ) ≤
          ‖spsaScaledNoise errataAssump2P (1 / 4) errataAssump2XHat errataAssump2GProcess
            errataAssump2XiHat k ω‖ ^ 2 then
        ‖spsaScaledNoise errataAssump2P (1 / 4) errataAssump2XHat errataAssump2GProcess
          errataAssump2XiHat k ω‖ ^ 2
      else 0 ∂errataAssump2P) atTop (𝓝 0) := by
  have hσ_lim : ∀ᵐ ω ∂errataAssump2P, Tendsto (fun k ↦ errataAssump2P[fun ω' ↦
      (errataAssump2EpsPlus k ω' - errataAssump2EpsMinus k ω') ^ 2 | errataAssump2Filt k] ω)
      atTop (𝓝 (2 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 2) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
    filter_upwards [ae_all_iff.mpr fun k ↦ (errataAssump2_eps_condExp k).2.1] with ω hω
    exact h0.congr fun k ↦ (hω k).symm
  have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℝ) * Optimization.hessianMatrix errataLogCoshF 0 *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = (1 / 2 : ℝ)⁻¹ • Matrix.diagonal ![(1 / 2 : ℝ)] := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, errataLogCoshF_hessian_zero]
    ext i j; fin_cases i; fin_cases j; norm_num
  have hlam : ∀ i : Fin 1, spsaBetaPlus 1 (1 / 4) < 2 * (![(1 / 2 : ℝ)] i) := fun i ↦ by
    fin_cases i; rw [spsaBetaPlus_one]; norm_num
  exact ⟨errataAssump2_isSpsa1AGainSchedule, fun _ hk ↦ errataAssump2A_of_pos hk,
    fun _ hk ↦ errataAssump2C_of_pos hk, by norm_num, errataAssump2_adapted.1,
    errataAssump2_adapted.2.1, errataAssump2_adapted.2.2.2.1, errataAssump2_xi_indep,
    errataAssump2_xi_law, errataAssump2_adapted.2.2.2.2.1, errataAssump2_adapted.2.2.2.2.2,
    fun k ↦ (errataAssump2_eps_condExp k).1, fun _ _ ↦ rfl, errataAssump2_adapted.2.2.1,
    fun k ↦ (errataAssump2_xiHat_supp_and_cond k).1,
    fun k ↦ (errataAssump2_xiHat_supp_and_cond k).2,
    fun _ ↦ ae_of_all _ fun _ ↦ rfl, errataAssump2_hasBoundedSpsaNoise,
    errataAssump2_hasUniformThirdDeriv, errataLogCosh_isAsymptoticallyStable_and_basin.1,
    errataAssump2_isBoundedAndVisitsBasinIO, hσ_lim, errataAssump2_hasEquicontinuousCondVar,
    by simp, hdiag, hlam, errataAssump2_tendsto_ae,
    errataAssump2_not_hasBoundedSpsaNoiseMoment, errataAssump2_not_lindeberg⟩

end Papers.arxiv_2203_03075
