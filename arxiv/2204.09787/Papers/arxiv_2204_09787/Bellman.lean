module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Trajectory

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bellman Operators, Value Functions, and Value Difference Decomposition

This module formalizes the full-memory and finite-memory Bellman operators
$\mathbb{P}^{\theta, \pi}_h$ and $\mathbb{B}^{\theta, \pi}_h$, the backward value functions
$V^{\theta, \pi}_h$, operator equivalence (`Lemma \ref{blemma}`), expected total reward equality
(`Corollary \ref{coro1}`), and the value difference decomposition (`Lemma \ref{lemma-dec}`) from
Cai, Yang, and Wang (`arXiv:2204.09787v1`).

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.fullBellmanOp`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.finiteBellmanOp`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.valueFun`: Bellman operators and value functions.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.one_le_gamma`: lower bound $1 \le \gamma$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.finiteBellmanOp_integral_of_mem_span`: master
  Bridge-Bellman identity for state densities in the span of the forward basis.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_blemma_cond`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_blemma_traj`: Operators Equivalence
  (`Lemma \ref{blemma}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_coro1_traj`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_coro1_cond`: value-function expectation
  (`Corollary \ref{coro1}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_dec`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_dec_h1_eq_zero`: value difference decomposition
  (`Lemma \ref{lemma-dec}`).

## Source correspondence

* `body.tex` §3.1 and §4.
* `appendix.tex` §C.1, §C.2, and §D.1.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-! ### Bellman Operators, Value Functions, and Lower Bound on $\gamma$ -/

/-- Full-memory Bellman operator $\mathbb{P}^{\theta, \pi}_{m+1}$ (`body.tex:150`). -/
def fullBellmanOp (θ : Θ) (π : DetPolicy O A) (m : ℕ)
    (f : FullHist O A (m + 2) → ℝ) (τ : FullHist O A (m + 1)) : ℝ :=
  let a := π.act (m + 1) τ.toObsHist
  let σ := τ.snocAction a
  ∫ o_next, f (fullHistSnoc σ o_next) * M.condObsGivenSigma θ (m + 1) σ o_next ∂M.μO

@[simp] lemma fullBellmanOp_apply (θ : Θ) (π : DetPolicy O A) (m : ℕ)
    (f : FullHist O A (m + 2) → ℝ) (τ : FullHist O A (m + 1)) :
    M.fullBellmanOp θ π m f τ =
      ∫ o_next, f (fullHistSnoc (τ.snocAction (π.act (m + 1) τ.toObsHist)) o_next) *
        M.condObsGivenSigma θ (m + 1) (τ.snocAction (π.act (m + 1) τ.toObsHist)) o_next
        ∂M.μO := by rfl

lemma measurable_fullBellmanOp [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) :
    Measurable (M.fullBellmanOp θ π m f) := by
  have hact : Measurable (fun p : FullHist O A (m + 1) × O ↦ π.act (m + 1) p.1.toObsHist) :=
    (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp measurable_fst)
  have hm_sig : Measurable (fun p : FullHist O A (m + 1) × S ↦
      M.sigmaStateJointDensity θ (m + 1) (p.1.snocAction (π.act (m + 1) p.1.toObsHist)) p.2) := by
    have hker : Measurable (fun q : (FullHist O A (m + 1) × S) × S ↦
        M.prefixJointDensity θ (m + 1) q.1.1 q.2 *
        M.transDensity θ (m + 1) q.1.2 q.2 (π.act (m + 1) q.1.1.toObsHist)) :=
      ((M.measurable_prefixJointDensity θ (m + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_act_choice ((π.measurable_act (m + 1)).comp
          ((measurable_toObsHist (m + 1)).comp (measurable_fst.comp measurable_fst)))
          fun a ↦ (M.measurable_trans θ (m + 1) a).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [show (fun p : FullHist O A (m + 1) × S ↦
          M.sigmaStateJointDensity θ (m + 1) (p.1.snocAction (π.act (m + 1) p.1.toObsHist)) p.2) =
        fun p ↦ ∫ s, M.prefixJointDensity θ (m + 1) p.1 s *
          M.transDensity θ (m + 1) p.2 s (π.act (m + 1) p.1.toObsHist) ∂M.μS from funext fun p ↦ by
      have hp := snocAction_proj_eq p.1 (π.act (m + 1) p.1.toObsHist)
      rw [M.sigmaStateJointDensity_succ, hp.1, hp.2]]
    exact hker.stronglyMeasurable.integral_prod_right'.measurable
  rw [show M.fullBellmanOp θ π m f = fun τ ↦ ∫ o_next,
      f (fullHistSnoc (τ.snocAction (π.act (m + 1) τ.toObsHist)) o_next) *
        M.condObsGivenSigma θ (m + 1) (τ.snocAction (π.act (m + 1) τ.toObsHist)) o_next ∂M.μO from
    funext (M.fullBellmanOp_apply θ π m f)]
  exact (((hf_meas.comp (measurable_snoc_step measurable_fst hact measurable_snd)).mul
    (M.measurable_condObs_of_joint θ (m + 1)
      (fun τ ↦ τ.snocAction (π.act (m + 1) τ.toObsHist)) hm_sig)).stronglyMeasurable
    |>.integral_prod_right' (ν := M.μO)).measurable

lemma fullBellmanOp_abs_le (θ : Θ) (π : DetPolicy O A) (m : ℕ)
    {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B)
    (τ : FullHist O A (m + 1)) : |M.fullBellmanOp θ π m f τ| ≤ B := by
  let σ := τ.snocAction (π.act (m + 1) τ.toObsHist)
  have hc_int := M.integrable_condObsGivenSigma θ (m + 1) σ
  have hint : Integrable (fun o_next : O ↦ f (fullHistSnoc σ o_next) *
      M.condObsGivenSigma θ (m + 1) σ o_next) M.μO :=
    (hc_int.norm.const_mul B).mono' ((hf_meas.comp ((measurable_fullHistSnoc (m + 1)).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
      hc_int.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _))
  rw [M.fullBellmanOp_apply]
  calc |∫ o_next, f (fullHistSnoc σ o_next) * M.condObsGivenSigma θ (m + 1) σ o_next ∂M.μO|
      ≤ ∫ o_next, B * M.condObsGivenSigma θ (m + 1) σ o_next ∂M.μO :=
        abs_integral_le_integral_abs.trans (integral_mono hint.abs (hc_int.const_mul B) fun o ↦ by
          rw [abs_mul, abs_of_nonneg (M.condObsGivenSigma_nonneg θ (m + 1) σ o)]
          exact mul_le_mul_of_nonneg_right (hf_bdd _) (M.condObsGivenSigma_nonneg θ (m + 1) σ o))
    _ = B := by rw [integral_const_mul, M.condObsGivenSigma_integral_one, mul_one]

/-- Finite-memory Bellman operator $\mathbb{B}^{\theta, \pi}_{m+1}$ (`body.tex:207`). -/
def finiteBellmanOp {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) (m : ℕ)
    (f : FullHist O A (m + 2) → ℝ) (τ : FullHist O A (m + 1)) : ℝ :=
  ∫ o_tilde, ∫ o_next,
    f (fullHistSnoc ((tailMirror τ o_tilde).snocAction
        (π.act (m + 1) (tailMirror τ o_tilde).toObsHist)) o_next) *
      M.bridgeKernelB A2 θ (m + 1) (π.act (m + 1) (tailMirror τ o_tilde).toObsHist)
        τ.lastObs o_tilde o_next ∂M.μO ∂M.μO

@[simp] lemma finiteBellmanOp_apply {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) (m : ℕ)
    (f : FullHist O A (m + 2) → ℝ) (τ : FullHist O A (m + 1)) :
    M.finiteBellmanOp A2 θ π m f τ =
      ∫ o_tilde, ∫ o_next,
        f (fullHistSnoc ((tailMirror τ o_tilde).snocAction
            (π.act (m + 1) (tailMirror τ o_tilde).toObsHist)) o_next) *
          M.bridgeKernelB A2 θ (m + 1) (π.act (m + 1) (tailMirror τ o_tilde).toObsHist)
            τ.lastObs o_tilde o_next ∂M.μO ∂M.μO := by rfl

lemma measurable_finiteBellmanOp [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) :
    Measurable (M.finiteBellmanOp A2 θ π m f) := by
  have htm := measurable_tailMirror (O := O) (A := A) m
  have hact : Measurable (fun q : (FullHist O A (m + 1) × O) × O ↦
      π.act (m + 1) (tailMirror q.1.1 q.1.2).toObsHist) :=
    (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp (htm.comp measurable_fst))
  have hb := measurable_act_choice hact fun a ↦ (M.measurable_bridgeKernelB A2 θ (m + 1) a).comp
    (((measurable_lastObs m).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact ((hf_meas.comp (measurable_snoc_step (htm.comp measurable_fst) hact measurable_snd)).mul hb)
    |>.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

/-- Joint Tonelli bound on `twoStepObsDensity * |Z|` over `((O × O) × S)` by `A2.γ`. -/
lemma lintegral_twoStep_mul_abs_Z_le [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) {aTilde : O → A} (ha : Measurable aTilde) (o : O) :
    ∫⁻ w : (O × O) × S,
      ENNReal.ofReal (M.twoStepObsDensity θ h (aTilde w.1.1) w.2 w.1.1 w.1.2 * |A2.Z θ h w.2 o|)
      ∂((M.μO.prod M.μO).prod M.μS) ≤ ENNReal.ofReal A2.γ := by
  have hm_d : Measurable (fun w : (O × O) × S ↦
      M.twoStepObsDensity θ h (aTilde w.1.1) w.2 w.1.1 w.1.2 * |A2.Z θ h w.2 o|) :=
    (measurable_act_choice (ha.comp (measurable_fst.comp measurable_fst)) fun a ↦
      (M.measurable_twoStepObsDensity θ h a).comp (measurable_snd.prodMk measurable_fst)).mul
      (continuous_abs.measurable.comp
        ((A2.measurable_Z θ h).comp (measurable_snd.prodMk measurable_const)))
  rw [MeasureTheory.lintegral_prod_symm _ hm_d.ennreal_ofReal.aemeasurable]
  simp_rw [fun s ↦ show ∫⁻ r : O × O, ENNReal.ofReal
      (M.twoStepObsDensity θ h (aTilde r.1) s r.1 r.2 * |A2.Z θ h s o|) ∂(M.μO.prod M.μO) =
      ENNReal.ofReal |A2.Z θ h s o| by
    simp_rw [mul_comm (M.twoStepObsDensity _ _ _ s _ _)]
    exact lintegral_ofReal_mul_eq_of_one (abs_nonneg _)
      (M.lintegral_twoStepObsDensity_policy θ h ha s)]
  rw [← ofReal_integral_eq_lintegral_ofReal (A2.integrable_Z_left θ h o).abs
    (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (A2.l1_Z_le θ h o)

/-- Policy-dependent $L^1$ bound on `bridgeKernelB` for any measurable action map
`aTilde : O → A`. -/
lemma lintegral_abs_bridgeKernelB_policy_le [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) {aTilde : O → A} (ha : Measurable aTilde) (o : O) :
    ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h (aTilde p.1) o p.1 p.2|
      ∂(M.μO.prod M.μO) ≤ ENNReal.ofReal A2.γ := by
  have hm_d : Measurable (fun w : (O × O) × S ↦
      M.twoStepObsDensity θ h (aTilde w.1.1) w.2 w.1.1 w.1.2 * |A2.Z θ h w.2 o|) :=
    (measurable_act_choice (ha.comp (measurable_fst.comp measurable_fst)) fun a ↦
      (M.measurable_twoStepObsDensity θ h a).comp (measurable_snd.prodMk measurable_fst)).mul
      (continuous_abs.measurable.comp
        ((A2.measurable_Z θ h).comp (measurable_snd.prodMk measurable_const)))
  calc ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h (aTilde p.1) o p.1 p.2|
        ∂(M.μO.prod M.μO)
      ≤ ∫⁻ p : O × O, ∫⁻ s : S, ENNReal.ofReal (M.twoStepObsDensity θ h (aTilde p.1) s p.1 p.2 *
          |A2.Z θ h s o|) ∂M.μS ∂(M.μO.prod M.μO) := by
        refine lintegral_mono fun p ↦ ?_
        have h1 : |M.bridgeKernelB A2 θ h (aTilde p.1) o p.1 p.2| ≤
            ∫ s, M.twoStepObsDensity θ h (aTilde p.1) s p.1 p.2 * |A2.Z θ h s o| ∂M.μS := by
          rw [M.bridgeKernelB_apply]
          exact abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae
            (ae_of_all _ fun s ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg _ _ _ s _ _)])))
        refine (ENNReal.ofReal_le_ofReal h1).trans ?_
        by_cases hI : Integrable (fun s ↦ M.twoStepObsDensity θ h (aTilde p.1) s p.1 p.2 *
            |A2.Z θ h s o|) M.μS
        · rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun s ↦
            mul_nonneg (M.twoStepObsDensity_nonneg _ _ _ s _ _) (abs_nonneg _))]
        · rw [integral_undef hI, ENNReal.ofReal_zero]; exact zero_le
    _ ≤ ENNReal.ofReal A2.γ := by
        rw [← MeasureTheory.lintegral_prod _ hm_d.ennreal_ofReal.aemeasurable]
        exact M.lintegral_twoStep_mul_abs_Z_le A2 θ h ha o

lemma finiteBellmanOp_abs_le [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {f : FullHist O A (m + 2) → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) (τ : FullHist O A (m + 1)) :
    |M.finiteBellmanOp A2 θ π m f τ| ≤ A2.γ * B := by
  let aTilde : O → A := fun o₁ ↦ π.act (m + 1) (tailMirror τ o₁).toObsHist
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hf_bdd (fullHistSnoc (τ.snocAction (π.act (m + 1) τ.toObsHist)) τ.lastObs))
  have htm : Measurable (fun o₁ : O ↦ tailMirror τ o₁) :=
    (measurable_tailMirror m).comp (measurable_const.prodMk measurable_id)
  have ha : Measurable aTilde :=
    (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp htm)
  have hm_f : Measurable (fun p : O × O ↦
      f (fullHistSnoc ((tailMirror τ p.1).snocAction (aTilde p.1)) p.2)) :=
    hf_meas.comp (measurable_snoc_step (htm.comp measurable_fst) (ha.comp measurable_fst)
      measurable_snd)
  have hm_b : Measurable (fun p : O × O ↦
      M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2) :=
    measurable_act_choice (ha.comp measurable_fst) fun a ↦
      (M.measurable_bridgeKernelB A2 θ (m + 1) a).comp (measurable_const.prodMk measurable_id)
  have hlint_b := M.lintegral_abs_bridgeKernelB_policy_le A2 θ (m + 1) ha τ.lastObs
  have hint_b : Integrable (fun p : O × O ↦
      M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2) (M.μO.prod M.μO) :=
    ⟨hm_b.aestronglyMeasurable, by
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using
        lt_of_le_of_lt hlint_b ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (fun p : O × O ↦
      f (fullHistSnoc ((tailMirror τ p.1).snocAction (aTilde p.1)) p.2) *
        M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2) (M.μO.prod M.μO) :=
    (hint_b.norm.const_mul B).mono' (hm_f.mul hm_b).aestronglyMeasurable (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _))
  have hb_l1 : ∫ p : O × O, |M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2|
      ∂(M.μO.prod M.μO) ≤ A2.γ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_b.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
      at hlint_b
    exact (ENNReal.ofReal_le_ofReal_iff A2.γ_pos.le).mp hlint_b
  rw [M.finiteBellmanOp_apply, ← integral_prod _ hint_prod]
  calc |∫ p : O × O, f (fullHistSnoc ((tailMirror τ p.1).snocAction (aTilde p.1)) p.2) *
          M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2 ∂(M.μO.prod M.μO)|
      ≤ ∫ p : O × O, B * |M.bridgeKernelB A2 θ (m + 1) (aTilde p.1) τ.lastObs p.1 p.2|
          ∂(M.μO.prod M.μO) :=
        abs_integral_le_integral_abs.trans (integral_mono hint_prod.abs (hint_b.abs.const_mul B)
          fun _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _))
    _ ≤ A2.γ * B := by rw [integral_const_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hb_l1 hB

/-- Backward value function $V^{\theta, \pi}_{m+1}$ (`body.tex:271`), defined recursively from
`m = M.H` (`fullHistTotalReward M.reward M.H`) downward via `finiteBellmanOp`. -/
def valueFun {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) :
    ∀ m : ℕ, FullHist O A (m + 1) → ℝ := fun m ↦
  if _hm : m < M.H then M.finiteBellmanOp A2 θ π m (valueFun A2 θ π (m + 1))
  else if hEq : m = M.H then fun τ ↦ fullHistTotalReward M.reward M.H (hEq ▸ τ)
  else fun _ ↦ 0
termination_by m => M.H - m

@[simp] lemma valueFun_H {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) (τ : FullHist O A (M.H + 1)) :
    M.valueFun A2 θ π M.H τ = fullHistTotalReward M.reward M.H τ := by rw [valueFun]; simp

lemma valueFun_step {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A)
    {m : ℕ} (hm : m < M.H) (τ : FullHist O A (m + 1)) :
    M.valueFun A2 θ π m τ = M.finiteBellmanOp A2 θ π m (M.valueFun A2 θ π (m + 1)) τ := by
  rw [valueFun]; simp [hm]

/-- Lower bound $1 \le \gamma$ from Assumption 1 and Assumption 2. -/
theorem one_le_gamma {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) : (1 : ℝ) ≤ A2.γ := by
  let i₀ : Fin ds := ⟨0, A1.ds_pos⟩
  have hf_int : Integrable (A1.ψ i₀) M.μS := integrable_of_integral_eq_one (A1.ψ_integral i₀)
  have h1 : ∫ s, ‖A1.ψ i₀ s‖ ∂M.μS = 1 := by
    simp_rw [Real.norm_of_nonneg (A1.ψ_nonneg i₀ _)]; exact A1.ψ_integral i₀
  have hinv := HasInvertibleEmission.bridgeOp_comp_emissionOp M A2
    (θ := M.thetaStar) (h := 1) le_rfl M.H_pos (Submodule.subset_span ⟨i₀, rfl⟩)
  calc (1 : ℝ) = ∫ s, ‖M.bridgeFun A2.Z M.thetaStar 1 (M.emissionFun M.thetaStar 1 (A1.ψ i₀)) s‖
          ∂M.μS := by rw [hinv, h1]
    _ ≤ A2.γ * ∫ o, ‖M.emissionFun M.thetaStar 1 (A1.ψ i₀) o‖ ∂M.μO :=
        M.l1_norm_bridgeFun_le A2.measurable_Z (fun θ h o ↦ by
          simpa [Real.norm_eq_abs] using A2.l1_Z_le θ h o) A2.integrable_Z_left
          (M.integrable_emissionFun hf_int)
    _ ≤ A2.γ := by
        have hle := M.l1_norm_emissionFun_le (θ := M.thetaStar) (h := 1) hf_int
        simpa only [h1, mul_one] using mul_le_mul_of_nonneg_left hle A2.γ_pos.le

lemma measurable_valueFun [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) : Measurable (M.valueFun A2 θ π m) := by
  by_cases hle : m ≤ M.H
  · obtain ⟨k, hk⟩ : ∃ k, M.H - m = k := ⟨M.H - m, rfl⟩
    induction k generalizing m with
    | zero =>
      obtain rfl : m = M.H := by omega
      rw [show M.valueFun A2 θ π M.H = fullHistTotalReward M.reward M.H from
        funext (M.valueFun_H A2 θ π)]; exact measurable_fullHistTotalReward M.measurable_reward M.H
    | succ k ih =>
      have hm : m < M.H := by omega
      rw [show M.valueFun A2 θ π m = M.finiteBellmanOp A2 θ π m (M.valueFun A2 θ π (m + 1)) from
        funext (M.valueFun_step A2 θ π hm)]
      exact M.measurable_finiteBellmanOp A2 θ π m (ih (m + 1) (by omega) (by omega))
  · rw [show M.valueFun A2 θ π m = fun _ ↦ 0 from funext fun _ ↦ by
      rw [valueFun]; simp [show ¬m < M.H by omega, show m ≠ M.H by omega]]
    exact measurable_const

lemma valueFun_abs_le_pow [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m ≤ M.H) (τ : FullHist O A (m + 1)) :
    |M.valueFun A2 θ π m τ| ≤ A2.γ ^ (M.H - m) * (M.H : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, M.H - m = k := ⟨M.H - m, rfl⟩
  induction k generalizing m with
  | zero =>
    obtain rfl : m = M.H := by omega
    rw [M.valueFun_H, Nat.sub_self, pow_zero, one_mul,
      abs_of_nonneg (fullHistTotalReward_nonneg M.reward_nonneg M.H τ)]
    exact fullHistTotalReward_le M.reward_le_one M.H τ
  | succ k ih =>
    have hlt : m < M.H := by omega
    have hk' : M.H - (m + 1) = k := by omega
    rw [M.valueFun_step A2 θ π hlt, hk, pow_succ', mul_assoc, ← hk']
    exact M.finiteBellmanOp_abs_le A2 θ π m (M.measurable_valueFun A2 θ π (m + 1))
      (fun τ' ↦ ih (m := m + 1) (by omega) τ' hk') τ

/-! ### Bridge-Bellman Identity, Operators Equivalence, Corollary 1, and Value Decomposition -/

/-- Master Bridge-Bellman equivalence for any integrable nonnegative state density
$p \in \mathrm{span}(\psi)$: integrating $\mathbb{B}^{\theta, \pi}_{m+1} f(\sigma, \cdot)$ against
$\mathbb{O}^\theta_{m+1} p$ equals the two-step observation expectation under $p$. -/
theorem finiteBellmanOp_integral_of_mem_span [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H) (σ : PreActionHist O A m)
    {p : S → ℝ} (hp_nn : ∀ s, 0 ≤ p s) (hp_int : Integrable p M.μS)
    (hp_span : p ∈ Submodule.span ℝ (Set.range A1.ψ))
    {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ o, M.finiteBellmanOp A2 θ π m f (fullHistSnoc σ o) * M.emissionFun θ (m + 1) p o ∂M.μO =
    ∫ o_tilde, ∫ o_next,
      f (fullHistSnoc ((fullHistSnoc σ o_tilde).snocAction
          (π.act (m + 1) (fullHistSnoc σ o_tilde).toObsHist)) o_next) *
        (∫ s, p s * M.twoStepObsDensity θ (m + 1)
          (π.act (m + 1) (fullHistSnoc σ o_tilde).toObsHist) s o_tilde o_next ∂M.μS)
      ∂M.μO ∂M.μO := by
  let aTilde : O → A := fun o₁ ↦ π.act (m + 1) (fullHistSnoc σ o₁).toObsHist
  let F : O × O → ℝ := fun r ↦ f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2)
  let q : O → ℝ := M.emissionFun θ (m + 1) p
  have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
    (measurable_fullHistSnoc m).comp (measurable_const.prodMk measurable_id)
  have ha : Measurable aTilde :=
    (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp hsnoc)
  have hm_F : Measurable F :=
    hf_meas.comp (measurable_snoc_step (hsnoc.comp measurable_fst) (ha.comp measurable_fst)
      measurable_snd)
  have hq_int : Integrable q M.μO := M.integrable_emissionFun hp_int
  have hq_nn : ∀ o, 0 ≤ q o := fun o ↦ by
    rw [show q o = ∫ s, M.emitDensity θ (m + 1) o s * p s ∂M.μS from M.emissionFun_apply ..]
    exact integral_nonneg fun s ↦ mul_nonneg (M.emit_nonneg _ _ _ _) (hp_nn s)
  let H : O × ((O × O) × S) → ℝ := fun x ↦
    F x.2.1 * M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2 x.2.1.1 x.2.1.2 *
      A2.Z θ (m + 1) x.2.2 x.1 * q x.1
  have hm_2s : Measurable (fun x : O × ((O × O) × S) ↦
      M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2 x.2.1.1 x.2.1.2) :=
    measurable_act_choice (ha.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
      fun a ↦ (M.measurable_twoStepObsDensity θ (m + 1) a).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hm_Z : Measurable (fun x : O × ((O × O) × S) ↦ A2.Z θ (m + 1) x.2.2 x.1) :=
    (A2.measurable_Z θ (m + 1)).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have hH_int : Integrable H (M.μO.prod ((M.μO.prod M.μO).prod M.μS)) := by
    refine ⟨(((hm_F.comp (measurable_fst.comp measurable_snd)).mul hm_2s).mul hm_Z)
      |>.aestronglyMeasurable.mul hq_int.aestronglyMeasurable.comp_fst, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let bound : O × ((O × O) × S) → ℝ≥0∞ := fun x ↦
      (ENNReal.ofReal (max B 0) * ENNReal.ofReal (q x.1)) *
        ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2 x.2.1.1 x.2.1.2 *
          |A2.Z θ (m + 1) x.2.2 x.1|)
    have hm_bound : AEMeasurable bound (M.μO.prod ((M.μO.prod M.μO).prod M.μS)) :=
      (aemeasurable_const.mul hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_fst).mul
        (hm_2s.mul (continuous_abs.measurable.comp hm_Z)).ennreal_ofReal.aemeasurable
    have hle_b : ∀ x, ‖H x‖ₑ ≤ bound x := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      have h1 : |H x| ≤ max B 0 * q x.1 *
          (M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2 x.2.1.1 x.2.1.2 *
            |A2.Z θ (m + 1) x.2.2 x.1|) := by
        dsimp only [H]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg _ _ _ _ _ _),
          abs_of_nonneg (hq_nn _)]
        have hFb : |F x.2.1| ≤ max B 0 := (hf_bdd _).trans (le_max_left _ _)
        calc |F x.2.1| * M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2 x.2.1.1 x.2.1.2 *
              |A2.Z θ (m + 1) x.2.2 x.1| * q x.1
            = |F x.2.1| * (q x.1 * (M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2
                x.2.1.1 x.2.1.2 * |A2.Z θ (m + 1) x.2.2 x.1|)) := by ring
          _ ≤ max B 0 * (q x.1 * (M.twoStepObsDensity θ (m + 1) (aTilde x.2.1.1) x.2.2
                x.2.1.1 x.2.1.2 * |A2.Z θ (m + 1) x.2.2 x.1|)) :=
              mul_le_mul_of_nonneg_right hFb (mul_nonneg (hq_nn _)
                (mul_nonneg (M.twoStepObsDensity_nonneg _ _ _ _ _ _) (abs_nonneg _)))
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (mul_nonneg (le_max_right B 0) (hq_nn x.1)),
        ENNReal.ofReal_mul (le_max_right B 0)]
    refine (lintegral_mono hle_b).trans_lt ?_
    rw [MeasureTheory.lintegral_prod _ hm_bound]
    have hinner : ∀ o : O, ∫⁻ w : (O × O) × S, bound (o, w) ∂((M.μO.prod M.μO).prod M.μS) ≤
        (ENNReal.ofReal (max B 0) * ENNReal.ofReal A2.γ) * ENNReal.ofReal (q o) := fun o ↦ by
      rw [show (fun w : (O × O) × S ↦ bound (o, w)) = fun w ↦
          (ENNReal.ofReal (max B 0) * ENNReal.ofReal (q o)) *
            ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
              |A2.Z θ (m + 1) w.2 o|) from rfl,
        lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
      calc _ ≤ (ENNReal.ofReal (max B 0) * ENNReal.ofReal (q o)) * ENNReal.ofReal A2.γ :=
            mul_le_mul_of_nonneg_left (M.lintegral_twoStep_mul_abs_Z_le A2 θ (m + 1) ha o) zero_le
        _ = _ := by ring
    refine (lintegral_mono hinner).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top]),
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hLHS : ∫ x, H x ∂(M.μO.prod ((M.μO.prod M.μO).prod M.μS)) =
      ∫ o, M.finiteBellmanOp A2 θ π m f (fullHistSnoc σ o) * q o ∂M.μO := by
    rw [integral_prod _ hH_int]
    refine integral_congr_ae ?_
    filter_upwards [hH_int.prod_right_ae] with o ho
    rw [integral_prod _ ho]
    have h_inner : ∀ r : O × O, ∫ s : S, H (o, (r, s)) ∂M.μS =
        (F r * M.bridgeKernelB A2 θ (m + 1) (aTilde r.1) o r.1 r.2) * q o := fun r ↦ by
      rw [show (fun s : S ↦ H (o, (r, s))) = fun s ↦ (F r * q o) *
          (M.twoStepObsDensity θ (m + 1) (aTilde r.1) s r.1 r.2 * A2.Z θ (m + 1) s o) from
        funext fun s ↦ by simp only [H]; ring, integral_const_mul, ← M.bridgeKernelB_apply]; ring
    simp_rw [h_inner]
    by_cases hq0 : q o = 0
    · simp [hq0]
    · have hint_fb : Integrable (fun r : O × O ↦
          F r * M.bridgeKernelB A2 θ (m + 1) (aTilde r.1) o r.1 r.2) (M.μO.prod M.μO) :=
        ((ho.integral_prod_left.congr (ae_of_all _ h_inner)).div_const (q o)).congr
          (ae_of_all _ fun r ↦ mul_div_cancel_right₀ _ hq0)
      rw [integral_mul_const, integral_prod _ hint_fb, M.finiteBellmanOp_apply]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun o₁ ↦
        integral_congr_ae (ae_of_all _ fun o₂ ↦ ?_))
      simp only [F, aTilde, tailMirror_fullHistSnoc, lastObs_fullHistSnoc]
  have hRHS : ∫ x, H x ∂(M.μO.prod ((M.μO.prod M.μO).prod M.μS)) =
      ∫ o₁, ∫ o₂, F (o₁, o₂) * (∫ s, p s *
        M.twoStepObsDensity θ (m + 1) (aTilde o₁) s o₁ o₂ ∂M.μS) ∂M.μO ∂M.μO := by
    rw [integral_prod_symm _ hH_int]
    have h_o : ∀ w : (O × O) × S, ∫ o : O, H (o, w) ∂M.μO =
        F w.1 * (p w.2 * M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2) := fun w ↦ by
      rw [show (fun o : O ↦ H (o, w)) = fun o ↦
          (F w.1 * M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2) *
            (A2.Z θ (m + 1) w.2 o * q o) from funext fun o ↦ by simp only [H]; ring,
        integral_const_mul, A2.left_inv_on_span θ (m + 1) (by omega) (by omega) p hp_span w.2]; ring
    have hint_w : Integrable (fun w : (O × O) × S ↦ F w.1 * (p w.2 *
        M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2))
        ((M.μO.prod M.μO).prod M.μS) := hH_int.integral_prod_right.congr (ae_of_all _ h_o)
    simp_rw [h_o]; rw [integral_prod _ hint_w]; simp_rw [integral_const_mul]
    exact integral_prod _ (hint_w.integral_prod_left.congr (ae_of_all _ fun _ ↦ by
      dsimp only; exact integral_const_mul _ _))
  exact hLHS.symm.trans hRHS

private lemma integrable_prefixJointDensity_snoc_ae [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (m : ℕ) (σ : PreActionHist O A m)
    (hsig_int : Integrable (M.sigmaStateJointDensity θ m σ) M.μS) :
    ∀ᵐ o₁ ∂M.μO, Integrable (M.prefixJointDensity θ (m + 1) (fullHistSnoc σ o₁)) M.μS := by
  have hm_se : Measurable (fun p : O × S ↦
      M.sigmaStateJointDensity θ m σ p.2 * M.emitDensity θ (m + 1) p.1 p.2) :=
    ((M.measurable_sigmaStateJointDensity θ m).comp (measurable_const.prodMk measurable_snd)).mul
      (M.measurable_emit θ (m + 1))
  have hse_lt : ∫⁻ o₁ : O, ∫⁻ s : S, ENNReal.ofReal
      (M.sigmaStateJointDensity θ m σ s * M.emitDensity θ (m + 1) o₁ s) ∂M.μS ∂M.μO < ∞ := by
    rw [← MeasureTheory.lintegral_prod _ hm_se.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_se.ennreal_ofReal.aemeasurable]
    simp_rw [fun s ↦ lintegral_ofReal_mul_eq_of_one (M.sigmaStateJointDensity_nonneg θ m σ s)
      (M.lintegral_emit_eq_one θ (m + 1) s)]
    rw [← ofReal_integral_eq_lintegral_ofReal hsig_int
      (ae_of_all _ fun s ↦ M.sigmaStateJointDensity_nonneg θ m σ s)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hm_se.ennreal_ofReal.lintegral_prod_right' hse_lt.ne] with o₁ ho₁
  rw [show M.prefixJointDensity θ (m + 1) (fullHistSnoc σ o₁) =
      fun s ↦ M.sigmaStateJointDensity θ m σ s * M.emitDensity θ (m + 1) o₁ s from
    funext fun s ↦ M.prefixJointDensity_fullHistSnoc θ m σ o₁ s]
  exact integrable_of_lintegral_lt_top
    (hm_se.comp (measurable_const (a := o₁) |>.prodMk measurable_id)).aestronglyMeasurable
    (fun s ↦ mul_nonneg (M.sigmaStateJointDensity_nonneg θ m σ s)
      (M.emit_nonneg θ (m + 1) o₁ s)) ho₁

private lemma sigmaMarginalDensity_snoc_eq (θ : Θ) (m : ℕ) (σ : PreActionHist O A m) (o₁ : O)
    (a₁ : A) (hsig_int : Integrable (M.sigmaStateJointDensity θ m σ) M.μS)
    (hp1_int : Integrable (M.prefixJointDensity θ (m + 1) (fullHistSnoc σ o₁)) M.μS) :
    Integrable (M.sigmaStateJointDensity θ (m + 1) ((fullHistSnoc σ o₁).snocAction a₁)) M.μS ∧
      M.sigmaMarginalDensity θ (m + 1) ((fullHistSnoc σ o₁).snocAction a₁) =
        M.sigmaMarginalDensity θ m σ * M.condObsGivenSigma θ m σ o₁ := by
  have hproj := snocAction_proj_eq (fullHistSnoc σ o₁) a₁
  have ⟨hsig1_int, hmarg1⟩ := M.integrable_sigmaStateJointDensity_of_prefix θ m
    ((fullHistSnoc σ o₁).snocAction a₁) (by rwa [hproj.1])
  rw [hproj.1] at hmarg1
  refine ⟨hsig1_int, ?_⟩
  rw [hmarg1, show (fun s ↦ M.prefixJointDensity θ (m + 1) (fullHistSnoc σ o₁) s) =
      fun s ↦ M.sigmaStateJointDensity θ m σ s * M.emitDensity θ (m + 1) o₁ s from
    funext fun s ↦ M.prefixJointDensity_fullHistSnoc θ m σ o₁ s]
  exact M.sigmaStateJoint_emit_eq θ m σ o₁ hsig_int

/-- Conditional Operators Equivalence (`Lemma \ref{blemma}`, `body.tex:232-240`,
`appendix.tex:581-633`) given $\sigma_m$ with positive marginal density and integrable transition
integrand. -/
theorem lemma_blemma_cond [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H) (σ : PreActionHist O A m)
    (hpos : M.sigmaMarginalDensity θ m σ ≠ 0)
    (hint : ∀ (m' : ℕ) (hm' : m = m' + 1) (s' : S), Integrable (fun s ↦
      M.prefixJointDensity θ (m' + 1) ⟨(hm' ▸ σ).obs, fun i ↦ (hm' ▸ σ).acts i.castSucc⟩ s *
        M.transDensity θ (m' + 1) s' s ((hm' ▸ σ).acts (Fin.last m'))) M.μS)
    {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ o, M.finiteBellmanOp A2 θ π m f (fullHistSnoc σ o) * M.condObsGivenSigma θ m σ o ∂M.μO =
    ∫ o, M.fullBellmanOp θ π m f (fullHistSnoc σ o) * M.condObsGivenSigma θ m σ o ∂M.μO := by
  have hsig_int : Integrable (M.sigmaStateJointDensity θ m σ) M.μS := by
    by_contra hn; rw [M.sigmaMarginalDensity_def] at hpos; exact hpos (integral_undef hn)
  have hmaster := M.finiteBellmanOp_integral_of_mem_span A2 θ π hm σ
    (M.condStateGivenSigma_nonneg θ m σ) (M.integrable_condStateGivenSigma θ m σ)
    (M.condStateGivenSigma_mem_span A1 θ m (by omega) σ hint) hf_meas hf_bdd
  rw [show M.emissionFun θ (m + 1) (M.condStateGivenSigma θ m σ) = M.condObsGivenSigma θ m σ from
    funext fun o ↦ by rw [M.emissionFun_apply, M.condObsGivenSigma_apply]] at hmaster
  rw [hmaster]
  refine integral_congr_ae ?_
  filter_upwards [M.integrable_prefixJointDensity_snoc_ae θ m σ hsig_int] with o₁ hp1_int
  let τ₁ := fullHistSnoc σ o₁
  let a₁ := π.act (m + 1) τ₁.toObsHist
  let σ₁ := τ₁.snocAction a₁
  have hproj := snocAction_proj_eq τ₁ a₁
  obtain ⟨hsig1_int, hmarg1_eq⟩ := M.sigmaMarginalDensity_snoc_eq θ m σ o₁ a₁ hsig_int hp1_int
  let K : O × (S × S) → ℝ := fun q ↦ M.prefixJointDensity θ (m + 1) τ₁ q.2.1 *
    M.transDensity θ (m + 1) q.2.2 q.2.1 a₁ * M.emitDensity θ (m + 2) q.1 q.2.2
  have hm_K : Measurable K :=
    (((M.measurable_prefixJointDensity θ (m + 1)).comp
        (measurable_const.prodMk (measurable_fst.comp measurable_snd))).mul
      ((M.measurable_trans θ (m + 1) a₁).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))).mul
      ((M.measurable_emit θ (m + 2)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hK_lt : ∫⁻ o₂ : O, ∫⁻ r : S × S, ENNReal.ofReal (K (o₂, r)) ∂(M.μS.prod M.μS) ∂M.μO < ∞ := by
    rw [← MeasureTheory.lintegral_prod _ hm_K.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_K.ennreal_ofReal.aemeasurable]
    dsimp only [K]
    simp_rw [fun r : S × S ↦ lintegral_ofReal_mul_eq_of_one
      (mul_nonneg (M.prefixJointDensity_nonneg θ (m + 1) τ₁ r.1)
        (M.trans_nonneg θ (m + 1) r.2 r.1 a₁)) (M.lintegral_emit_eq_one θ (m + 2) r.2)]
    have hm_pt : Measurable (fun r : S × S ↦ ENNReal.ofReal (M.prefixJointDensity θ (m + 1) τ₁ r.1 *
        M.transDensity θ (m + 1) r.2 r.1 a₁)) :=
      (((M.measurable_prefixJointDensity θ (m + 1)).comp
          (measurable_const.prodMk measurable_fst)).mul
        ((M.measurable_trans θ (m + 1) a₁).comp
          (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
    rw [MeasureTheory.lintegral_prod _ hm_pt.aemeasurable]
    simp_rw [fun s ↦ lintegral_ofReal_mul_eq_of_one (M.prefixJointDensity_nonneg θ (m + 1) τ₁ s)
      (M.lintegral_trans_eq_one θ (m + 1) s a₁)]
    rw [← ofReal_integral_eq_lintegral_ofReal hp1_int
      (ae_of_all _ fun s ↦ M.prefixJointDensity_nonneg θ (m + 1) τ₁ s)]
    exact ENNReal.ofReal_lt_top
  have hinner : ∀ᵐ o₂ ∂M.μO,
      ∫ s, M.condStateGivenSigma θ m σ s * M.twoStepObsDensity θ (m + 1) a₁ s o₁ o₂ ∂M.μS =
        M.condObsGivenSigma θ m σ o₁ * M.condObsGivenSigma θ (m + 1) σ₁ o₂ := by
    filter_upwards [ae_lt_top hm_K.ennreal_ofReal.lintegral_prod_right' hK_lt.ne] with o₂ ho₂
    have hKo2_int : Integrable (fun r : S × S ↦ K (o₂, r)) (M.μS.prod M.μS) :=
      integrable_of_lintegral_lt_top
        (hm_K.comp (measurable_const (a := o₂) |>.prodMk measurable_id)).aestronglyMeasurable
        (fun _ ↦ mul_nonneg (mul_nonneg (M.prefixJointDensity_nonneg _ _ _ _)
          (M.trans_nonneg _ _ _ _ _)) (M.emit_nonneg _ _ _ _)) ho₂
    rw [show (fun s : S ↦
            M.condStateGivenSigma θ m σ s * M.twoStepObsDensity θ (m + 1) a₁ s o₁ o₂) =
          fun s ↦ (M.sigmaMarginalDensity θ m σ)⁻¹ * ∫ s', K (o₂, (s, s')) ∂M.μS from
        funext fun s ↦ by
          rw [M.condStateGivenSigma_def, M.twoStepObsDensity_apply]; simp only [hpos, ↓reduceIte]
          rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul]; congr 1; ext s'
          dsimp only [K, τ₁]; rw [M.prefixJointDensity_fullHistSnoc θ m σ o₁ s]; ring,
      integral_const_mul, integral_integral_swap hKo2_int,
      show (fun s' : S ↦ ∫ s, K (o₂, (s, s')) ∂M.μS) =
        fun s' ↦ M.sigmaStateJointDensity θ (m + 1) σ₁ s' * M.emitDensity θ (m + 2) o₂ s' from
        funext fun s' ↦ by
          rw [M.sigmaStateJointDensity_succ, hproj.1, hproj.2, ← integral_mul_const],
      M.sigmaStateJoint_emit_eq θ (m + 1) σ₁ o₂ hsig1_int, hmarg1_eq]
    field_simp [hpos]
  calc ∫ o₂, f (fullHistSnoc σ₁ o₂) * (∫ s, M.condStateGivenSigma θ m σ s *
          M.twoStepObsDensity θ (m + 1) a₁ s o₁ o₂ ∂M.μS) ∂M.μO
      = ∫ o₂, f (fullHistSnoc σ₁ o₂) *
          (M.condObsGivenSigma θ m σ o₁ * M.condObsGivenSigma θ (m + 1) σ₁ o₂) ∂M.μO := by
        refine integral_congr_ae ?_; filter_upwards [hinner] with o₂ ho₂; rw [ho₂]
    _ = M.fullBellmanOp θ π m f τ₁ * M.condObsGivenSigma θ m σ o₁ := by
        rw [M.fullBellmanOp_apply, ← integral_mul_const]; congr 1; ext o₂; ring

/-- Unconditional $h = 1$ (`m = 0`) version of `lemma_blemma_cond` with zero side conditions. -/
theorem lemma_blemma_cond_zero [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) (σ : PreActionHist O A 0)
    {f : FullHist O A 2 → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ o, M.finiteBellmanOp A2 θ π 0 f (fullHistSnoc σ o) * M.condObsGivenSigma θ 0 σ o ∂M.μO =
    ∫ o, M.fullBellmanOp θ π 0 f (fullHistSnoc σ o) * M.condObsGivenSigma θ 0 σ o ∂M.μO :=
  M.lemma_blemma_cond A2 θ π M.H_pos σ (by
    rw [M.sigmaMarginalDensity_def]; simp_rw [M.sigmaStateJointDensity_zero]
    rw [M.init_integral]; exact one_ne_zero) (fun _ hm' ↦ by omega) hf_meas hf_bdd

private lemma obsRefMeasure_snoc_integral (m : ℕ) {u : ObsHist O (m + 2) → ℝ}
    (hu : Integrable u (obsRefMeasure M.μO (m + 2))) :
    ∫ τo' : ObsHist O (m + 2), u τo' ∂(obsRefMeasure M.μO (m + 2)) =
    ∫ τo : ObsHist O (m + 1), ∫ o' : O, u (Fin.snoc τo o') ∂M.μO ∂(obsRefMeasure M.μO (m + 1)) := by
  let eO := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ O) (Fin.last (m + 1))).symm
  have heO : ∀ o' τo, eO (o', τo) = Fin.snoc τo o' := fun o' τo ↦ by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [eO, MeasurableEquiv.piFinSuccAbove]
  have hu' : Integrable (fun x : O × ObsHist O (m + 1) ↦ u (eO x))
      (M.μO.prod (obsRefMeasure M.μO (m + 1))) :=
    ((M.mp_obs_snoc m).integrable_comp_emb eO.measurableEmbedding).mpr hu
  rw [← (M.mp_obs_snoc m).integral_comp eO.measurableEmbedding u, integral_prod_symm _ hu']
  refine integral_congr_ae (ae_of_all _ fun _ ↦
    integral_congr_ae (ae_of_all _ fun _ ↦ by simp [heO]))

/-- One-step disintegration identity relating the `obsRefMeasure M.μO (m + 2)` expectation of `f`
to the `obsRefMeasure M.μO (m + 1)` expectation of `M.fullBellmanOp θ π m f`. -/
theorem prefixJointDensity_integral_one_step [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {f : FullHist O A (m + 2) → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ τo : ObsHist O (m + 1), ∫ s : S,
      M.fullBellmanOp θ π m f (obsToFullHist π (m + 1) τo) *
        M.prefixJointDensity θ (m + 1) (obsToFullHist π (m + 1) τo) s
      ∂M.μS ∂(obsRefMeasure M.μO (m + 1)) =
    ∫ τo' : ObsHist O (m + 2), ∫ s' : S,
      f (obsToFullHist π (m + 2) τo') *
        M.prefixJointDensity θ (m + 2) (obsToFullHist π (m + 2) τo') s'
      ∂M.μS ∂(obsRefMeasure M.μO (m + 2)) := by
  have hint2 := (M.traj_disintegration_full θ π (m + 1) (g := fun x ↦ f x.1)
    (hf_meas.comp measurable_fst) (fun x ↦ hf_bdd x.1)).1.integral_prod_left
  rw [M.obsRefMeasure_snoc_integral m hint2]
  refine integral_congr_ae ?_
  filter_upwards [M.integrable_prefixJointDensity_ae θ π m] with τo hτo
  let τ := obsToFullHist π (m + 1) τo
  let a := π.act (m + 1) τo
  let σ := τ.snocAction a
  have hproj := snocAction_proj_eq τ a
  obtain ⟨hsig_int, hmarg⟩ := M.integrable_sigmaStateJointDensity_of_prefix θ m σ (by rwa [hproj.1])
  rw [hproj.1] at hmarg
  rw [integral_const_mul, ← hmarg, M.fullBellmanOp_apply,
    show π.act (m + 1) τ.toObsHist = a by simp [τ, FullHist.toObsHist_def, a],
    mul_comm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun o' ↦ ?_); dsimp only
  rw [obsToFullHist_snoc, ← mul_assoc, mul_comm (M.sigmaMarginalDensity θ (m + 1) σ), mul_assoc,
    ← M.sigmaStateJoint_emit_eq θ (m + 1) σ o' hsig_int, ← integral_const_mul]
  congr 1; ext s'; rw [M.prefixJointDensity_fullHistSnoc]

/-- Trajectory-level tower property for the full-memory Bellman operator
$\mathbb{P}^{\theta, \pi}_m$. -/
theorem traj_integral_fullBellmanOp [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) {f : FullHist O A (m + 2) → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ ω : Traj S O (m + 1), M.fullBellmanOp θ π m f (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 1)) =
      ∫ ω : Traj S O (m + 2), f (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 2)) := by
  rw [M.traj_disintegration θ π m (g := fun x ↦ M.fullBellmanOp θ π m f x.1)
      ((M.measurable_fullBellmanOp θ π m hf_meas).comp measurable_fst)
      (fun x ↦ M.fullBellmanOp_abs_le θ π m hf_meas hf_bdd x.1),
    M.prefixJointDensity_integral_one_step θ π m hf_meas hf_bdd,
    ← M.traj_disintegration θ π (m + 1) (g := fun x ↦ f x.1)
      (hf_meas.comp measurable_fst) (fun x ↦ hf_bdd x.1)]

/-- Trajectory-level Operators Equivalence (`Lemma \ref{blemma}`, `body.tex:232-240`):
no extra integrability assumptions beyond `A1` and `A2`. -/
theorem lemma_blemma_traj [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H)
    {f : FullHist O A (m + 2) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    ∫ ω : Traj S O (m + 1), M.finiteBellmanOp A2 θ π m f (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 1)) =
      ∫ ω : Traj S O (m + 1), M.fullBellmanOp θ π m f (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 1)) := by
  rw [M.traj_disintegration θ π m (g := fun x ↦ M.finiteBellmanOp A2 θ π m f x.1)
      ((M.measurable_finiteBellmanOp A2 θ π m hf_meas).comp measurable_fst)
      (fun x ↦ M.finiteBellmanOp_abs_le A2 θ π m hf_meas hf_bdd x.1),
    M.traj_disintegration θ π m (g := fun x ↦ M.fullBellmanOp θ π m f x.1)
      ((M.measurable_fullBellmanOp θ π m hf_meas).comp measurable_fst)
      (fun x ↦ M.fullBellmanOp_abs_le θ π m hf_meas hf_bdd x.1)]
  cases m with
  | zero =>
    let eO := MeasurableEquiv.funUnique (Fin 1) O
    have hmpO : MeasurePreserving eO (obsRefMeasure M.μO 1) M.μO := by
      rw [obsRefMeasure_def]; exact measurePreserving_funUnique M.μO (Fin 1)
    let σ₀ : PreActionHist O A 0 := ⟨Fin.elim0, Fin.elim0⟩
    have hrew : ∀ (g : FullHist O A 1 → ℝ),
        ∫ τo : ObsHist O 1, ∫ s : S, g (obsToFullHist π 1 τo) *
          M.prefixJointDensity θ 1 (obsToFullHist π 1 τo) s ∂M.μS ∂(obsRefMeasure M.μO 1) =
        ∫ o : O, g (fullHistSnoc σ₀ o) * M.condObsGivenSigma θ 0 σ₀ o ∂M.μO := fun g ↦ by
      rw [← hmpO.integral_comp eO.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun τo ↦ ?_); dsimp only
      have hτ : obsToFullHist π 1 τo = fullHistSnoc σ₀ (eO τo) := by
        ext i
        · fin_cases i
          simp only [Fin.zero_eta, Fin.isValue, obsToFullHist_obs, fullHistSnoc_obs,
            Nat.reduceAdd]
          exact (Fin.snoc_last (α := fun _ ↦ O) (τo 0) σ₀.obs).symm
        · exact Fin.elim0 i
      rw [hτ, integral_const_mul, show M.condObsGivenSigma θ 0 σ₀ (eO τo) =
        ∫ s, M.prefixJointDensity θ 1 (fullHistSnoc σ₀ (eO τo)) s ∂M.μS by
          rw [M.condObsGivenSigma_apply]; congr 1; ext s
          rw [M.prefixJointDensity_fullHistSnoc, M.sigmaStateJointDensity_zero,
            M.condStateGivenSigma_def, show M.sigmaMarginalDensity θ 0 σ₀ = 1 by
              rw [M.sigmaMarginalDensity_def]; simp_rw [M.sigmaStateJointDensity_zero]
              exact M.init_integral]; simp [mul_comm]]
    rw [hrew, hrew]; exact M.lemma_blemma_cond_zero A2 θ π σ₀ hf_meas hf_bdd
  | succ m' =>
    have h_int_fb := (M.traj_disintegration_full θ π (m' + 1)
      (g := fun x ↦ M.finiteBellmanOp A2 θ π (m' + 1) f x.1)
      ((M.measurable_finiteBellmanOp A2 θ π (m' + 1) hf_meas).comp measurable_fst)
      (fun x ↦ M.finiteBellmanOp_abs_le A2 θ π (m' + 1) hf_meas hf_bdd x.1)).1.integral_prod_left
    have h_int_pb := (M.traj_disintegration_full θ π (m' + 1)
      (g := fun x ↦ M.fullBellmanOp θ π (m' + 1) f x.1)
      ((M.measurable_fullBellmanOp θ π (m' + 1) hf_meas).comp measurable_fst)
      (fun x ↦ M.fullBellmanOp_abs_le θ π (m' + 1) hf_meas hf_bdd x.1)).1.integral_prod_left
    rw [M.obsRefMeasure_snoc_integral m' h_int_fb, M.obsRefMeasure_snoc_integral m' h_int_pb]
    refine integral_congr_ae ?_
    filter_upwards [M.integrable_prefixJointDensity_ae θ π m'] with τo hτo
    let τ := obsToFullHist π (m' + 1) τo
    let a := π.act (m' + 1) τo
    let σ := τ.snocAction a
    have hproj := snocAction_proj_eq τ a
    have hsig_int := (M.integrable_sigmaStateJointDensity_of_prefix θ m' σ (by rwa [hproj.1])).1
    have hpull : ∀ (g : FullHist O A (m' + 2) → ℝ),
        ∫ o' : O, ∫ s : S, g (obsToFullHist π (m' + 2) (Fin.snoc τo o')) *
          M.prefixJointDensity θ (m' + 2) (obsToFullHist π (m' + 2) (Fin.snoc τo o')) s
          ∂M.μS ∂M.μO = M.sigmaMarginalDensity θ (m' + 1) σ *
          ∫ o' : O, g (fullHistSnoc σ o') * M.condObsGivenSigma θ (m' + 1) σ o' ∂M.μO := fun g ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun o' ↦ ?_); dsimp only
      rw [obsToFullHist_snoc, integral_const_mul,
        show (fun s ↦ M.prefixJointDensity θ (m' + 2) (fullHistSnoc σ o') s) =
          fun s ↦ M.sigmaStateJointDensity θ (m' + 1) σ s * M.emitDensity θ (m' + 2) o' s from
          funext fun s ↦ M.prefixJointDensity_fullHistSnoc θ (m' + 1) σ o' s,
        M.sigmaStateJoint_emit_eq θ (m' + 1) σ o' hsig_int]; ring
    rw [hpull, hpull]
    by_cases h0 : M.sigmaMarginalDensity θ (m' + 1) σ = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 1
      refine M.lemma_blemma_cond A2 θ π hm σ h0 (fun k hk s' ↦ ?_) hf_meas hf_bdd
      obtain rfl : k = m' := by omega
      rw [hproj.1, hproj.2]
      exact M.integrable_prefixJointDensity_mul_trans_of_A1 A1 θ (by omega) τ a hτo s'

/-- Full-memory backward conditional value function obtained by iterating `fullBellmanOp` from
`m = M.H` downward. -/
def condValueFun (θ : Θ) (π : DetPolicy O A) : ∀ m : ℕ, FullHist O A (m + 1) → ℝ := fun m ↦
  if _hm : m < M.H then M.fullBellmanOp θ π m (condValueFun θ π (m + 1))
  else if hEq : m = M.H then fun τ ↦ fullHistTotalReward M.reward M.H (hEq ▸ τ)
  else fun _ ↦ 0
termination_by m => M.H - m

@[simp] lemma condValueFun_H (θ : Θ) (π : DetPolicy O A) (τ : FullHist O A (M.H + 1)) :
    M.condValueFun θ π M.H τ = fullHistTotalReward M.reward M.H τ := by rw [condValueFun]; simp

lemma condValueFun_step (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H)
    (τ : FullHist O A (m + 1)) :
    M.condValueFun θ π m τ = M.fullBellmanOp θ π m (M.condValueFun θ π (m + 1)) τ := by
  rw [condValueFun]; simp [hm]

/-- Trajectory-level Corollary 1 (`Corollary \ref{coro1}`, `body.tex:282-291`,
`appendix.tex:635-660`): for every $m \le H$, the trajectory expectation of $V^{\theta, \pi}_{m+1}$
equals the expected total reward $J(\theta, \pi)$. -/
theorem lemma_coro1_traj [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m ≤ M.H) :
    ∫ ω : Traj S O (m + 1), M.valueFun A2 θ π m (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π (m + 1)) = M.totalRewardValue θ π := by
  obtain ⟨k, hk⟩ : ∃ k, M.H - m = k := ⟨M.H - m, rfl⟩
  induction k generalizing m with
  | zero =>
    obtain rfl : m = M.H := by omega
    rw [M.totalRewardValue_eq_integral]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ M.valueFun_H A2 θ π _)
  | succ k ih =>
    have hlt : m < M.H := by omega
    calc _ = ∫ ω : Traj S O (m + 1), M.finiteBellmanOp A2 θ π m (M.valueFun A2 θ π (m + 1))
              (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ π (m + 1)) :=
            integral_congr_ae (ae_of_all _ fun _ ↦ M.valueFun_step A2 θ π hlt _)
      _ = ∫ ω : Traj S O (m + 1), M.fullBellmanOp θ π m (M.valueFun A2 θ π (m + 1))
              (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ π (m + 1)) :=
            M.lemma_blemma_traj A2 θ π hlt (M.measurable_valueFun A2 θ π (m + 1))
              (M.valueFun_abs_le_pow A2 θ π (by omega))
      _ = ∫ ω : Traj S O (m + 2), M.valueFun A2 θ π (m + 1) (Traj.toFullHist π (fun _ ↦ none) ω)
              ∂(M.trajMeasure θ π (m + 2)) :=
            M.traj_integral_fullBellmanOp θ π m (M.measurable_valueFun A2 θ π (m + 1))
              (M.valueFun_abs_le_pow A2 θ π (by omega))
      _ = M.totalRewardValue θ π := ih (m := m + 1) (by omega) (by omega)

/-- Conditional Corollary 1 (`Corollary \ref{coro1}`, `body.tex:282-291`). -/
theorem lemma_coro1_cond [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m ≤ M.H) (σ : PreActionHist O A m)
    (hpos : M.sigmaMarginalDensity θ m σ ≠ 0)
    (hint : ∀ (m' : ℕ) (hm' : m = m' + 1) (s' : S), Integrable (fun s ↦
      M.prefixJointDensity θ (m' + 1) ⟨(hm' ▸ σ).obs, fun i ↦ (hm' ▸ σ).acts i.castSucc⟩ s *
        M.transDensity θ (m' + 1) s' s ((hm' ▸ σ).acts (Fin.last m'))) M.μS) :
    ∫ o, M.valueFun A2 θ π m (fullHistSnoc σ o) * M.condObsGivenSigma θ m σ o ∂M.μO =
    ∫ o, M.condValueFun θ π m (fullHistSnoc σ o) * M.condObsGivenSigma θ m σ o ∂M.μO := by
  obtain ⟨k, hk⟩ : ∃ k, M.H - m = k := ⟨M.H - m, rfl⟩
  induction k generalizing m with
  | zero =>
    obtain rfl : m = M.H := by omega
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [M.valueFun_H, M.condValueFun_H])
  | succ k ih =>
    have hlt : m < M.H := by omega
    have hsig_int : Integrable (M.sigmaStateJointDensity θ m σ) M.μS := by
      by_contra hn; rw [M.sigmaMarginalDensity_def] at hpos; exact hpos (integral_undef hn)
    rw [show (fun o ↦ M.valueFun A2 θ π m (fullHistSnoc σ o) * M.condObsGivenSigma θ m σ o) =
        fun o ↦ M.finiteBellmanOp A2 θ π m (M.valueFun A2 θ π (m + 1)) (fullHistSnoc σ o) *
          M.condObsGivenSigma θ m σ o from funext fun _ ↦ by rw [M.valueFun_step A2 θ π hlt],
      M.lemma_blemma_cond A2 θ π hlt σ hpos hint (M.measurable_valueFun A2 θ π (m + 1))
        (M.valueFun_abs_le_pow A2 θ π (by omega))]
    refine integral_congr_ae ?_
    filter_upwards [M.integrable_prefixJointDensity_snoc_ae θ m σ hsig_int] with o hp1_int
    let τ₁ := fullHistSnoc σ o
    let a₁ := π.act (m + 1) τ₁.toObsHist
    let σ₁ := τ₁.snocAction a₁
    have hproj := snocAction_proj_eq τ₁ a₁
    have hmarg1_eq := (M.sigmaMarginalDensity_snoc_eq θ m σ o a₁ hsig_int hp1_int).2
    by_cases h0 : M.sigmaMarginalDensity θ (m + 1) σ₁ = 0
    · have hc0 : M.condObsGivenSigma θ m σ o = 0 :=
        (mul_eq_zero.mp (hmarg1_eq.symm.trans h0)).resolve_left hpos
      rw [hc0, mul_zero, mul_zero]
    · rw [M.condValueFun_step θ π hlt, M.fullBellmanOp_apply, M.fullBellmanOp_apply]
      congr 1
      refine ih (m := m + 1) (by omega) σ₁ h0 (fun j hj s' ↦ ?_) (by omega)
      obtain rfl : j = m := by omega
      rw [hproj.1, hproj.2]
      exact M.integrable_prefixJointDensity_mul_trans_of_A1 A1 θ (by omega) τ₁ a₁ hp1_int s'

/-- Known initialization implies the 1-step trajectory measure is independent of $\theta$. -/
lemma trajMeasure_one_eq (θ θ' : Θ) (π : DetPolicy O A) :
    M.trajMeasure θ π 1 = M.trajMeasure θ' π 1 := by
  rw [M.trajMeasure_def, M.trajMeasure_def, M.trajMeasureDo_def, M.trajMeasureDo_def]
  congr 1; ext ω; simp only [M.trajJointDensityDo_one, M.emit_one_eq θ, M.emit_one_eq θ']

/-- Known initialization and first transition imply the 2-step trajectory measure is independent
of $\theta$. -/
lemma trajMeasure_two_eq (θ θ' : Θ) (π : DetPolicy O A) :
    M.trajMeasure θ π 2 = M.trajMeasure θ' π 2 := by
  rw [M.trajMeasure_def, M.trajMeasure_def, M.trajMeasureDo_def, M.trajMeasureDo_def]
  congr 1; ext ω
  simp only [M.trajJointDensityDo_succ_succ, M.trajJointDensityDo_one, M.emit_one_eq θ,
    M.emit_one_eq θ', M.trans_one_eq θ, M.trans_one_eq θ', M.emit_two_eq θ, M.emit_two_eq θ']

private lemma integrable_finiteBellmanOp_valueFun [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ₁ θ₂ θ₃ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H) :
    Integrable (fun ω : Traj S O (m + 1) ↦ M.finiteBellmanOp A2 θ₁ π m
      (M.valueFun A2 θ₂ π (m + 1)) (Traj.toFullHist π (fun _ ↦ none) ω))
      (M.trajMeasure θ₃ π (m + 1)) := by
  have := M.isProbabilityMeasure_trajMeasure θ₃ π (m + 1)
  exact Integrable.of_bound ((M.measurable_finiteBellmanOp A2 θ₁ π m
    (M.measurable_valueFun A2 θ₂ π (m + 1))).comp
      (measurable_traj_toFullHist π (fun _ ↦ none) (m + 1))).aestronglyMeasurable
    (A2.γ * (A2.γ ^ (M.H - (m + 1)) * (M.H : ℝ))) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs]; exact M.finiteBellmanOp_abs_le A2 θ₁ π m
        (M.measurable_valueFun A2 θ₂ π (m + 1)) (M.valueFun_abs_le_pow A2 θ₂ π hm) _)

/-- **Value Difference Decomposition** (`Lemma \ref{lemma-dec}`, `body.tex:566-575`,
`appendix.tex:875-908`): for all $\theta, \theta' \in \Theta$ and deterministic policy $\pi$,
$J(\theta, \pi) - J(\theta', \pi) = \sum_{h=1}^H \mathbb{E}_{\theta', \pi}[
(\mathbb{B}^{\theta, \pi}_h - \mathbb{B}^{\theta', \pi}_h)
V^{\theta, \pi}_{h+1}(\overline{\tau}_h)]$. -/
theorem lemma_dec [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) :
    M.totalRewardValue θ π - M.totalRewardValue θ' π =
      ∑ m : Fin M.H,
        ∫ ω : Traj S O (m.1 + 1),
          (M.finiteBellmanOp A2 θ π m.1 (M.valueFun A2 θ π (m.1 + 1))
              (Traj.toFullHist π (fun _ ↦ none) ω) -
            M.finiteBellmanOp A2 θ' π m.1 (M.valueFun A2 θ π (m.1 + 1))
              (Traj.toFullHist π (fun _ ↦ none) ω))
          ∂(M.trajMeasure θ' π (m.1 + 1)) := by
  let E : ℕ → ℝ := fun m ↦ ∫ ω : Traj S O (m + 1),
    M.valueFun A2 θ π m (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ' π (m + 1))
  have hE0 : E 0 = M.totalRewardValue θ π := by
    dsimp only [E]; rw [← M.trajMeasure_one_eq θ θ' π]
    exact M.lemma_coro1_traj A2 θ π (Nat.zero_le M.H)
  have hEH : E M.H = M.totalRewardValue θ' π := by
    dsimp only [E]; rw [M.totalRewardValue_eq_integral]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ M.valueFun_H A2 θ π _)
  have hstep : ∀ m : Fin M.H, E m.1 - E (m.1 + 1) = ∫ ω : Traj S O (m.1 + 1),
      (M.finiteBellmanOp A2 θ π m.1 (M.valueFun A2 θ π (m.1 + 1))
          (Traj.toFullHist π (fun _ ↦ none) ω) -
        M.finiteBellmanOp A2 θ' π m.1 (M.valueFun A2 θ π (m.1 + 1))
          (Traj.toFullHist π (fun _ ↦ none) ω))
      ∂(M.trajMeasure θ' π (m.1 + 1)) := fun m ↦ by
    have h1 : E m.1 = ∫ ω : Traj S O (m.1 + 1), M.finiteBellmanOp A2 θ π m.1
        (M.valueFun A2 θ π (m.1 + 1)) (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ' π (m.1 + 1)) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ M.valueFun_step A2 θ π m.2 _)
    have h2 : E (m.1 + 1) = ∫ ω : Traj S O (m.1 + 1), M.finiteBellmanOp A2 θ' π m.1
        (M.valueFun A2 θ π (m.1 + 1)) (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ' π (m.1 + 1)) := by
      dsimp only [E]
      rw [← M.traj_integral_fullBellmanOp θ' π m.1 (M.measurable_valueFun A2 θ π (m.1 + 1))
          (M.valueFun_abs_le_pow A2 θ π m.2),
        ← M.lemma_blemma_traj A2 θ' π m.2 (M.measurable_valueFun A2 θ π (m.1 + 1))
          (M.valueFun_abs_le_pow A2 θ π m.2)]
    rw [h1, h2, ← integral_sub (M.integrable_finiteBellmanOp_valueFun A2 θ θ θ' π m.2)
      (M.integrable_finiteBellmanOp_valueFun A2 θ' θ θ' π m.2)]
  rw [← hE0, ← hEH]; simp_rw [← hstep]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ E k - E (k + 1)) M.H, Finset.sum_range_sub']

/-- The $h = 1$ (`m = 0`) summand in `lemma_dec` vanishes identically because the initial
observation distribution and first transition/emission kernels are known (`body.tex:73`). -/
theorem lemma_dec_h1_eq_zero [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) :
    ∫ ω : Traj S O 1,
      (M.finiteBellmanOp A2 θ π 0 (M.valueFun A2 θ π 1) (Traj.toFullHist π (fun _ ↦ none) ω) -
        M.finiteBellmanOp A2 θ' π 0 (M.valueFun A2 θ π 1) (Traj.toFullHist π (fun _ ↦ none) ω))
      ∂(M.trajMeasure θ' π 1) = 0 := by
  have h1 : ∫ ω : Traj S O 1, M.finiteBellmanOp A2 θ π 0 (M.valueFun A2 θ π 1)
        (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ' π 1) =
      ∫ ω : Traj S O 2, M.valueFun A2 θ π 1 (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ π 2) := by
    rw [← M.trajMeasure_one_eq θ θ' π,
      M.lemma_blemma_traj A2 θ π M.H_pos (M.measurable_valueFun A2 θ π 1)
        (M.valueFun_abs_le_pow A2 θ π M.H_pos),
      M.traj_integral_fullBellmanOp θ π 0 (M.measurable_valueFun A2 θ π 1)
        (M.valueFun_abs_le_pow A2 θ π M.H_pos)]
  have h2 : ∫ ω : Traj S O 1, M.finiteBellmanOp A2 θ' π 0 (M.valueFun A2 θ π 1)
        (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ' π 1) =
      ∫ ω : Traj S O 2, M.valueFun A2 θ π 1 (Traj.toFullHist π (fun _ ↦ none) ω)
        ∂(M.trajMeasure θ' π 2) := by
    rw [M.lemma_blemma_traj A2 θ' π M.H_pos (M.measurable_valueFun A2 θ π 1)
        (M.valueFun_abs_le_pow A2 θ π M.H_pos),
      M.traj_integral_fullBellmanOp θ' π 0 (M.measurable_valueFun A2 θ π 1)
        (M.valueFun_abs_le_pow A2 θ π M.H_pos)]
  rw [integral_sub (M.integrable_finiteBellmanOp_valueFun A2 θ θ θ' π M.H_pos)
    (M.integrable_finiteBellmanOp_valueFun A2 θ' θ θ' π M.H_pos),
    h1, h2, M.trajMeasure_two_eq θ θ' π, sub_self]

end EpisodicPOMDP

end Papers.arxiv_2204_09787
