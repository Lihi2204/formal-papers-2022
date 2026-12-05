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

public import Papers.arxiv_2204_09787.PrefixHistoryDisintegration
public import Papers.arxiv_2204_09787.ValueBound

import Papers.arxiv_2204_09787.EstEq
import Papers.arxiv_2204_09787.Telescope
import Mathlib.MeasureTheory.Integral.Prod

/-!
# State-Dependent Bellman Error, Upper Bound, and Trajectory Tower Property

This module formalizes the state-dependent Bellman error $e_h(s_{h-1})$ (`\eqref{edef}`), its
uniform bound $e_h(s_{h-1}) \le 2 \gamma H$ (`Lemma \ref{eupperbound}`), and the trajectory
tower bound (`\eqref{vdiff2}`) from Cai, Yang, and Wang (`arXiv:2204.09787v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.condExpBellmanDiffGivenStateSigma`: conditional
  Bellman operator difference given $(\mathbf{s}_{h-1} = s, \sigma_{h-1} = \sigma)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.stateError`: state-dependent error $e_h(s)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_eupperbound`: uniform bound
  $e_h(s) \le 2 \gamma H$ (`Lemma \ref{eupperbound}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.bellmanDiff_le_integral_stateError`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.totalRewardValue_sub_le_sum_stateError`: tower
  bounds for value difference decomposition (`\eqref{vdiff2}`).

## Source correspondence

* `body.tex` §4.2 (`\eqref{edef}`) and `appendix.tex` §D (`\eqref{vdiff2}`), §G.1
  (`Lemma \ref{eupperbound}`).

## Formalization notes

None for this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09787

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-! ### Conditional Bellman Difference and State Error (`\eqref{edef}`,
  `Lemma \ref{eupperbound}`) -/

/-- Conditional expectation under $\theta'$ of the Bellman operator difference
$(\mathbb{B}^{\theta, \pi}_h - \mathbb{B}^{\theta', \pi}_h) V^{\theta, \pi}_{h+1}$ given
$(\mathbf{s}_{h-1} = s, \sigma_{h-1} = \sigma)$ at step $h = m' + 2$. -/
def condExpBellmanDiffGivenStateSigma {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) : ℝ :=
  ∫ o, (M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2)) (fullHistSnoc σ o) -
      M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2)) (fullHistSnoc σ o)) *
    M.obsGivenPrevState θ' (m' + 1) (σ.acts (Fin.last m')) s o ∂M.μO

lemma condExpBellmanDiffGivenStateSigma_def {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ) :
    M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' = fun s σ ↦
      ∫ o, (M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (fullHistSnoc σ o) -
        M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (fullHistSnoc σ o)) *
        M.obsGivenPrevState θ' (m' + 1) (σ.acts (Fin.last m')) s o ∂M.μO := by
  rfl

@[simp]
lemma condExpBellmanDiffGivenStateSigma_apply {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) :
    M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ =
      ∫ o, (M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (fullHistSnoc σ o) -
        M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (fullHistSnoc σ o)) *
        M.obsGivenPrevState θ' (m' + 1) (σ.acts (Fin.last m')) s o ∂M.μO := by
  rfl

lemma measurable_condExpBellmanDiffGivenStateSigma [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ) :
    Measurable (fun p : S × PreActionHist O A (m' + 1) ↦
      M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' p.1 p.2) := by
  have hsnoc : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × O ↦
      fullHistSnoc q.1.2 q.2) :=
    (measurable_fullHistSnoc (m' + 1)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm1 : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × O ↦
      M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2))
        (fullHistSnoc q.1.2 q.2)) :=
    (M.measurable_finiteBellmanOp A2 θ π (m' + 1)
      (M.measurable_valueFun A2 θ π (m' + 2))).comp hsnoc
  have hm2 : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × O ↦
      M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2))
        (fullHistSnoc q.1.2 q.2)) :=
    (M.measurable_finiteBellmanOp A2 θ' π (m' + 1)
      (M.measurable_valueFun A2 θ π (m' + 2))).comp hsnoc
  have ha : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × O ↦
      q.1.2.acts (Fin.last m')) :=
    (measurable_pi_apply (Fin.last m')).comp
      ((measurable_preActionHist_acts (m' + 1)).comp (measurable_snd.comp measurable_fst))
  have hm_obs : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × O ↦
      M.obsGivenPrevState θ' (m' + 1) (q.1.2.acts (Fin.last m')) q.1.1 q.2) :=
    measurable_act_choice ha fun a ↦
      (M.measurable_obsGivenPrevState θ' (m' + 1) a).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact ((hm1.sub hm2).mul hm_obs).stronglyMeasurable.integral_prod_right'.measurable

private lemma abs_condExpBellmanDiffGivenStateSigma_le [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) {m' : ℕ} (hm' : m' + 1 < M.H)
    (s : S) (σ : PreActionHist O A (m' + 1)) :
    |M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ| ≤ 2 * A2.γ * (M.H : ℝ) := by
  let pObs : O → ℝ := M.obsGivenPrevState θ' (m' + 1) (σ.acts (Fin.last m')) s
  have hp_int : Integrable pObs M.μO := M.integrable_obsGivenPrevState ..
  have hp_nn : ∀ o, 0 ≤ pObs o := fun o ↦ M.obsGivenPrevState_nonneg ..
  have hsnoc : Measurable (fun o : O ↦ fullHistSnoc σ o) :=
    (measurable_fullHistSnoc (m' + 1)).comp (measurable_const.prodMk measurable_id)
  have hmV := M.measurable_valueFun A2 θ π (m' + 2)
  have hV_bdd : ∀ τ, |M.valueFun A2 θ π (m' + 2) τ| ≤ A2.γ * (M.H : ℝ) :=
    M.lemma_coro2 A2 θ π (by omega)
  let f₁ : O → ℝ := fun o ↦
    M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2)) (fullHistSnoc σ o) * pObs o
  let f₂ : O → ℝ := fun o ↦
    M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2)) (fullHistSnoc σ o) * pObs o
  have hf1_int : Integrable f₁ M.μO :=
    (hp_int.norm.const_mul (A2.γ * (M.H : ℝ))).mono'
      (((M.measurable_finiteBellmanOp A2 θ π (m' + 1) hmV).comp hsnoc).aestronglyMeasurable.mul
        hp_int.aestronglyMeasurable) (ae_of_all _ fun o ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← M.valueFun_step A2 θ π hm']
      exact mul_le_mul_of_nonneg_right (M.lemma_coro2 A2 θ π (by omega) _) (abs_nonneg _))
  have hf2_int : Integrable f₂ M.μO :=
    (hp_int.norm.const_mul (A2.γ * (A2.γ * (M.H : ℝ)))).mono'
      (((M.measurable_finiteBellmanOp A2 θ' π (m' + 1) hmV).comp hsnoc).aestronglyMeasurable.mul
        hp_int.aestronglyMeasurable) (ae_of_all _ fun o ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (M.finiteBellmanOp_abs_le A2 θ' π (m' + 1) hmV hV_bdd _) (abs_nonneg _))
  have heq : M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ =
      (∫ o, f₁ o ∂M.μO) - ∫ o, f₂ o ∂M.μO := by
    rw [M.condExpBellmanDiffGivenStateSigma_apply, ← integral_sub hf1_int hf2_int]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [f₁, f₂, pObs]; ring)
  have h1 : |∫ o, f₁ o ∂M.μO| ≤ A2.γ * (M.H : ℝ) :=
    abs_integral_le_integral_abs.trans <| (integral_mono hf1_int.abs (hp_int.const_mul _) fun o ↦ by
      dsimp only [f₁]; rw [abs_mul, abs_of_nonneg (hp_nn o), ← M.valueFun_step A2 θ π hm']
      exact mul_le_mul_of_nonneg_right (M.lemma_coro2 A2 θ π (by omega) _) (hp_nn o)).trans_eq
      (by rw [integral_const_mul, M.integral_obsGivenPrevState, mul_one])
  have h2 : |∫ o, f₂ o ∂M.μO| ≤ A2.γ * (M.H : ℝ) := by
    have hbg := M.lemma_blemma_g A2 θ' π hm' s σ hmV hV_bdd
    rw [show ∫ o, f₂ o ∂M.μO =
        M.condExpNextGivenStateSigma θ' π m' s σ (M.valueFun A2 θ π (m' + 2)) by
      rw [← hbg.2, ← hbg.1, M.condExpFiniteBellmanGivenStateSigma_apply]]
    exact M.abs_condExpNextGivenStateSigma_le θ' π m' s σ hmV hV_bdd
  rw [heq]; exact (abs_sub _ _).trans <| (add_le_add h1 h2).trans_eq (by ring)

/-- State-dependent Bellman error $e_h(s_{h-1})$ (`\eqref{edef}`, `body.tex:580-584`) comparing
models $\theta$ and $\theta'$ under policy $\pi$ at step $h$. -/
def stateError
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (h : ℕ) (s : S) : ℝ :=
  match h with
  | m' + 2 =>
    if m' + 2 ≤ M.H then
      let Z := ∫ σ, M.prefixHistoryDensity θ' π m' s σ
        ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))
      if 0 < Z then
        |∫ σ, M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
          M.prefixHistoryDensity θ' π m' s σ
          ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))| / Z
      else 0
    else 0
  | _ => 0

@[simp]
lemma stateError_zero
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (s : S) : M.stateError A2 θ θ' π 0 s = 0 := by rfl

@[simp]
lemma stateError_one
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (s : S) : M.stateError A2 θ θ' π 1 s = 0 := by rfl

lemma stateError_succ_succ
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ) (s : S) :
    M.stateError A2 θ θ' π (m' + 2) s =
      if m' + 2 ≤ M.H then
        let Z := ∫ σ, M.prefixHistoryDensity θ' π m' s σ
          ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))
        if 0 < Z then
          |∫ σ, M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
            M.prefixHistoryDensity θ' π m' s σ
            ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))| / Z
        else 0
      else 0 := by rfl

lemma stateError_nonneg
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (h : ℕ) (s : S) :
    0 ≤ M.stateError A2 θ θ' π h s := by
  rcases h with _ | (_ | m')
  · simp
  · simp
  · rw [M.stateError_succ_succ]; dsimp only; split_ifs with _ hZ
    · exact div_nonneg (abs_nonneg _) hZ.le
    · exact le_rfl
    · exact le_rfl

lemma measurable_stateError [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (h : ℕ) :
    Measurable (M.stateError A2 θ θ' π h) := by
  rcases h with _ | (_ | m')
  · exact (show M.stateError A2 θ θ' π 0 = fun _ ↦ 0 from
      funext fun s ↦ M.stateError_zero A2 θ θ' π s) ▸ measurable_const
  · exact (show M.stateError A2 θ θ' π 1 = fun _ ↦ 0 from
      funext fun s ↦ M.stateError_one A2 θ θ' π s) ▸ measurable_const
  · by_cases hmH : m' + 2 ≤ M.H
    · let ν := sigmaRefMeasure (A := A) M.μO (m' + 1)
      let Z : S → ℝ := fun s ↦ ∫ σ, M.prefixHistoryDensity θ' π m' s σ ∂ν
      let num : S → ℝ := fun s ↦ |∫ σ, M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
        M.prefixHistoryDensity θ' π m' s σ ∂ν|
      have hm_Z : Measurable Z :=
        (M.measurable_prefixHistoryDensity θ' π m').stronglyMeasurable.integral_prod_right'
          |>.measurable
      have hm_num : Measurable num := continuous_abs.measurable.comp
        (((M.measurable_condExpBellmanDiffGivenStateSigma A2 θ θ' π m').mul
          (M.measurable_prefixHistoryDensity θ' π m')).stronglyMeasurable.integral_prod_right'
          |>.measurable)
      rw [show M.stateError A2 θ θ' π (m' + 2) = fun s ↦ if 0 < Z s then num s / Z s else 0 by
        ext s; rw [M.stateError_succ_succ]; simp only [hmH, ↓reduceIte, Z, num, ν]]
      exact Measurable.ite (measurableSet_lt measurable_const hm_Z)
        (hm_num.div hm_Z) measurable_const
    · rw [show M.stateError A2 θ θ' π (m' + 2) = fun _ ↦ 0 by
        ext s; rw [M.stateError_succ_succ]; simp [hmH]]
      exact measurable_const

/-- Pointwise bound on `stateError` from a `σ`-uniform bound on
`condExpBellmanDiffGivenStateSigma`. -/
lemma stateError_le_of_condExp_le [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) (m' : ℕ) (s : S) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ σ, |M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ| ≤ C) :
    M.stateError A2 θ θ' π (m' + 2) s ≤ C := by
  rw [M.stateError_succ_succ]; dsimp only
  split_ifs with hmH hZ
  · let ν := sigmaRefMeasure (A := A) M.μO (m' + 1)
    have hdens_int : Integrable (M.prefixHistoryDensity θ' π m' s) ν := by
      by_contra hn; have := integral_undef hn; linarith
    have hprod_int : Integrable (fun σ ↦ M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
        M.prefixHistoryDensity θ' π m' s σ) ν :=
      (hdens_int.norm.const_mul C).mono'
        ((((M.measurable_condExpBellmanDiffGivenStateSigma A2 θ θ' π m').comp
            (measurable_const.prodMk measurable_id)).mul
          ((M.measurable_prefixHistoryDensity θ' π m').comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (ae_of_all _ fun σ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbound σ) (abs_nonneg _))
    refine (div_le_iff₀ hZ).mpr <| abs_integral_le_integral_abs.trans <|
      (integral_mono hprod_int.abs (hdens_int.const_mul C) fun σ ↦ by
        rw [abs_mul, abs_of_nonneg (M.prefixHistoryDensity_nonneg θ' π m' s σ)]
        exact mul_le_mul_of_nonneg_right (hbound σ) (M.prefixHistoryDensity_nonneg θ' π m' s σ))
      |>.trans_eq (integral_const_mul _ _)
  · exact hC
  · exact hC

/-- Uniform bound on the state-dependent Bellman error (`Lemma \ref{eupperbound}`,
`appendix.tex:1835-1873`): $e_h(s) \le 2 \gamma H$ for $1 \le h \le H$. -/
theorem lemma_eupperbound [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.H) (s : S) :
    M.stateError A2 θ θ' π h s ≤ 2 * A2.γ * (M.H : ℝ) := by
  have hC : 0 ≤ 2 * A2.γ * (M.H : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two A2.γ_pos.le) (Nat.cast_nonneg M.H)
  rcases h with _ | (_ | m')
  · omega
  · rw [M.stateError_one]; exact hC
  · exact M.stateError_le_of_condExp_le A2 θ θ' π m' s hC
      (M.abs_condExpBellmanDiffGivenStateSigma_le A2 θ θ' π (by omega) s)

/-! ### Trajectory Tower Property (`\eqref{vdiff2}`) -/

private lemma measurable_snocAction_traj
    (π : DetPolicy O A) (m' : ℕ) :
    Measurable (fun ω : Traj S O (m' + 1) ↦
      (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist)) := by
  let g : Traj S O (m' + 1) → PreActionHist O A (m' + 1) := fun ω ↦
    (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist)
  have hobs : Measurable (fun ω ↦ (g ω).obs) := by
    simpa [g, FullHist.snocAction_obs, Traj.toFullHist_obs] using
      measurable_traj_toObsHist (m' + 1)
  have hacts : Measurable (fun ω ↦ (g ω).acts) :=
    Measurable.of_eval fun i ↦ Fin.lastCases
      (by
        simp only [g, FullHist.snocAction_acts, Fin.snoc_last]
        exact (π.measurable_act (m' + 1)).comp (measurable_traj_toObsHist (m' + 1)))
      (fun k ↦ by
        simp only [g, FullHist.snocAction_acts, Fin.snoc_castSucc]
        exact (measurable_pi_apply (Fin.cast rfl k)).comp ((measurable_fullHist_acts (m' + 1)).comp
          (measurable_traj_toFullHist π (fun _ ↦ none) (m' + 1)))) i
  exact (preActionHistEquivProd (O := O) (A := A) (m' + 1)).symm.measurable.comp (hobs.prodMk hacts)

private lemma integral_bellmanDiff_eq_condExp [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) {m' : ℕ} (hm' : m' + 1 < M.H) :
    ∫ ω : Traj S O (m' + 2),
      (M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (Traj.toFullHist π (fun _ ↦ none) ω) -
        M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2))
          (Traj.toFullHist π (fun _ ↦ none) ω))
      ∂(M.trajMeasure θ' π (m' + 2)) =
    ∫ ω : Traj S O (m' + 1),
      M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' ω.lastState
        ((Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist))
      ∂(M.trajMeasure θ' π (m' + 1)) := by
  let Δ : FullHist O A (m' + 2) → ℝ := fun τ ↦
    M.finiteBellmanOp A2 θ π (m' + 1) (M.valueFun A2 θ π (m' + 2)) τ -
      M.finiteBellmanOp A2 θ' π (m' + 1) (M.valueFun A2 θ π (m' + 2)) τ
  let d₁ := M.trajJointDensityDo θ' π (fun _ ↦ none) (h := m' + 1)
  let act : Traj S O (m' + 1) → A := fun ω ↦ π.act (m' + 1) ω.toObsHist
  let T := M.transDensity θ' (m' + 1)
  let E := M.emitDensity θ' (m' + 2)
  let σOf : Traj S O (m' + 1) → PreActionHist O A (m' + 1) := fun ω ↦
    (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (act ω)
  have hmV := M.measurable_valueFun A2 θ π (m' + 2)
  have hV_bdd : ∀ τ, |M.valueFun A2 θ π (m' + 2) τ| ≤ A2.γ * (M.H : ℝ) :=
    M.lemma_coro2 A2 θ π (by omega)
  have hm_Δ : Measurable Δ :=
    (M.measurable_finiteBellmanOp A2 θ π (m' + 1) hmV).sub
      (M.measurable_finiteBellmanOp A2 θ' π (m' + 1) hmV)
  let B : ℝ := 2 * (A2.γ * (A2.γ * (M.H : ℝ)))
  have hB : 0 ≤ B := by have hγ := A2.γ_pos.le; positivity
  have hΔ_bdd : ∀ τ, |Δ τ| ≤ B := fun τ ↦
    (abs_sub _ _).trans <| (add_le_add (M.finiteBellmanOp_abs_le A2 θ π (m' + 1) hmV hV_bdd τ)
      (M.finiteBellmanOp_abs_le A2 θ' π (m' + 1) hmV hV_bdd τ)).trans_eq (by dsimp [B]; ring)
  let eT : (S × O) × Traj S O (m' + 1) ≃ᵐ Traj S O (m' + 2) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ S × O) (Fin.last (m' + 1))).symm
  have heT_init : ∀ p ω, Traj.init (eT (p, ω)) = ω := fun p ω ↦ by
    ext i <;> simp [Traj.init_apply, eT, MeasurableEquiv.piFinSuccAbove]
  have heT_last : ∀ p ω, (eT (p, ω)) (Fin.last (m' + 1)) = p := fun p ω ↦
    Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m' + 1)) p ω
  have heT_obs : ∀ p ω, (eT (p, ω)).toObsHist = Fin.snoc ω.toObsHist p.2 := fun p ω ↦ by
    ext i; refine Fin.lastCases (by simp [Traj.toObsHist_apply, heT_last]) (fun k ↦ ?_) i
    simp only [Traj.toObsHist_apply, Fin.snoc_castSucc]
    rw [show (eT (p, ω)) k.castSucc = (Traj.init (eT (p, ω))) k from by simp [Traj.init_apply],
      heT_init]
  have heT_full : ∀ p ω, Traj.toFullHist π (fun _ ↦ none) (eT (p, ω)) =
      fullHistSnoc (σOf ω) p.2 := fun p ω ↦ by
    rw [traj_toFullHist_eq_obsToFullHist, heT_obs, obsToFullHist_snoc,
      ← traj_toFullHist_eq_obsToFullHist]
  let dens : Traj S O (m' + 1) × (O × S) → ℝ := fun q ↦
    d₁ q.1 * (T q.2.2 q.1.lastState (act q.1) * E q.2.1 q.2.2)
  let K : Traj S O (m' + 1) × (O × S) → ℝ := fun q ↦ Δ (fullHistSnoc (σOf q.1) q.2.1) * dens q
  have hm_a : Measurable (fun q : Traj S O (m' + 1) × (O × S) ↦ act q.1) :=
    (π.measurable_act (m' + 1)).comp ((measurable_traj_toObsHist (m' + 1)).comp measurable_fst)
  have hm_dens : Measurable dens :=
    ((M.measurable_trajJointDensityDo θ' π (fun _ ↦ none) (m' + 1)).comp measurable_fst).mul
      ((measurable_act_choice hm_a fun a ↦ (M.measurable_trans θ' (m' + 1) a).comp
          ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_traj_lastState m').comp measurable_fst))).mul
        ((M.measurable_emit θ' (m' + 2)).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
  have hm_K : Measurable K :=
    (hm_Δ.comp ((measurable_fullHistSnoc (m' + 1)).comp
      (((measurable_snocAction_traj π m').comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)))).mul hm_dens
  have hK_int : Integrable K ((trajRefMeasure M.μS M.μO (m' + 1)).prod (M.μO.prod M.μS)) := by
    refine ⟨hm_K.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∀ q, ‖K q‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal (dens q) := fun q ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : 0 ≤ dens q := mul_nonneg (M.trajJointDensityDo_nonneg ..)
        (mul_nonneg (M.trans_nonneg ..) (M.emit_nonneg ..))
      dsimp only [K]; rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hΔ_bdd _) hd
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      MeasureTheory.lintegral_prod _ hm_dens.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ω, ∫⁻ r : O × S, ENNReal.ofReal (dens (ω, r)) ∂(M.μO.prod M.μS) =
        ENNReal.ofReal (d₁ ω) := fun ω ↦ by
      have hmr : Measurable (fun r : O × S ↦ ENNReal.ofReal (dens (ω, r))) :=
        hm_dens.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
      rw [MeasureTheory.lintegral_prod_symm _ hmr.aemeasurable]
      have hs' : ∀ s', ∫⁻ o, ENNReal.ofReal (dens (ω, (o, s'))) ∂M.μO =
          ENNReal.ofReal (d₁ ω * T s' ω.lastState (act ω)) := fun s' ↦ by
        rw [show (fun o ↦ ENNReal.ofReal (dens (ω, (o, s')))) = fun o ↦
            ENNReal.ofReal ((d₁ ω * T s' ω.lastState (act ω)) * E o s') from
          funext fun _ ↦ by dsimp [dens]; congr 1; ring]
        exact lintegral_ofReal_mul_eq_of_one
          (mul_nonneg (M.trajJointDensityDo_nonneg ..) (M.trans_nonneg ..))
          (M.lintegral_emit_eq_one θ' (m' + 2) s')
      simp_rw [hs']
      exact lintegral_ofReal_mul_eq_of_one (M.trajJointDensityDo_nonneg ..)
        (M.lintegral_trans_eq_one θ' (m' + 1) ω.lastState (act ω))
    simp_rw [hinner]
    dsimp only [d₁]
    rw [M.lintegral_trajJointDensityDo θ' π (fun _ ↦ none) (m' + 1), mul_one]
    exact ENNReal.ofReal_lt_top
  let eSwap : Traj S O (m' + 1) × (O × S) ≃ᵐ (S × O) × Traj S O (m' + 1) :=
    MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))
  have hmp_full : MeasurePreserving (eSwap.trans eT)
      ((trajRefMeasure M.μS M.μO (m' + 1)).prod (M.μO.prod M.μS))
      (trajRefMeasure M.μS M.μO (m' + 2)) := by
    have h1 : MeasurePreserving eT
        ((M.μS.prod M.μO).prod (trajRefMeasure M.μS M.μO (m' + 1)))
        (trajRefMeasure M.μS M.μO (m' + 2)) := by
      rw [trajRefMeasure_def, trajRefMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ M.μS.prod M.μO)
        (Fin.last (m' + 1))).symm
    exact h1.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap)
  have hLHS : ∫ ω : Traj S O (m' + 2),
        Δ (Traj.toFullHist π (fun _ ↦ none) ω) ∂(M.trajMeasure θ' π (m' + 2)) =
      ∫ q, K q ∂((trajRefMeasure M.μS M.μO (m' + 1)).prod (M.μO.prod M.μS)) := by
    rw [M.trajMeasure_def, M.trajMeasureDo_def, integral_withDensity_eq_integral_toReal_smul
      (M.measurable_trajJointDensityDo θ' π (fun _ ↦ none) (m' + 2)).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun ω : Traj S O (m' + 2) ↦
          (ENNReal.ofReal (M.trajJointDensityDo θ' π (fun _ ↦ none) ω)).toReal •
            Δ (Traj.toFullHist π (fun _ ↦ none) ω)) = fun ω ↦
          Δ (Traj.toFullHist π (fun _ ↦ none) ω) *
            M.trajJointDensityDo θ' π (fun _ ↦ none) ω from funext fun ω ↦ by
        rw [ENNReal.toReal_ofReal (M.trajJointDensityDo_nonneg ..), smul_eq_mul, mul_comm],
      ← hmp_full.integral_comp' (fun ω ↦
        Δ (Traj.toFullHist π (fun _ ↦ none) ω) * M.trajJointDensityDo θ' π (fun _ ↦ none) ω)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    change Δ (Traj.toFullHist π (fun _ ↦ none) (eT ((q.2.2, q.2.1), q.1))) *
        M.trajJointDensityDo θ' π (fun _ ↦ none) (eT ((q.2.2, q.2.1), q.1)) = K q
    rw [heT_full, M.trajJointDensityDo_succ_succ, Traj.lastState_def, Traj.lastObs_def,
      heT_init, heT_last, Option.getD_none]
    dsimp only [K, dens, d₁, T, E, act]; ring
  have hRHS : ∫ q, K q ∂((trajRefMeasure M.μS M.μO (m' + 1)).prod (M.μO.prod M.μS)) =
      ∫ ω : Traj S O (m' + 1),
        M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' ω.lastState (σOf ω)
        ∂(M.trajMeasure θ' π (m' + 1)) := by
    rw [integral_prod _ hK_int]
    have hae_ω : ∀ᵐ ω ∂(trajRefMeasure M.μS M.μO (m' + 1)),
        ∫ r : O × S, K (ω, r) ∂(M.μO.prod M.μS) =
          M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' ω.lastState (σOf ω) * d₁ ω := by
      filter_upwards [hK_int.prod_right_ae] with ω hω
      rw [integral_prod _ hω]
      have h_s' : ∀ o : O, ∫ s' : S, K (ω, (o, s')) ∂M.μS =
          (Δ (fullHistSnoc (σOf ω) o) *
            M.obsGivenPrevState θ' (m' + 1) ((σOf ω).acts (Fin.last m')) ω.lastState o) *
            d₁ ω := fun o ↦ by
        have hact : (σOf ω).acts (Fin.last m') = act ω := by simp [σOf, FullHist.snocAction_acts]
        rw [show (fun s' ↦ K (ω, (o, s'))) = fun s' ↦
            (Δ (fullHistSnoc (σOf ω) o) * d₁ ω) * (T s' ω.lastState (act ω) * E o s') from
          funext fun _ ↦ by dsimp [K, dens]; ring,
          integral_const_mul, ← M.obsGivenPrevState_apply, hact]; ring
      simp_rw [h_s']
      rw [integral_mul_const, ← M.condExpBellmanDiffGivenStateSigma_apply]
    rw [integral_congr_ae hae_ω, M.trajMeasure_def, M.trajMeasureDo_def,
      integral_withDensity_eq_integral_toReal_smul
        (M.measurable_trajJointDensityDo θ' π (fun _ ↦ none) (m' + 1)).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [d₁]
      rw [ENNReal.toReal_ofReal (M.trajJointDensityDo_nonneg ..), smul_eq_mul, mul_comm])
  exact hLHS.trans hRHS

/-- Tower bound for each step of the value difference decomposition (`\eqref{vdiff2}`,
`appendix.tex:844-850`). -/
theorem bellmanDiff_le_integral_stateError [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H) :
    ∫ ω : Traj S O (m + 1),
      (M.finiteBellmanOp A2 θ π m (M.valueFun A2 θ π (m + 1))
          (Traj.toFullHist π (fun _ ↦ none) ω) -
        M.finiteBellmanOp A2 θ' π m (M.valueFun A2 θ π (m + 1))
          (Traj.toFullHist π (fun _ ↦ none) ω))
      ∂(M.trajMeasure θ' π (m + 1)) ≤
    ∫ s, M.stateMarginalDet θ' π m s * M.stateError A2 θ θ' π (m + 1) s ∂M.μS := by
  cases m with
  | zero => rw [M.lemma_dec_h1_eq_zero A2 θ θ' π]; simp [M.stateError_one]
  | succ m' =>
    rw [M.integral_bellmanDiff_eq_condExp A2 θ θ' π hm, M.traj_state_sigma_disintegration θ' π m'
      (M.measurable_condExpBellmanDiffGivenStateSigma A2 θ θ' π m')
      (fun x ↦ M.abs_condExpBellmanDiffGivenStateSigma_le A2 θ θ' π hm x.1 x.2)]
    let ν := sigmaRefMeasure (A := A) M.μO (m' + 1)
    let L : S → ℝ := fun s ↦ ∫ σ, M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
      M.prefixHistoryDensity θ' π m' s σ ∂ν
    let R : S → ℝ := fun s ↦ M.stateMarginalDet θ' π (m' + 1) s *
      M.stateError A2 θ θ' π (m' + 2) s
    obtain ⟨hint_ae, hmarg_ae⟩ := M.prefixHistoryDensity_marginal_eq θ' π m'
    have hsm_int := M.integrable_stateMarginalDet A1 θ' π (h := m' + 1) (by omega)
    have hL_meas : Measurable L :=
      ((M.measurable_condExpBellmanDiffGivenStateSigma A2 θ θ' π m').mul
        (M.measurable_prefixHistoryDensity θ' π m')).stronglyMeasurable.integral_prod_right'
        |>.measurable
    have hR_meas : Measurable R :=
      (M.measurable_stateMarginalDet θ' π (m' + 1)).mul (M.measurable_stateError A2 θ θ' π (m' + 2))
    have hae_bound : ∀ᵐ s ∂M.μS, L s ≤ R s ∧ |L s| ≤ (2 * A2.γ * (M.H : ℝ)) *
        M.stateMarginalDet θ' π (m' + 1) s := by
      filter_upwards [hint_ae, hmarg_ae] with s hs_int hs_marg
      let Z : ℝ := ∫ σ, M.prefixHistoryDensity θ' π m' s σ ∂ν
      have hZ_nn : 0 ≤ Z := integral_nonneg (M.prefixHistoryDensity_nonneg θ' π m' s)
      have hprod_int : Integrable (fun σ ↦ M.condExpBellmanDiffGivenStateSigma A2 θ θ' π m' s σ *
          M.prefixHistoryDensity θ' π m' s σ) ν :=
        (hs_int.norm.const_mul (2 * A2.γ * (M.H : ℝ))).mono'
          ((((M.measurable_condExpBellmanDiffGivenStateSigma A2 θ θ' π m').comp
              (measurable_const.prodMk measurable_id)).mul
            ((M.measurable_prefixHistoryDensity θ' π m').comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (ae_of_all _ fun σ ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (M.abs_condExpBellmanDiffGivenStateSigma_le A2 θ θ' π hm s σ) (abs_nonneg _))
      have hL_abs : |L s| ≤ (2 * A2.γ * (M.H : ℝ)) * M.stateMarginalDet θ' π (m' + 1) s := by
        rw [← hs_marg]
        exact abs_integral_le_integral_abs.trans <|
          (integral_mono hprod_int.abs (hs_int.const_mul _) fun σ ↦ by
            rw [abs_mul, abs_of_nonneg (M.prefixHistoryDensity_nonneg θ' π m' s σ)]
            exact mul_le_mul_of_nonneg_right
              (M.abs_condExpBellmanDiffGivenStateSigma_le A2 θ θ' π hm s σ)
              (M.prefixHistoryDensity_nonneg θ' π m' s σ)).trans_eq (integral_const_mul _ _)
      refine ⟨?_, hL_abs⟩
      rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
      · have hae0 : M.prefixHistoryDensity θ' π m' s =ᵐ[ν] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ (M.prefixHistoryDensity_nonneg θ' π m' s)) hs_int).mp hZ0.symm
        have hL0 : L s = 0 := integral_eq_zero_of_ae (hae0.mono fun _ h ↦ by simp [h])
        rw [hL0]; dsimp [R]; rw [← hs_marg]
        change 0 ≤ Z * M.stateError A2 θ θ' π (m' + 2) s
        rw [← hZ0, zero_mul]
      · have hmH : m' + 2 ≤ M.H := by omega
        have hR_eq : R s = |L s| := by
          dsimp [R]; rw [M.stateError_succ_succ]; simp only [hmH, ↓reduceIte]
          change M.stateMarginalDet θ' π (m' + 1) s * (if 0 < Z then |L s| / Z else 0) = |L s|
          simp only [hZ_pos, ↓reduceIte, ← hs_marg]; exact mul_div_cancel₀ _ hZ_pos.ne'
        rw [hR_eq]; exact le_abs_self _
    have hL_int : Integrable L M.μS :=
      (hsm_int.norm.const_mul (2 * A2.γ * (M.H : ℝ))).mono' hL_meas.aestronglyMeasurable
        (hae_bound.mono fun s ⟨_, hLs⟩ ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (M.stateMarginalDet_nonneg A1 θ' π (by omega) s)]; exact hLs)
    have hR_int : Integrable R M.μS :=
      (hsm_int.norm.const_mul (2 * A2.γ * (M.H : ℝ))).mono' hR_meas.aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          dsimp [R]; rw [abs_mul, abs_of_nonneg (M.stateMarginalDet_nonneg A1 θ' π (by omega) s),
            abs_of_nonneg (M.stateError_nonneg A2 θ θ' π (m' + 2) s), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (M.lemma_eupperbound A2 θ θ' π (by omega) (by omega) s)
            (M.stateMarginalDet_nonneg A1 θ' π (by omega) s))
    exact integral_mono_ae hL_int hR_int (hae_bound.mono fun _ h ↦ h.1)

/-- Summed trajectory tower bound for the value difference decomposition (`\eqref{vdiff2}`,
`appendix.tex:844-850`). -/
theorem totalRewardValue_sub_le_sum_stateError [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ θ' : Θ) (π : DetPolicy O A) :
    M.totalRewardValue θ π - M.totalRewardValue θ' π ≤
      ∑ h ∈ Finset.Icc 1 M.H,
        ∫ s, M.stateMarginalDet θ' π (h - 1) s * M.stateError A2 θ θ' π h s ∂M.μS := by
  rw [M.lemma_dec A2 θ θ' π]
  calc _ ≤ ∑ m : Fin M.H, ∫ s, M.stateMarginalDet θ' π m.1 s *
            M.stateError A2 θ θ' π (m.1 + 1) s ∂M.μS :=
          Finset.sum_le_sum fun m _ ↦ M.bellmanDiff_le_integral_stateError A2 θ θ' π m.2
    _ = ∑ m ∈ Finset.range M.H, ∫ s, M.stateMarginalDet θ' π m s *
            M.stateError A2 θ θ' π (m + 1) s ∂M.μS :=
          Fin.sum_univ_eq_sum_range (fun m ↦ ∫ s, M.stateMarginalDet θ' π m s *
            M.stateError A2 θ θ' π (m + 1) s ∂M.μS) M.H
    _ = ∑ h ∈ Finset.Icc 1 M.H, ∫ s, M.stateMarginalDet θ' π (h - 1) s *
            M.stateError A2 θ θ' π h s ∂M.μS :=
          Finset.sum_bij (fun m _ ↦ m + 1)
            (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun h hh ↦ ⟨h - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hh; omega),
              by rw [Finset.mem_Icc] at hh; omega⟩) (fun _ _ ↦ by simp)


end EpisodicPOMDP

end Papers.arxiv_2204_09787
