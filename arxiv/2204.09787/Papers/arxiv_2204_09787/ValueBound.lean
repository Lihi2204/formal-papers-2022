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

public import Papers.arxiv_2204_09787.Bellman

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Value Function Representation, Uniform Value Bounds, and State-Conditioned Bellman Equivalence

This module formalizes the state-conditioned expected total reward `stateQFun`, the bridge
representation of the backward value function (`Lemma \ref{911118}`), the uniform value bound
$|V^{\theta, \pi}_h(\overline{\tau}_h)| \le \gamma H$ (`Lemma \ref{coro2}`), and the
state-conditioned Bellman equivalence (`Lemma \ref{blemma-g}`) from Cai, Yang, and Wang
(`arXiv:2204.09787v1`).

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.stateQFun`: backward-recursive state-conditioned
  expected total reward
  $\mathbb{E}_{\theta, \pi}[\sum_{i=1}^H \mathbf{r}_i \mid \mathbf{s}_h = s, \sigma_{h-1}]$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_911118`: bridge representation of
  $V^{\theta, \pi}_h$ (`Lemma \ref{911118}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_coro2`: uniform value bound
  $|V^{\theta, \pi}_h(\overline{\tau}_h)| \le \gamma H$ (`Lemma \ref{coro2}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.obsGivenPrevState`: one-step observation density
  $p_\theta(\mathbf{o}_{m+1} = o \mid \mathbf{s}_m = s, \mathbf{a}_m = a)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.condExpFullGivenStateSigma`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.condExpFiniteBellmanGivenStateSigma`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.condExpNextGivenStateSigma`: conditional expectations
  given $(\mathbf{s}_{h-1}, \sigma_{h-1})$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_blemma_g`: state-conditioned variant of
  Operators Equivalence (`Lemma \ref{blemma-g}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.abs_condExpNextGivenStateSigma_le`: sup-norm
  contraction of `condExpNextGivenStateSigma`.

## Source correspondence

* `appendix.tex` §E.1.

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

/-! ### State-Conditioned Expected Total Reward `stateQFun` -/

/-- State-conditioned expected total reward
$\mathbb{E}_{\theta, \pi}[\sum_{i=1}^H \mathbf{r}_i \mid \mathbf{s}_{m+1} = s, \sigma_m = \sigma]$
(`appendix.tex:1569`), defined by backward recursion from `m = M.H` downward. -/
def stateQFun (θ : Θ) (π : DetPolicy O A) : ∀ m : ℕ, PreActionHist O A m → S → ℝ :=
  fun m ↦
    if _hm : m < M.H then
      fun σ s ↦ ∫ o, (∫ s',
        stateQFun θ π (m + 1)
          ((fullHistSnoc σ o).snocAction (π.act (m + 1) (fullHistSnoc σ o).toObsHist)) s' *
          M.transDensity θ (m + 1) s' s (π.act (m + 1) (fullHistSnoc σ o).toObsHist) ∂M.μS) *
        M.emitDensity θ (m + 1) o s ∂M.μO
    else if hEq : m = M.H then
      fun σ _ ↦ ∑ i : Fin M.H, M.reward ((hEq ▸ σ).obs i) ((hEq ▸ σ).acts i)
    else fun _ _ ↦ 0
termination_by m => M.H - m

@[simp] lemma stateQFun_H (θ : Θ) (π : DetPolicy O A) (σ : PreActionHist O A M.H) (s : S) :
    M.stateQFun θ π M.H σ s = ∑ i : Fin M.H, M.reward (σ.obs i) (σ.acts i) := by
  rw [stateQFun]; simp

lemma stateQFun_step (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H)
    (σ : PreActionHist O A m) (s : S) :
    M.stateQFun θ π m σ s =
      ∫ o, (∫ s',
        M.stateQFun θ π (m + 1)
          ((fullHistSnoc σ o).snocAction (π.act (m + 1) (fullHistSnoc σ o).toObsHist)) s' *
          M.transDensity θ (m + 1) s' s (π.act (m + 1) (fullHistSnoc σ o).toObsHist) ∂M.μS) *
        M.emitDensity θ (m + 1) o s ∂M.μO := by
  rw [stateQFun]; simp [hm]

lemma stateQFun_nonneg (θ : Θ) (π : DetPolicy O A) (m : ℕ) (σ : PreActionHist O A m) (s : S) :
    0 ≤ M.stateQFun θ π m σ s := by
  by_cases hle : m ≤ M.H
  · suffices ∀ k m (σ : PreActionHist O A m) (s : S), m ≤ M.H → M.H - m = k →
        0 ≤ M.stateQFun θ π m σ s from this (M.H - m) m σ s hle rfl
    intro k; induction k with
    | zero =>
      intro m σ s hle hk; obtain rfl : m = M.H := by omega
      rw [M.stateQFun_H]; exact Finset.sum_nonneg fun _ _ ↦ M.reward_nonneg _ _
    | succ k ih =>
      intro m σ s hle hk; rw [M.stateQFun_step θ π (by omega)]
      exact integral_nonneg fun o ↦ mul_nonneg (integral_nonneg fun s' ↦ mul_nonneg
        (ih (m + 1) _ s' (by omega) (by omega)) (M.trans_nonneg ..)) (M.emit_nonneg ..)
  · rw [stateQFun]; simp [show ¬m < M.H by omega, show m ≠ M.H by omega]

lemma stateQFun_le_H (θ : Θ) (π : DetPolicy O A) (m : ℕ) (σ : PreActionHist O A m) (s : S) :
    M.stateQFun θ π m σ s ≤ (M.H : ℝ) := by
  by_cases hle : m ≤ M.H
  · suffices ∀ k m (σ : PreActionHist O A m) (s : S), m ≤ M.H → M.H - m = k →
        M.stateQFun θ π m σ s ≤ (M.H : ℝ) from this (M.H - m) m σ s hle rfl
    intro k; induction k with
    | zero =>
      intro m σ s hle hk; obtain rfl : m = M.H := by omega
      rw [M.stateQFun_H]; exact (Finset.sum_le_sum fun _ _ ↦ M.reward_le_one _ _).trans (by simp)
    | succ k ih =>
      intro m σ s hle hk; rw [M.stateQFun_step θ π (by omega)]
      have hinner : ∀ o : O,
          ∫ s', M.stateQFun θ π (m + 1)
            ((fullHistSnoc σ o).snocAction (π.act (m + 1) (fullHistSnoc σ o).toObsHist)) s' *
            M.transDensity θ (m + 1) s' s (π.act (m + 1) (fullHistSnoc σ o).toObsHist) ∂M.μS ≤
            (M.H : ℝ) := fun o ↦ by
        calc _ ≤ ∫ s', (M.H : ℝ) *
              M.transDensity θ (m + 1) s' s (π.act (m + 1) (fullHistSnoc σ o).toObsHist) ∂M.μS :=
              integral_mono_of_nonneg
                (ae_of_all _ fun s' ↦ mul_nonneg (M.stateQFun_nonneg ..) (M.trans_nonneg ..))
                ((integrable_of_integral_eq_one (M.trans_integral ..)).const_mul (M.H : ℝ))
                (ae_of_all _ fun s' ↦ mul_le_mul_of_nonneg_right
                  (ih (m + 1) _ s' (by omega) (by omega)) (M.trans_nonneg ..))
          _ = (M.H : ℝ) := by rw [integral_const_mul, M.trans_integral, mul_one]
      calc _ ≤ ∫ o, (M.H : ℝ) * M.emitDensity θ (m + 1) o s ∂M.μO :=
            integral_mono_of_nonneg
              (ae_of_all _ fun o ↦ mul_nonneg
                (integral_nonneg fun s' ↦ mul_nonneg (M.stateQFun_nonneg ..) (M.trans_nonneg ..))
                (M.emit_nonneg ..))
              ((integrable_of_integral_eq_one (M.emit_integral ..)).const_mul (M.H : ℝ))
              (ae_of_all _ fun o ↦ mul_le_mul_of_nonneg_right (hinner o) (M.emit_nonneg ..))
        _ = (M.H : ℝ) := by rw [integral_const_mul, M.emit_integral, mul_one]
  · rw [stateQFun]
    simp only [show ¬m < M.H by omega, show m ≠ M.H by omega, ↓reduceDIte]
    exact Nat.cast_nonneg M.H

private lemma measurable_snoc_fin {X α : Type*} [MeasurableSpace X] [MeasurableSpace α] {m : ℕ}
    {f : X → Fin m → α} {g : X → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ Fin.snoc (α := fun _ ↦ α) (f x) (g x) :=
  Measurable.of_eval fun j ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; exact hg)
    (fun k ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp hf) j

omit [MeasurableSpace O] [MeasurableSpace A] in
private lemma snocAction_fullHistSnoc_eq {m : ℕ} (obs : Fin m → O) (acts : Fin m → A)
    (o : O) (a : A) :
    (fullHistSnoc (⟨obs, acts⟩ : PreActionHist O A m) o).snocAction a =
      ⟨Fin.snoc obs o, Fin.snoc acts a⟩ := by
  ext i <;> simp [FullHist.snocAction_obs, FullHist.snocAction_acts,
    fullHistSnoc_obs, fullHistSnoc_acts]

private lemma measurable_stateQFun_prod [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    Measurable (fun p : ((Fin m → O) × (Fin m → A)) × S ↦
      M.stateQFun θ π m ⟨p.1.1, p.1.2⟩ p.2) := by
  by_cases hle : m ≤ M.H
  · suffices ∀ k m, m ≤ M.H → M.H - m = k →
        Measurable (fun p : ((Fin m → O) × (Fin m → A)) × S ↦
          M.stateQFun θ π m ⟨p.1.1, p.1.2⟩ p.2) from this (M.H - m) m hle rfl
    intro k; induction k with
    | zero =>
      intro m hle hk; obtain rfl : m = M.H := by omega
      rw [show (fun p : ((Fin M.H → O) × (Fin M.H → A)) × S ↦
            M.stateQFun θ π M.H ⟨p.1.1, p.1.2⟩ p.2) =
          fun p ↦ ∑ i : Fin M.H, Function.uncurry M.reward (p.1.1 i, p.1.2 i) from
        funext fun p ↦ M.stateQFun_H θ π ⟨p.1.1, p.1.2⟩ p.2]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ M.measurable_reward.comp
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
    | succ k ih =>
      intro m hle hk; have hm : m < M.H := by omega
      have hih := ih (m + 1) (by omega) (by omega)
      have hobs1 : Measurable (fun q : (((Fin m → O) × (Fin m → A)) × S) × O ↦
          Fin.snoc (α := fun _ ↦ O) q.1.1.1 q.2) :=
        measurable_snoc_fin (measurable_fst.comp (measurable_fst.comp measurable_fst))
          measurable_snd
      have hact := (π.measurable_act (m + 1)).comp hobs1
      have hacts1 := measurable_snoc_fin
        (measurable_snd.comp (measurable_fst.comp measurable_fst)) hact
      have hinner_ker : Measurable (fun r : ((((Fin m → O) × (Fin m → A)) × S) × O) × S ↦
          M.stateQFun θ π (m + 1)
            ⟨Fin.snoc r.1.1.1.1 r.1.2,
              Fin.snoc r.1.1.1.2 (π.act (m + 1) (Fin.snoc r.1.1.1.1 r.1.2))⟩ r.2 *
            M.transDensity θ (m + 1) r.2 r.1.1.2
              (π.act (m + 1) (Fin.snoc r.1.1.1.1 r.1.2))) :=
        (hih.comp (((hobs1.comp measurable_fst).prodMk (hacts1.comp measurable_fst)).prodMk
            measurable_snd)).mul
          (measurable_act_choice (hact.comp measurable_fst) fun a ↦
            (M.measurable_trans θ (m + 1) a).comp
              (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))))
      have houter := (hinner_ker.stronglyMeasurable.integral_prod_right' (ν := M.μS)).measurable.mul
        ((M.measurable_emit θ (m + 1)).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      rw [show (fun p : ((Fin m → O) × (Fin m → A)) × S ↦ M.stateQFun θ π m ⟨p.1.1, p.1.2⟩ p.2) =
          fun p ↦ ∫ o, (∫ s', M.stateQFun θ π (m + 1)
            ⟨Fin.snoc p.1.1 o, Fin.snoc p.1.2 (π.act (m + 1) (Fin.snoc p.1.1 o))⟩ s' *
            M.transDensity θ (m + 1) s' p.2 (π.act (m + 1) (Fin.snoc p.1.1 o)) ∂M.μS) *
            M.emitDensity θ (m + 1) o p.2 ∂M.μO from funext fun p ↦ by
        rw [M.stateQFun_step θ π hm]
        simp_rw [FullHist.toObsHist_def, fullHistSnoc_obs, snocAction_fullHistSnoc_eq]]
      exact houter.stronglyMeasurable.integral_prod_right'.measurable
  · rw [show (fun p : ((Fin m → O) × (Fin m → A)) × S ↦ M.stateQFun θ π m ⟨p.1.1, p.1.2⟩ p.2) =
      fun _ ↦ 0 from funext fun _ ↦ by
        rw [stateQFun]; simp [show ¬m < M.H by omega, show m ≠ M.H by omega]]
    exact measurable_const

lemma measurable_stateQFun [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    Measurable (fun p : PreActionHist O A m × S ↦ M.stateQFun θ π m p.1 p.2) :=
  (M.measurable_stateQFun_prod θ π m).comp
    ((((measurable_preActionHist_obs m).comp measurable_fst).prodMk
      ((measurable_preActionHist_acts m).comp measurable_fst)).prodMk measurable_snd)

/-! ### Value Function Bridge Representation (`Lemma \ref{911118}`) and Uniform Bound
(`Lemma \ref{coro2}`) -/

private lemma integral_twoStepObsDensity_o2 (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ : O) :
    ∫ o₂ : O, M.twoStepObsDensity θ h a s o₁ o₂ ∂M.μO = M.emitDensity θ h o₁ s := by
  have hm : Measurable (fun o₂ : O ↦ M.twoStepObsDensity θ h a s o₁ o₂) :=
    (M.measurable_twoStepObsDensity θ h a).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hint : Integrable (fun o₂ : O ↦ M.twoStepObsDensity θ h a s o₁ o₂) M.μO :=
    integrable_of_lintegral_lt_top hm.aestronglyMeasurable (M.twoStepObsDensity_nonneg θ h a s o₁)
      (by rw [M.lintegral_twoStepObsDensity_o2]; exact ENNReal.ofReal_lt_top)
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (M.twoStepObsDensity_nonneg θ h a s o₁))
  rw [M.lintegral_twoStepObsDensity_o2] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun o₂ ↦ M.twoStepObsDensity_nonneg θ h a s o₁ o₂)
    (M.emit_nonneg ..)).mp hof

omit [MeasurableSpace O] [MeasurableSpace A] in
private lemma fullHistTotalReward_fullHistSnoc (r : O → A → ℝ) (H : ℕ)
    (σ : PreActionHist O A H) (o : O) :
    fullHistTotalReward r H (fullHistSnoc σ o) = ∑ i : Fin H, r (σ.obs i) (σ.acts i) := by
  simp [fullHistTotalReward_def, fullHistSnoc_obs, fullHistSnoc_acts]

private lemma valueFun_eq_of_eq_H {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A)
    {n : ℕ} (hn : n = M.H) (σ : PreActionHist O A n) (o o' : O) :
    M.valueFun A2 θ π n (fullHistSnoc σ o) = M.valueFun A2 θ π n (fullHistSnoc σ o') := by
  subst hn; rw [M.valueFun_H, M.valueFun_H, fullHistTotalReward_fullHistSnoc,
    fullHistTotalReward_fullHistSnoc]

private lemma valueFun_eq_integral_stateQFun_of_eq_H {ds do_ : ℕ}
    {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {n : ℕ} (hn : n = M.H)
    (σ : PreActionHist O A n) (o : O) (s : S) (a : A) :
    M.valueFun A2 θ π n (fullHistSnoc σ o) =
      ∫ s', M.stateQFun θ π n σ s' * M.transDensity θ n s' s a ∂M.μS := by
  subst hn
  simp_rw [M.stateQFun_H, integral_const_mul, M.trans_integral, mul_one, M.valueFun_H,
    fullHistTotalReward_fullHistSnoc]

private def swapStateObsEquiv : ((S × O) × S) × O ≃ᵐ ((O × O) × S) × S :=
  (((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl S)).trans
      MeasurableEquiv.prodAssoc).prodCongr (MeasurableEquiv.refl O)).trans
    (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl O).prodCongr MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodAssoc.symm)))

private lemma swapStateObsEquiv_apply (x : ((S × O) × S) × O) :
    swapStateObsEquiv x = (((x.1.1.2, x.2), x.1.1.1), x.1.2) := by rfl

private lemma measurePreserving_swapStateObsEquiv :
    MeasurePreserving (swapStateObsEquiv (S := S) (O := O))
      (((M.μS.prod M.μO).prod M.μS).prod M.μO)
      (((M.μO.prod M.μO).prod M.μS).prod M.μS) := by
  have h1 := ((measurePreserving_prodAssoc M.μO M.μS M.μS).comp
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id M.μS))).prod
    (MeasurePreserving.id M.μO)
  have h2 := ((MeasurePreserving.id M.μO).prod Measure.measurePreserving_swap).comp
    ((measurePreserving_prodAssoc M.μO (M.μS.prod M.μS) M.μO).comp h1)
  exact (measurePreserving_prodAssoc (M.μO.prod M.μO) M.μS M.μS).symm.comp
    ((measurePreserving_prodAssoc M.μO M.μO (M.μS.prod M.μS)).symm.comp h2)

/-- Bridge representation of the backward value function (`Lemma \ref{911118}`,
`appendix.tex:1565-1670`): for every `m < M.H` (corresponding to $h = m + 1 \in [H]$) and
$\overline{\tau}_h \in \overline{\Gamma}_h$,
$V^{\theta, \pi}_h(\overline{\tau}_h) = \int_{\mathcal{S}} Q^{\theta, \pi}_h(\sigma_{h-1}, s_h)
\cdot \mathcal{Z}^\theta_h(s_h, o_h)\,d\mu_{\mathcal{S}}(s_h)$. -/
theorem lemma_911118 [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m < M.H) (τ : FullHist O A (m + 1)) :
    M.valueFun A2 θ π m τ =
      ∫ s, M.stateQFun θ π m τ.preAction s * A2.Z θ (m + 1) s τ.lastObs ∂M.μS := by
  obtain ⟨k, hk⟩ : ∃ k, M.H - 1 - m = k := ⟨M.H - 1 - m, rfl⟩
  induction k generalizing m with
  | zero =>
    have hm1 : m + 1 = M.H := by omega
    let σ := τ.preAction
    let aTilde : O → A := fun o₁ ↦ π.act (m + 1) (fullHistSnoc σ o₁).toObsHist
    let σ₁ : O → PreActionHist O A (m + 1) := fun o₁ ↦ (fullHistSnoc σ o₁).snocAction (aTilde o₁)
    let Rval : O → ℝ := fun o₁ ↦ M.valueFun A2 θ π (m + 1) (fullHistSnoc (σ₁ o₁) τ.lastObs)
    have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
      (measurable_fullHistSnoc m).comp (measurable_const.prodMk measurable_id)
    have ha : Measurable aTilde :=
      (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp hsnoc)
    have hm_R : Measurable Rval :=
      (M.measurable_valueFun A2 θ π (m + 1)).comp (measurable_snoc_step hsnoc ha measurable_const)
    have hR_bdd : ∀ o₁, |Rval o₁| ≤ (M.H : ℝ) := fun o₁ ↦ by
      simpa [hm1] using M.valueFun_abs_le_pow A2 θ π (m := m + 1) (by omega)
        (fullHistSnoc (σ₁ o₁) τ.lastObs)
    let G : (O × O) × S → ℝ := fun w ↦
      Rval w.1.1 * (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
        A2.Z θ (m + 1) w.2 τ.lastObs)
    have hm_2s : Measurable (fun w : (O × O) × S ↦
        M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2) :=
      measurable_act_choice (ha.comp (measurable_fst.comp measurable_fst)) fun a ↦
        (M.measurable_twoStepObsDensity θ (m + 1) a).comp (measurable_snd.prodMk measurable_fst)
    have hm_Z : Measurable (fun w : (O × O) × S ↦ A2.Z θ (m + 1) w.2 τ.lastObs) :=
      (A2.measurable_Z θ (m + 1)).comp (measurable_snd.prodMk measurable_const)
    have hG_int : Integrable G ((M.μO.prod M.μO).prod M.μS) := by
      refine ⟨((hm_R.comp (measurable_fst.comp measurable_fst)).mul (hm_2s.mul hm_Z))
        |>.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle : ∀ w : (O × O) × S, ‖G w‖ₑ ≤ ENNReal.ofReal (M.H : ℝ) * ENNReal.ofReal
          (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
            |A2.Z θ (m + 1) w.2 τ.lastObs|) := fun w ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Nat.cast_nonneg M.H)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [G]; rw [abs_mul, abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg ..)]
        exact mul_le_mul_of_nonneg_right (hR_bdd w.1.1)
          (mul_nonneg (M.twoStepObsDensity_nonneg ..) (abs_nonneg _))
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((M.lintegral_twoStep_mul_abs_Z_le A2 θ (m + 1) ha τ.lastObs).trans_lt
          ENNReal.ofReal_lt_top)
    have hLHS : ∫ w, G w ∂((M.μO.prod M.μO).prod M.μS) = M.valueFun A2 θ π m τ := by
      rw [integral_prod _ hG_int]
      have h_inner : ∀ r : O × O, ∫ s : S, G (r, s) ∂M.μS =
          M.valueFun A2 θ π (m + 1) (fullHistSnoc (σ₁ r.1) r.2) *
            M.bridgeKernelB A2 θ (m + 1) (aTilde r.1) τ.lastObs r.1 r.2 := fun r ↦ by
        rw [show (fun s : S ↦ G (r, s)) = fun s ↦ Rval r.1 *
            (M.twoStepObsDensity θ (m + 1) (aTilde r.1) s r.1 r.2 *
              A2.Z θ (m + 1) s τ.lastObs) from rfl,
          integral_const_mul, ← M.bridgeKernelB_apply,
          M.valueFun_eq_of_eq_H A2 θ π hm1 (σ₁ r.1) r.2 τ.lastObs]
      have hint_r := hG_int.integral_prod_left.congr (ae_of_all _ h_inner)
      simp_rw [h_inner]
      rw [integral_prod _ hint_r, M.valueFun_step A2 θ π hm, M.finiteBellmanOp_apply]
      have htm : ∀ o₁, tailMirror τ o₁ = fullHistSnoc σ o₁ := fun o₁ ↦ by
        rw [← fullHistSnoc_preAction_lastObs τ, tailMirror_fullHistSnoc]
      exact integral_congr_ae (ae_of_all _ fun o₁ ↦
        integral_congr_ae (ae_of_all _ fun o₂ ↦ by simp only [σ₁, aTilde, htm]))
    have hRHS : ∫ w, G w ∂((M.μO.prod M.μO).prod M.μS) =
        ∫ s, M.stateQFun θ π m σ s * A2.Z θ (m + 1) s τ.lastObs ∂M.μS := by
      rw [integral_prod_symm _ hG_int]
      refine integral_congr_ae ?_
      filter_upwards [hG_int.prod_left_ae] with s hs
      rw [integral_prod _ hs]
      have h_o2 : ∀ o₁ : O, ∫ o₂ : O, G ((o₁, o₂), s) ∂M.μO =
          (Rval o₁ * M.emitDensity θ (m + 1) o₁ s) * A2.Z θ (m + 1) s τ.lastObs := fun o₁ ↦ by
        rw [show (fun o₂ : O ↦ G ((o₁, o₂), s)) = fun o₂ ↦
            (Rval o₁ * A2.Z θ (m + 1) s τ.lastObs) *
              M.twoStepObsDensity θ (m + 1) (aTilde o₁) s o₁ o₂ from funext fun o₂ ↦ by
            simp only [G]; ring,
          integral_const_mul, M.integral_twoStepObsDensity_o2]; ring
      simp_rw [h_o2]; rw [integral_mul_const, M.stateQFun_step θ π hm σ s]; congr 1
      refine integral_congr_ae (ae_of_all _ fun o₁ ↦ ?_); dsimp only [Rval]
      rw [M.valueFun_eq_integral_stateQFun_of_eq_H A2 θ π hm1 (σ₁ o₁) τ.lastObs s (aTilde o₁)]
    exact hLHS.symm.trans hRHS
  | succ k ih =>
    have hm1 : m + 1 < M.H := by omega
    let σ := τ.preAction
    let aTilde : O → A := fun o₁ ↦ π.act (m + 1) (fullHistSnoc σ o₁).toObsHist
    let σ₁ : O → PreActionHist O A (m + 1) := fun o₁ ↦ (fullHistSnoc σ o₁).snocAction (aTilde o₁)
    have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
      (measurable_fullHistSnoc m).comp (measurable_const.prodMk measurable_id)
    have ha : Measurable aTilde :=
      (π.measurable_act (m + 1)).comp ((measurable_toObsHist (m + 1)).comp hsnoc)
    let K : ((O × O) × S) × S → ℝ := fun x ↦
      (M.stateQFun θ π (m + 1) (σ₁ x.1.1.1) x.2 * A2.Z θ (m + 2) x.2 x.1.1.2) *
        (M.twoStepObsDensity θ (m + 1) (aTilde x.1.1.1) x.1.2 x.1.1.1 x.1.1.2 *
          A2.Z θ (m + 1) x.1.2 τ.lastObs)
    have hm_Q : Measurable (fun x : ((O × O) × S) × S ↦
        M.stateQFun θ π (m + 1) (σ₁ x.1.1.1) x.2) := by
      rw [show (fun x : ((O × O) × S) × S ↦ M.stateQFun θ π (m + 1) (σ₁ x.1.1.1) x.2) =
          fun x ↦ M.stateQFun θ π (m + 1)
            ⟨Fin.snoc σ.obs x.1.1.1, Fin.snoc σ.acts (aTilde x.1.1.1)⟩ x.2 from funext fun x ↦ by
        congr 1; exact snocAction_fullHistSnoc_eq σ.obs σ.acts x.1.1.1 (aTilde x.1.1.1)]
      exact (M.measurable_stateQFun_prod θ π (m + 1)).comp
        (((measurable_snoc_fin measurable_const
            (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snoc_fin measurable_const
            (ha.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))).prodMk
          measurable_snd)
    have hm_Z2 : Measurable (fun x : ((O × O) × S) × S ↦ A2.Z θ (m + 2) x.2 x.1.1.2) :=
      (A2.measurable_Z θ (m + 2)).comp
        (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    have hm_2s : Measurable (fun x : ((O × O) × S) × S ↦
        M.twoStepObsDensity θ (m + 1) (aTilde x.1.1.1) x.1.2 x.1.1.1 x.1.1.2) :=
      measurable_act_choice (ha.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        fun a ↦ (M.measurable_twoStepObsDensity θ (m + 1) a).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    have hm_Z1 : Measurable (fun x : ((O × O) × S) × S ↦ A2.Z θ (m + 1) x.1.2 τ.lastObs) :=
      (A2.measurable_Z θ (m + 1)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_const)
    have hK_int : Integrable K (((M.μO.prod M.μO).prod M.μS).prod M.μS) := by
      refine ⟨((hm_Q.mul hm_Z2).mul (hm_2s.mul hm_Z1)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      let Bfun : ((O × O) × S) × S → ℝ≥0∞ := fun x ↦
        (ENNReal.ofReal (M.H : ℝ) *
          ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde x.1.1.1) x.1.2 x.1.1.1 x.1.1.2 *
            |A2.Z θ (m + 1) x.1.2 τ.lastObs|)) *
          ENNReal.ofReal |A2.Z θ (m + 2) x.2 x.1.1.2|
      have hm_B : Measurable Bfun :=
        (measurable_const.mul (hm_2s.mul (continuous_abs.measurable.comp hm_Z1)).ennreal_ofReal)
          |>.mul (continuous_abs.measurable.comp hm_Z2).ennreal_ofReal
      have hle_B : ∀ x, ‖K x‖ₑ ≤ Bfun x := fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        have h1 : |K x| ≤ (M.H : ℝ) *
            (M.twoStepObsDensity θ (m + 1) (aTilde x.1.1.1) x.1.2 x.1.1.1 x.1.1.2 *
              |A2.Z θ (m + 1) x.1.2 τ.lastObs|) * |A2.Z θ (m + 2) x.2 x.1.1.2| := by
          dsimp only [K]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (M.stateQFun_nonneg ..),
            abs_of_nonneg (M.twoStepObsDensity_nonneg ..)]
          have hq := M.stateQFun_le_H θ π (m + 1) (σ₁ x.1.1.1) x.2
          have hnn := mul_nonneg (mul_nonneg (M.twoStepObsDensity_nonneg θ (m + 1)
            (aTilde x.1.1.1) x.1.2 x.1.1.1 x.1.1.2) (abs_nonneg (A2.Z θ (m + 1) x.1.2 τ.lastObs)))
            (abs_nonneg (A2.Z θ (m + 2) x.2 x.1.1.2))
          nlinarith
        refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg M.H)
            (mul_nonneg (M.twoStepObsDensity_nonneg ..) (abs_nonneg _))),
          ENNReal.ofReal_mul (Nat.cast_nonneg M.H)]
      refine (lintegral_mono hle_B).trans_lt ?_
      rw [MeasureTheory.lintegral_prod _ hm_B.aemeasurable]
      have hinner : ∀ w : (O × O) × S, ∫⁻ s' : S, Bfun (w, s') ∂M.μS ≤
          (ENNReal.ofReal (M.H : ℝ) * ENNReal.ofReal A2.γ) *
            ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
              |A2.Z θ (m + 1) w.2 τ.lastObs|) := fun w ↦ by
        rw [show (fun s' : S ↦ Bfun (w, s')) = fun s' ↦
            (ENNReal.ofReal (M.H : ℝ) *
              ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
                |A2.Z θ (m + 1) w.2 τ.lastObs|)) *
              ENNReal.ofReal |A2.Z θ (m + 2) s' w.1.2| from rfl,
          lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
        have hz2 : ∫⁻ s' : S, ENNReal.ofReal |A2.Z θ (m + 2) s' w.1.2| ∂M.μS ≤
            ENNReal.ofReal A2.γ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (A2.integrable_Z_left θ (m + 2) w.1.2).abs
            (ae_of_all _ fun _ ↦ abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (A2.l1_Z_le θ (m + 2) w.1.2)
        calc _ ≤ (ENNReal.ofReal (M.H : ℝ) *
              ENNReal.ofReal (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
                |A2.Z θ (m + 1) w.2 τ.lastObs|)) * ENNReal.ofReal A2.γ :=
              mul_le_mul_of_nonneg_left hz2 zero_le
          _ = _ := by ring
      refine (lintegral_mono hinner).trans_lt ?_
      rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        ((M.lintegral_twoStep_mul_abs_Z_le A2 θ (m + 1) ha τ.lastObs).trans_lt
          ENNReal.ofReal_lt_top)
    have hLHS : ∫ x, K x ∂(((M.μO.prod M.μO).prod M.μS).prod M.μS) =
        M.valueFun A2 θ π m τ := by
      rw [integral_prod _ hK_int]
      have h_s' : ∀ w : (O × O) × S, ∫ s' : S, K (w, s') ∂M.μS =
          M.valueFun A2 θ π (m + 1) (fullHistSnoc (σ₁ w.1.1) w.1.2) *
            (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
              A2.Z θ (m + 1) w.2 τ.lastObs) := fun w ↦ by
        rw [show (fun s' : S ↦ K (w, s')) = fun s' ↦
            (M.stateQFun θ π (m + 1) (σ₁ w.1.1) s' * A2.Z θ (m + 2) s' w.1.2) *
              (M.twoStepObsDensity θ (m + 1) (aTilde w.1.1) w.2 w.1.1 w.1.2 *
                A2.Z θ (m + 1) w.2 τ.lastObs) from rfl, integral_mul_const]
        have hih := ih (m := m + 1) hm1 (fullHistSnoc (σ₁ w.1.1) w.1.2) (by omega)
        simp only [preAction_fullHistSnoc, lastObs_fullHistSnoc] at hih; rw [hih]
      have hint_w := hK_int.integral_prod_left.congr (ae_of_all _ h_s')
      simp_rw [h_s']; rw [integral_prod _ hint_w]
      have h_s : ∀ r : O × O, ∫ s : S,
          M.valueFun A2 θ π (m + 1) (fullHistSnoc (σ₁ r.1) r.2) *
            (M.twoStepObsDensity θ (m + 1) (aTilde r.1) s r.1 r.2 *
              A2.Z θ (m + 1) s τ.lastObs) ∂M.μS =
          M.valueFun A2 θ π (m + 1) (fullHistSnoc (σ₁ r.1) r.2) *
            M.bridgeKernelB A2 θ (m + 1) (aTilde r.1) τ.lastObs r.1 r.2 := fun r ↦ by
        rw [integral_const_mul, ← M.bridgeKernelB_apply]
      have hint_r := hint_w.integral_prod_left.congr (ae_of_all _ h_s)
      simp_rw [h_s]
      rw [integral_prod _ hint_r, M.valueFun_step A2 θ π hm, M.finiteBellmanOp_apply]
      have htm : ∀ o₁, tailMirror τ o₁ = fullHistSnoc σ o₁ := fun o₁ ↦ by
        rw [← fullHistSnoc_preAction_lastObs τ, tailMirror_fullHistSnoc]
      exact integral_congr_ae (ae_of_all _ fun o₁ ↦
        integral_congr_ae (ae_of_all _ fun o₂ ↦ by simp only [σ₁, aTilde, htm]))
    have hRHS : ∫ x, K x ∂(((M.μO.prod M.μO).prod M.μS).prod M.μS) =
        ∫ s, M.stateQFun θ π m σ s * A2.Z θ (m + 1) s τ.lastObs ∂M.μS := by
      have hmp := M.measurePreserving_swapStateObsEquiv
      have hK_int' : Integrable (fun y : ((S × O) × S) × O ↦ K (swapStateObsEquiv y))
          (((M.μS.prod M.μO).prod M.μS).prod M.μO) :=
        (hmp.integrable_comp_emb swapStateObsEquiv.measurableEmbedding).mpr hK_int
      rw [← hmp.integral_comp swapStateObsEquiv.measurableEmbedding K, integral_prod _ hK_int']
      have h_o2 : ∀ z : (S × O) × S, ∫ o₂ : O, K (swapStateObsEquiv (z, o₂)) ∂M.μO =
          (M.stateQFun θ π (m + 1) (σ₁ z.1.2) z.2 *
            M.transDensity θ (m + 1) z.2 z.1.1 (aTilde z.1.2)) *
            (M.emitDensity θ (m + 1) z.1.2 z.1.1 * A2.Z θ (m + 1) z.1.1 τ.lastObs) := fun z ↦ by
        have hlinv := A2.left_inv_on_span θ (m + 2) (by omega) (by omega)
          (fun s'' ↦ M.transDensity θ (m + 1) s'' z.1.1 (aTilde z.1.2))
          (M.transDensity_mem_span A1 (by omega) (by omega) θ z.1.1 (aTilde z.1.2)) z.2
        have hrew : (fun o₂ : O ↦ K (swapStateObsEquiv (z, o₂))) = fun o₂ ↦
            (M.stateQFun θ π (m + 1) (σ₁ z.1.2) z.2 *
              (M.emitDensity θ (m + 1) z.1.2 z.1.1 * A2.Z θ (m + 1) z.1.1 τ.lastObs)) *
              (A2.Z θ (m + 2) z.2 o₂ * M.emissionFun θ (m + 2)
                (fun s'' ↦ M.transDensity θ (m + 1) s'' z.1.1 (aTilde z.1.2)) o₂) :=
          funext fun o₂ ↦ by
            simp only [K, swapStateObsEquiv_apply, M.twoStepObsDensity_apply, M.emissionFun_apply]
            have heq : (∫ s'', M.transDensity θ (m + 1) s'' z.1.1 (aTilde z.1.2) *
                M.emitDensity θ (m + 2) o₂ s'' ∂M.μS) =
              ∫ s'', M.emitDensity θ (m + 2) o₂ s'' *
                M.transDensity θ (m + 1) s'' z.1.1 (aTilde z.1.2) ∂M.μS := by
              congr 1; ext s''; ring
            rw [heq]; ring
        rw [hrew, integral_const_mul, hlinv]; ring
      have hint_z := hK_int'.integral_prod_left.congr (ae_of_all _ h_o2)
      simp_rw [h_o2]; rw [integral_prod _ hint_z]
      have h_s' : ∀ p : S × O, ∫ s' : S,
          (M.stateQFun θ π (m + 1) (σ₁ p.2) s' *
            M.transDensity θ (m + 1) s' p.1 (aTilde p.2)) *
            (M.emitDensity θ (m + 1) p.2 p.1 * A2.Z θ (m + 1) p.1 τ.lastObs) ∂M.μS =
          ((∫ s', M.stateQFun θ π (m + 1) (σ₁ p.2) s' *
            M.transDensity θ (m + 1) s' p.1 (aTilde p.2) ∂M.μS) *
            M.emitDensity θ (m + 1) p.2 p.1) * A2.Z θ (m + 1) p.1 τ.lastObs := fun p ↦ by
        rw [integral_mul_const]; ring
      have hint_p := hint_z.integral_prod_left.congr (ae_of_all _ h_s')
      simp_rw [h_s']; rw [integral_prod _ hint_p]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only; rw [integral_mul_const, M.stateQFun_step θ π hm σ s]
    exact hLHS.symm.trans hRHS

/-- Uniform bound on backward value functions (`Lemma \ref{coro2}`, `appendix.tex:1672-1693`):
$|V^{\theta, \pi}_h(\overline{\tau}_h)| \le \gamma H$ for every `m ≤ M.H` and
`τ : FullHist O A (m + 1)`. -/
theorem lemma_coro2 [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m : ℕ} (hm : m ≤ M.H) (τ : FullHist O A (m + 1)) :
    |M.valueFun A2 θ π m τ| ≤ A2.γ * (M.H : ℝ) := by
  by_cases hlt : m < M.H
  · rw [M.lemma_911118 A2 θ π hlt τ]
    have hint_Z := (A2.integrable_Z_left θ (m + 1) τ.lastObs).abs
    have hm_f : Measurable (fun s : S ↦
        M.stateQFun θ π m τ.preAction s * A2.Z θ (m + 1) s τ.lastObs) :=
      ((M.measurable_stateQFun θ π m).comp (measurable_const.prodMk measurable_id)).mul
        ((A2.measurable_Z θ (m + 1)).comp (measurable_id.prodMk measurable_const))
    have hint_f : Integrable (fun s : S ↦
        M.stateQFun θ π m τ.preAction s * A2.Z θ (m + 1) s τ.lastObs) M.μS :=
      (hint_Z.const_mul (M.H : ℝ)).mono' hm_f.aestronglyMeasurable (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.stateQFun_nonneg ..)]
        exact mul_le_mul_of_nonneg_right (M.stateQFun_le_H θ π m τ.preAction s) (abs_nonneg _))
    calc |∫ s, M.stateQFun θ π m τ.preAction s * A2.Z θ (m + 1) s τ.lastObs ∂M.μS|
        ≤ ∫ s, (M.H : ℝ) * |A2.Z θ (m + 1) s τ.lastObs| ∂M.μS :=
          abs_integral_le_integral_abs.trans (integral_mono hint_f.abs (hint_Z.const_mul (M.H : ℝ))
            fun s ↦ by
              rw [abs_mul, abs_of_nonneg (M.stateQFun_nonneg ..)]
              exact mul_le_mul_of_nonneg_right (M.stateQFun_le_H θ π m τ.preAction s)
                (abs_nonneg _))
      _ = (M.H : ℝ) * ∫ s, |A2.Z θ (m + 1) s τ.lastObs| ∂M.μS := integral_const_mul _ _
      _ ≤ A2.γ * (M.H : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (A2.l1_Z_le θ (m + 1) τ.lastObs) (Nat.cast_nonneg M.H)
  · obtain rfl : m = M.H := by omega
    rw [M.valueFun_H, abs_of_nonneg (fullHistTotalReward_nonneg M.reward_nonneg M.H τ)]
    calc fullHistTotalReward M.reward M.H τ
        ≤ (M.H : ℝ) := fullHistTotalReward_le M.reward_le_one M.H τ
      _ = 1 * (M.H : ℝ) := (one_mul _).symm
      _ ≤ A2.γ * (M.H : ℝ) := mul_le_mul_of_nonneg_right (M.one_le_gamma A2) (Nat.cast_nonneg M.H)

/-! ### Conditional Density and Expectations Given `(s_{h-1}, σ_{h-1})` (`Lemma \ref{blemma-g}`) -/

/-- One-step observation density conditioned on the previous state and action:
$p_\theta(\mathbf{o}_{m+1} = o \mid \mathbf{s}_m = s, \mathbf{a}_m = a)$. -/
def obsGivenPrevState (θ : Θ) (m : ℕ) (a : A) (s : S) (o : O) : ℝ :=
  ∫ s', M.transDensity θ m s' s a * M.emitDensity θ (m + 1) o s' ∂M.μS

@[simp] lemma obsGivenPrevState_apply (θ : Θ) (m : ℕ) (a : A) (s : S) (o : O) :
    M.obsGivenPrevState θ m a s o =
      ∫ s', M.transDensity θ m s' s a * M.emitDensity θ (m + 1) o s' ∂M.μS := by rfl

lemma obsGivenPrevState_nonneg (θ : Θ) (m : ℕ) (a : A) (s : S) (o : O) :
    0 ≤ M.obsGivenPrevState θ m a s o :=
  integral_nonneg fun s' ↦ mul_nonneg (M.trans_nonneg θ m s' s a) (M.emit_nonneg θ (m + 1) o s')

lemma measurable_obsGivenPrevState (θ : Θ) (m : ℕ) (a : A) :
    Measurable (fun p : S × O ↦ M.obsGivenPrevState θ m a p.1 p.2) :=
  (((M.measurable_trans θ m a).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    |>.mul ((M.measurable_emit θ (m + 1)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    |>.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_trans_mul_emit (θ : Θ) (m : ℕ) (a : A) (s : S) :
    Integrable (fun p : S × O ↦ M.transDensity θ m p.1 s a * M.emitDensity θ (m + 1) p.2 p.1)
      (M.μS.prod M.μO) := by
  have hm : Measurable (fun p : S × O ↦
      M.transDensity θ m p.1 s a * M.emitDensity θ (m + 1) p.2 p.1) :=
    ((M.measurable_trans θ m a).comp (measurable_fst.prodMk measurable_const)).mul
      ((M.measurable_emit θ (m + 1)).comp (measurable_snd.prodMk measurable_fst))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s' ↦ by
    dsimp only; exact (integrable_of_integral_eq_one (M.emit_integral θ (m + 1) s')).const_mul _,
    ?_⟩
  rw [show (fun s' : S ↦ ∫ o : O, ‖M.transDensity θ m s' s a * M.emitDensity θ (m + 1) o s'‖
        ∂M.μO) = fun s' ↦ M.transDensity θ m s' s a from funext fun s' ↦ by
    simp_rw [norm_mul, Real.norm_of_nonneg (M.trans_nonneg θ m s' s a),
      Real.norm_of_nonneg (M.emit_nonneg θ (m + 1) _ s')]
    rw [integral_const_mul, M.emit_integral, mul_one]]
  exact integrable_of_integral_eq_one (M.trans_integral θ m s a)

lemma integrable_obsGivenPrevState (θ : Θ) (m : ℕ) (a : A) (s : S) :
    Integrable (M.obsGivenPrevState θ m a s) M.μO :=
  (M.integrable_trans_mul_emit θ m a s).integral_prod_right

lemma integral_obsGivenPrevState (θ : Θ) (m : ℕ) (a : A) (s : S) :
    ∫ o : O, M.obsGivenPrevState θ m a s o ∂M.μO = 1 := by
  simp_rw [M.obsGivenPrevState_apply]
  rw [← integral_integral_swap (M.integrable_trans_mul_emit θ m a s)]
  simp_rw [integral_const_mul, M.emit_integral, mul_one]; exact M.trans_integral θ m s a

lemma lintegral_obsGivenPrevState (θ : Θ) (m : ℕ) (a : A) (s : S) :
    ∫⁻ o : O, ENNReal.ofReal (M.obsGivenPrevState θ m a s o) ∂M.μO = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (M.integrable_obsGivenPrevState θ m a s)
    (ae_of_all _ (M.obsGivenPrevState_nonneg θ m a s)), M.integral_obsGivenPrevState,
    ENNReal.ofReal_one]

/-- Full state-and-observation conditional expectation of $f(\overline{\boldsymbol{\tau}}_{h+1})$
given $(\mathbf{s}_{h-1} = s, \sigma_{h-1} = \sigma)$ (`appendix.tex:1540-1544`, $h = m' + 2$). -/
def condExpFullGivenStateSigma (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) : ℝ :=
  ∫ s', (∫ o₁, ∫ o₂,
    f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction
        (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)) o₂) *
      M.twoStepObsDensity θ (m' + 2) (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)
        s' o₁ o₂ ∂M.μO ∂M.μO) *
    M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) ∂M.μS

@[simp] lemma condExpFullGivenStateSigma_apply (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) :
    M.condExpFullGivenStateSigma θ π m' s σ f =
      ∫ s', (∫ o₁, ∫ o₂,
        f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction
            (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)) o₂) *
          M.twoStepObsDensity θ (m' + 2) (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)
            s' o₁ o₂ ∂M.μO ∂M.μO) *
        M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) ∂M.μS := by rfl

/-- Conditional expectation of the finite-memory Bellman operator
$\mathbb{E}_\theta[(\mathbb{B}^{\theta, \pi}_h f)(\overline{\boldsymbol{\tau}}_h) \mid
\mathbf{s}_{h-1} = s, \sigma_{h-1} = \sigma]$ (`appendix.tex:1518`, $h = m' + 2$). -/
def condExpFiniteBellmanGivenStateSigma {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) : ℝ :=
  ∫ o, M.finiteBellmanOp A2 θ π (m' + 1) f (fullHistSnoc σ o) *
    M.obsGivenPrevState θ (m' + 1) (σ.acts (Fin.last m')) s o ∂M.μO

@[simp] lemma condExpFiniteBellmanGivenStateSigma_apply {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) :
    M.condExpFiniteBellmanGivenStateSigma A2 θ π m' s σ f =
      ∫ o, M.finiteBellmanOp A2 θ π (m' + 1) f (fullHistSnoc σ o) *
        M.obsGivenPrevState θ (m' + 1) (σ.acts (Fin.last m')) s o ∂M.μO := by rfl

/-- Next-step conditional expectation
$\mathbb{E}_{\theta, \pi}[f(\overline{\boldsymbol{\tau}}_{h+1}) \mid \mathbf{s}_{h-1} = s,
\sigma_{h-1} = \sigma]$ (`appendix.tex:1554-1558`, $h = m' + 2$), marginalized over $s_h$. -/
def condExpNextGivenStateSigma (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) : ℝ :=
  ∫ o₁, ∫ o₂,
    f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction
        (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)) o₂) *
      (∫ s', M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
        M.twoStepObsDensity θ (m' + 2) (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)
          s' o₁ o₂ ∂M.μS) ∂M.μO ∂M.μO

@[simp] lemma condExpNextGivenStateSigma_apply (θ : Θ) (π : DetPolicy O A) (m' : ℕ)
    (s : S) (σ : PreActionHist O A (m' + 1)) (f : FullHist O A (m' + 3) → ℝ) :
    M.condExpNextGivenStateSigma θ π m' s σ f =
      ∫ o₁, ∫ o₂,
        f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction
            (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)) o₂) *
          (∫ s', M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist)
              s' o₁ o₂ ∂M.μS) ∂M.μO ∂M.μO := by rfl

private lemma integrable_condExp_joint [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) (s : S) (σ : PreActionHist O A (m' + 1))
    {f : FullHist O A (m' + 3) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    Integrable (fun w : (O × O) × S ↦
      f (fullHistSnoc ((fullHistSnoc σ w.1.1).snocAction
          (π.act (m' + 2) (fullHistSnoc σ w.1.1).toObsHist)) w.1.2) *
        (M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
          M.twoStepObsDensity θ (m' + 2) (π.act (m' + 2) (fullHistSnoc σ w.1.1).toObsHist)
            w.2 w.1.1 w.1.2)) ((M.μO.prod M.μO).prod M.μS) := by
  let aTilde : O → A := fun o₁ ↦ π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist
  have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
    (measurable_fullHistSnoc (m' + 1)).comp (measurable_const.prodMk measurable_id)
  have ha : Measurable aTilde :=
    (π.measurable_act (m' + 2)).comp ((measurable_toObsHist (m' + 2)).comp hsnoc)
  have hm_f : Measurable (fun w : (O × O) × S ↦
      f (fullHistSnoc ((fullHistSnoc σ w.1.1).snocAction (aTilde w.1.1)) w.1.2)) :=
    hf_meas.comp (measurable_snoc_step
      (hsnoc.comp (measurable_fst.comp measurable_fst))
      (ha.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst))
  have hm_t2s : Measurable (fun w : (O × O) × S ↦
      M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
        M.twoStepObsDensity θ (m' + 2) (aTilde w.1.1) w.2 w.1.1 w.1.2) :=
    ((M.measurable_trans θ (m' + 1) _).comp (measurable_snd.prodMk measurable_const)).mul
      (measurable_act_choice (ha.comp (measurable_fst.comp measurable_fst)) fun a ↦
        (M.measurable_twoStepObsDensity θ (m' + 2) a).comp (measurable_snd.prodMk measurable_fst))
  refine ⟨(hm_f.mul hm_t2s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hf_bdd (fullHistSnoc ((fullHistSnoc σ (σ.obs 0)).snocAction (σ.acts 0)) (σ.obs 0)))
  have hle : ∀ w : (O × O) × S,
      ‖f (fullHistSnoc ((fullHistSnoc σ w.1.1).snocAction (aTilde w.1.1)) w.1.2) *
        (M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
          M.twoStepObsDensity θ (m' + 2) (aTilde w.1.1) w.2 w.1.1 w.1.2)‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal (M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
        M.twoStepObsDensity θ (m' + 2) (aTilde w.1.1) w.2 w.1.1 w.1.2) := fun w ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (M.trans_nonneg ..) (M.twoStepObsDensity_nonneg ..))]
    exact mul_le_mul_of_nonneg_right (hf_bdd _)
      (mul_nonneg (M.trans_nonneg ..) (M.twoStepObsDensity_nonneg ..))
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    MeasureTheory.lintegral_prod_symm _ hm_t2s.ennreal_ofReal.aemeasurable]
  simp_rw [fun s' : S ↦ lintegral_ofReal_mul_eq_of_one
    (M.trans_nonneg θ (m' + 1) s' s (σ.acts (Fin.last m')))
    (M.lintegral_twoStepObsDensity_policy θ (m' + 2) ha s')]
  rw [M.lintegral_trans_eq_one, mul_one]; exact ENNReal.ofReal_lt_top

private lemma condExpFullGivenStateSigma_eq_next [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) (s : S) (σ : PreActionHist O A (m' + 1))
    {f : FullHist O A (m' + 3) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    M.condExpFullGivenStateSigma θ π m' s σ f = M.condExpNextGivenStateSigma θ π m' s σ f := by
  have hint := M.integrable_condExp_joint θ π m' s σ hf_meas hf_bdd
  let aTilde : O → A := fun o₁ ↦ π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist
  have hL : ∫ w : (O × O) × S,
        f (fullHistSnoc ((fullHistSnoc σ w.1.1).snocAction (aTilde w.1.1)) w.1.2) *
          (M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde w.1.1) w.2 w.1.1 w.1.2)
        ∂((M.μO.prod M.μO).prod M.μS) = M.condExpFullGivenStateSigma θ π m' s σ f := by
    rw [integral_prod_symm _ hint, M.condExpFullGivenStateSigma_apply]
    refine integral_congr_ae ?_
    filter_upwards [hint.prod_left_ae] with s' hs'
    have hrew : (fun r : O × O ↦
        f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          (M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2)) = fun r ↦
        (f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) *
          M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) := funext fun r ↦ by ring
    rw [hrew, integral_mul_const]
    by_cases ht0 : M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) = 0
    · rw [ht0, mul_zero, mul_zero]
    · have hs'_div : Integrable (fun r : O × O ↦
          f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
            M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) (M.μO.prod M.μO) :=
        ((hs'.congr (ae_of_all _ (congrFun hrew))).div_const _).congr
          (ae_of_all _ fun r ↦ mul_div_cancel_right₀ _ ht0)
      rw [integral_prod _ hs'_div]
  have hR : ∫ w : (O × O) × S,
        f (fullHistSnoc ((fullHistSnoc σ w.1.1).snocAction (aTilde w.1.1)) w.1.2) *
          (M.transDensity θ (m' + 1) w.2 s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde w.1.1) w.2 w.1.1 w.1.2)
        ∂((M.μO.prod M.μO).prod M.μS) = M.condExpNextGivenStateSigma θ π m' s σ f := by
    rw [integral_prod _ hint]
    have h_s' : ∀ r : O × O, ∫ s' : S,
        f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          (M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) ∂M.μS =
        f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          (∫ s' : S, M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2 ∂M.μS) := fun r ↦
      integral_const_mul _ _
    have hint_r := hint.integral_prod_left.congr (ae_of_all _ h_s')
    rw [show (fun r : O × O ↦ ∫ s' : S,
          f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
            (M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
              M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) ∂M.μS) =
        fun r ↦ f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          (∫ s' : S, M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) *
            M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2 ∂M.μS) from funext h_s',
      integral_prod _ hint_r, M.condExpNextGivenStateSigma_apply]
  exact hL.symm.trans hR

/-- State-conditioned variant of Operators Equivalence (`Lemma \ref{blemma-g}`,
`appendix.tex:1508-1561`): for $h = m' + 2 \le H$, conditioning on $(\mathbf{s}_{h-1} = s,
\sigma_{h-1} = \sigma)$, the finite-memory Bellman expectation equals the full state-observation
expectation and the next-step conditional expectation of $f(\overline{\boldsymbol{\tau}}_{h+1})$. -/
theorem lemma_blemma_g [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (π : DetPolicy O A) {m' : ℕ} (hm' : m' + 1 < M.H)
    (s : S) (σ : PreActionHist O A (m' + 1))
    {f : FullHist O A (m' + 3) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    M.condExpFiniteBellmanGivenStateSigma A2 θ π m' s σ f =
      M.condExpFullGivenStateSigma θ π m' s σ f ∧
    M.condExpFullGivenStateSigma θ π m' s σ f =
      M.condExpNextGivenStateSigma θ π m' s σ f := by
  have hfn := M.condExpFullGivenStateSigma_eq_next θ π m' s σ hf_meas hf_bdd
  have hmaster := M.finiteBellmanOp_integral_of_mem_span A2 θ π hm' σ
    (p := fun s' ↦ M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')))
    (fun s' ↦ M.trans_nonneg ..) (integrable_of_integral_eq_one (M.trans_integral ..))
    (M.transDensity_mem_span A1 (by omega) (by omega) θ s (σ.acts (Fin.last m'))) hf_meas hf_bdd
  have hem : M.emissionFun θ (m' + 2)
      (fun s' ↦ M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m'))) =
      M.obsGivenPrevState θ (m' + 1) (σ.acts (Fin.last m')) s := funext fun o ↦ by
    rw [M.emissionFun_apply, M.obsGivenPrevState_apply]; congr 1; ext s'; ring
  rw [hem] at hmaster
  have hbn : M.condExpFiniteBellmanGivenStateSigma A2 θ π m' s σ f =
      M.condExpNextGivenStateSigma θ π m' s σ f := by
    rw [M.condExpFiniteBellmanGivenStateSigma_apply, M.condExpNextGivenStateSigma_apply]
    exact hmaster
  exact ⟨hbn.trans hfn.symm, hfn⟩

/-- Sup-norm contraction of `condExpNextGivenStateSigma`: any bounded measurable function
$|f| \le B$ has conditional expectation bounded in absolute value by $B$. -/
lemma abs_condExpNextGivenStateSigma_le [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) (s : S) (σ : PreActionHist O A (m' + 1))
    {f : FullHist O A (m' + 3) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ τ, |f τ| ≤ B) :
    |M.condExpNextGivenStateSigma θ π m' s σ f| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hf_bdd (fullHistSnoc ((fullHistSnoc σ (σ.obs 0)).snocAction (σ.acts 0)) (σ.obs 0)))
  rw [← M.condExpFullGivenStateSigma_eq_next θ π m' s σ hf_meas hf_bdd,
    M.condExpFullGivenStateSigma_apply]
  let aTilde : O → A := fun o₁ ↦ π.act (m' + 2) (fullHistSnoc σ o₁).toObsHist
  have hsnoc : Measurable (fun o₁ : O ↦ fullHistSnoc σ o₁) :=
    (measurable_fullHistSnoc (m' + 1)).comp (measurable_const.prodMk measurable_id)
  have ha : Measurable aTilde :=
    (π.measurable_act (m' + 2)).comp ((measurable_toObsHist (m' + 2)).comp hsnoc)
  have hm_f : Measurable (fun r : O × O ↦
      f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2)) :=
    hf_meas.comp (measurable_snoc_step (hsnoc.comp measurable_fst) (ha.comp measurable_fst)
      measurable_snd)
  have hinner_le : ∀ s' : S,
      |∫ o₁, ∫ o₂, f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction (aTilde o₁)) o₂) *
          M.twoStepObsDensity θ (m' + 2) (aTilde o₁) s' o₁ o₂ ∂M.μO ∂M.μO| ≤ B := fun s' ↦ by
    have hm_2s : Measurable (fun r : O × O ↦
        M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) :=
      measurable_act_choice (ha.comp measurable_fst) fun a ↦
        (M.measurable_twoStepObsDensity θ (m' + 2) a).comp (measurable_const.prodMk measurable_id)
    have h2s_int : Integrable (fun r : O × O ↦
        M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) (M.μO.prod M.μO) :=
      integrable_of_lintegral_lt_top hm_2s.aestronglyMeasurable
        (fun r ↦ M.twoStepObsDensity_nonneg ..)
        (by rw [M.lintegral_twoStepObsDensity_policy θ (m' + 2) ha s']; exact ENNReal.one_lt_top)
    have h2s_one : ∫ r : O × O, M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2
        ∂(M.μO.prod M.μO) = 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal h2s_int
        (ae_of_all _ fun r ↦ M.twoStepObsDensity_nonneg ..)
      rw [M.lintegral_twoStepObsDensity_policy θ (m' + 2) ha s', ← ENNReal.ofReal_one] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun r ↦ M.twoStepObsDensity_nonneg ..) zero_le_one).mp hof
    have hprod_int : Integrable (fun r : O × O ↦
        f (fullHistSnoc ((fullHistSnoc σ r.1).snocAction (aTilde r.1)) r.2) *
          M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2) (M.μO.prod M.μO) :=
      (h2s_int.const_mul B).mono' (hm_f.mul hm_2s).aestronglyMeasurable (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg ..)]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (M.twoStepObsDensity_nonneg ..))
    rw [← integral_prod _ hprod_int]
    calc _ ≤ ∫ r : O × O, B * M.twoStepObsDensity θ (m' + 2) (aTilde r.1) s' r.1 r.2
            ∂(M.μO.prod M.μO) :=
          abs_integral_le_integral_abs.trans (integral_mono hprod_int.abs (h2s_int.const_mul B)
            fun r ↦ by
              rw [abs_mul, abs_of_nonneg (M.twoStepObsDensity_nonneg ..)]
              exact mul_le_mul_of_nonneg_right (hf_bdd _) (M.twoStepObsDensity_nonneg ..))
      _ = B := by rw [integral_const_mul, h2s_one, mul_one]
  have ht_int := integrable_of_integral_eq_one
    (M.trans_integral θ (m' + 1) s (σ.acts (Fin.last m')))
  calc _ ≤ ∫ s', |(∫ o₁, ∫ o₂, f (fullHistSnoc ((fullHistSnoc σ o₁).snocAction (aTilde o₁)) o₂) *
            M.twoStepObsDensity θ (m' + 2) (aTilde o₁) s' o₁ o₂ ∂M.μO ∂M.μO) *
          M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m'))| ∂M.μS :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s', B * M.transDensity θ (m' + 1) s' s (σ.acts (Fin.last m')) ∂M.μS :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (ht_int.const_mul B)
          (ae_of_all _ fun s' ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (M.trans_nonneg ..)]
            exact mul_le_mul_of_nonneg_right (hinner_le s') (M.trans_nonneg ..))
    _ = B := by rw [integral_const_mul, M.trans_integral, mul_one]

end EpisodicPOMDP

end Papers.arxiv_2204_09787
