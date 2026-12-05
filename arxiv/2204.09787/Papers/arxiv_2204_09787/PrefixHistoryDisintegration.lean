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

import Papers.arxiv_2204_09787.EstEq
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trajectory-to-(State, Prefix History) Disintegration

This module formalizes the recursive unnormalized prefix joint density `prefixHistoryDensity`
$p_{\theta, \pi}(\sigma_{m'+1}, \mathbf{s}_{m'+1} = s)$ and proves the trajectory-to-(state,
prefix-history) disintegration identity (`traj_state_sigma_disintegration`) for episodic POMDPs
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.sigmaRefMeasure`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.prefixHistoryDensity`: reference product measure on
  `PreActionHist O A m` and recursive unnormalized joint density
  $p_{\theta, \pi}(\sigma_{m'+1}, s)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.prefixHistoryDensity_nonneg`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.measurable_prefixHistoryDensity`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.prefixHistoryDensity_marginal_eq`: nonnegativity,
  measurability, and marginalization $\int_{\sigma} p_{\theta, \pi}(\sigma, s)\,d\sigma =
  p_{\theta, \pi}(\mathbf{s}_{m'+1} = s)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.traj_state_sigma_disintegration`: disintegration of
  `M.trajMeasure θ π (m' + 1)` into $(\mathbf{s}_{m'+1}, \sigma_{m'+1})$.

## Source correspondence

* `body.tex` §4.2 (`\eqref{edef}`) and `appendix.tex` §G.1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

open scoped EpisodicPOMDP

namespace EpisodicPOMDP

section PrefixHistoryDisintegration

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- Reference $\sigma$-finite product measure on `PreActionHist O A m`. -/
def sigmaRefMeasure (μO : Measure O) (m : ℕ) : Measure (PreActionHist O A m) :=
  ((Measure.pi fun _ : Fin m ↦ μO).prod
    (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A))).map
    (preActionHistEquivProd m).symm

lemma sigmaRefMeasure_def (μO : Measure O) (m : ℕ) :
    sigmaRefMeasure (A := A) μO m =
      ((Measure.pi fun _ : Fin m ↦ μO).prod
        (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A))).map
        (preActionHistEquivProd m).symm := by rfl

scoped instance instSigmaFiniteSigmaRefMeasure [Countable A] [MeasurableSingletonClass A]
    (μO : Measure O) [SigmaFinite μO] (m : ℕ) :
    SigmaFinite (sigmaRefMeasure (A := A) μO m) :=
  (preActionHistEquivProd m).symm.measurableEmbedding.sigmaFinite_map

/-- Unnormalized prefix history density $p_{\theta, \pi}(\sigma_{m'+1}, \mathbf{s}_{m'+1} = s)$
(`m' = 0` corresponds to step `h = m' + 2 =
  2`, i.e., conditioning on $(\mathbf{s}_1, \sigma_1)$). -/
def prefixHistoryDensity (θ : Θ) (π : DetPolicy O A) :
    ∀ m' : ℕ, S → PreActionHist O A (m' + 1) → ℝ
  | 0, s, σ => by
      classical
      exact M.initDensity s * M.emitDensity θ 1 (σ.obs 0) s *
        (if π.act 1 (fun _ ↦ σ.obs 0) = σ.acts 0 then (1 : ℝ) else 0)
  | m' + 1, s, σ => by
      classical
      exact
        let σPrev : PreActionHist O A (m' + 1) :=
          ⟨Fin.init σ.obs, fun i ↦ σ.acts i.castSucc⟩
        let oNew : O := σ.obs (Fin.last (m' + 1))
        let aNew : A := σ.acts (Fin.last (m' + 1))
        (∫ sPrev, prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) ∂M.μS) *
          M.emitDensity θ (m' + 2) oNew s *
          (if π.act (m' + 2) σ.obs = aNew then (1 : ℝ) else 0)

lemma prefixHistoryDensity_nonneg (θ : Θ) (π : DetPolicy O A) :
    ∀ (m' : ℕ) (s : S) (σ : PreActionHist O A (m' + 1)),
      0 ≤ M.prefixHistoryDensity θ π m' s σ
  | 0, s, σ => by
      classical
      dsimp [prefixHistoryDensity]
      split_ifs
      · rw [mul_one]; exact mul_nonneg (M.init_nonneg s) (M.emit_nonneg θ 1 (σ.obs 0) s)
      · simp
  | m' + 1, s, σ => by
      classical
      dsimp [prefixHistoryDensity]
      split_ifs
      · rw [mul_one]
        exact mul_nonneg (integral_nonneg fun sPrev ↦ mul_nonneg
          (prefixHistoryDensity_nonneg θ π m' sPrev _) (M.trans_nonneg ..)) (M.emit_nonneg ..)
      · simp

lemma measurable_prefixHistoryDensity [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) :
    ∀ m' : ℕ, Measurable (fun p : S × PreActionHist O A (m' + 1) ↦
      M.prefixHistoryDensity θ π m' p.1 p.2)
  | 0 => by
      classical
      have hm_obs0 : Measurable (fun p : S × PreActionHist O A 1 ↦ p.2.obs 0) :=
        (measurable_pi_apply 0).comp
          ((Papers.arxiv_2204_09787.measurable_preActionHist_obs 1).comp measurable_snd)
      have hm_act0 : Measurable (fun p : S × PreActionHist O A 1 ↦ p.2.acts 0) :=
        (measurable_pi_apply 0).comp
          ((Papers.arxiv_2204_09787.measurable_preActionHist_acts 1).comp measurable_snd)
      have hm_pi : Measurable (fun p : S × PreActionHist O A 1 ↦
          π.act 1 (fun _ ↦ p.2.obs 0)) :=
        (π.measurable_act 1).comp (Measurable.of_eval fun _ ↦ hm_obs0)
      have hpred : MeasurableSet {p : S × PreActionHist O A 1 |
          π.act 1 (fun _ ↦ p.2.obs 0) = p.2.acts 0} :=
        measurableSet_eq_fun hm_pi hm_act0
      have heq : (fun p : S × PreActionHist O A 1 ↦ M.prefixHistoryDensity θ π 0 p.1 p.2) =
          fun p ↦ M.initDensity p.1 * M.emitDensity θ 1 (p.2.obs 0) p.1 *
            (if π.act 1 (fun _ ↦ p.2.obs 0) = p.2.acts 0 then (1 : ℝ) else 0) := by
        ext p; simp [prefixHistoryDensity]
      rw [heq]
      exact ((M.measurable_init.comp measurable_fst).mul
        ((M.measurable_emit θ 1).comp (hm_obs0.prodMk measurable_fst))).mul
        (Measurable.ite hpred measurable_const measurable_const)
  | m' + 1 => by
      classical
      have ih := measurable_prefixHistoryDensity θ π m'
      have hm_obs : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦ p.2.obs) :=
        (Papers.arxiv_2204_09787.measurable_preActionHist_obs (m' + 2)).comp measurable_snd
      have hm_acts : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦ p.2.acts) :=
        (Papers.arxiv_2204_09787.measurable_preActionHist_acts (m' + 2)).comp measurable_snd
      let fPrev : S × PreActionHist O A (m' + 2) → PreActionHist O A (m' + 1) :=
        fun p ↦ ⟨Fin.init p.2.obs, fun i ↦ p.2.acts i.castSucc⟩
      have hm_σPrev : Measurable fPrev := by
        have hobs_p : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦ (fPrev p).obs) :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp hm_obs
        have hacts_p : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦ (fPrev p).acts) :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp hm_acts
        have heq : fPrev = fun p ↦ (preActionHistEquivProd (m' + 1)).symm
            ((fPrev p).obs, (fPrev p).acts) := funext fun _ ↦ rfl
        rw [heq]
        exact (preActionHistEquivProd (O := O) (A := A) (m' + 1)).symm.measurable.comp
          (hobs_p.prodMk hacts_p)
      have hm_aPrev : Measurable (fun q : (S × PreActionHist O A (m' + 2)) × S ↦
          (fPrev q.1).acts (Fin.last m')) :=
        (measurable_pi_apply (Fin.last m').castSucc).comp (hm_acts.comp measurable_fst)
      have hm_ker : Measurable (fun q : (S × PreActionHist O A (m' + 2)) × S ↦
          M.prefixHistoryDensity θ π m' q.2 (fPrev q.1) *
          M.transDensity θ (m' + 1) q.1.1 q.2 ((fPrev q.1).acts (Fin.last m'))) :=
        (ih.comp (measurable_snd.prodMk (hm_σPrev.comp measurable_fst))).mul
          (Papers.arxiv_2204_09787.measurable_act_choice hm_aPrev fun a ↦
            (M.measurable_trans θ (m' + 1) a).comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have hm_oNew : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦
          p.2.obs (Fin.last (m' + 1))) :=
        (measurable_pi_apply (Fin.last (m' + 1))).comp hm_obs
      have hm_aNew : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦
          p.2.acts (Fin.last (m' + 1))) :=
        (measurable_pi_apply (Fin.last (m' + 1))).comp hm_acts
      have hm_pi : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦
          π.act (m' + 2) p.2.obs) :=
        (π.measurable_act (m' + 2)).comp hm_obs
      have hpred : MeasurableSet {p : S × PreActionHist O A (m' + 2) |
          π.act (m' + 2) p.2.obs = p.2.acts (Fin.last (m' + 1))} :=
        measurableSet_eq_fun hm_pi hm_aNew
      have heq : (fun p : S × PreActionHist O A (m' + 2) ↦
          M.prefixHistoryDensity θ π (m' + 1) p.1 p.2) =
          fun p ↦ (∫ sPrev, M.prefixHistoryDensity θ π m' sPrev (fPrev p) *
            M.transDensity θ (m' + 1) p.1 sPrev ((fPrev p).acts (Fin.last m')) ∂M.μS) *
            M.emitDensity θ (m' + 2) (p.2.obs (Fin.last (m' + 1))) p.1 *
            (if π.act (m' + 2) p.2.obs = p.2.acts (Fin.last (m' + 1)) then (1 : ℝ) else 0) := by
        ext p; simp [prefixHistoryDensity, fPrev]
      rw [heq]
      exact ((hm_ker.stronglyMeasurable.integral_prod_right'.measurable).mul
        ((M.measurable_emit θ (m' + 2)).comp (hm_oNew.prodMk measurable_fst))).mul
        (Measurable.ite hpred measurable_const measurable_const)

private lemma measurable_traj_toPreActionHist
    (π : DetPolicy O A) (m : ℕ) :
    Measurable (fun ω : Traj S O (m + 1) ↦
      (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m + 1) ω.toObsHist)) := by
  let g : Traj S O (m + 1) → PreActionHist O A (m + 1) := fun ω ↦
    (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m + 1) ω.toObsHist)
  have hobs : Measurable (fun ω : Traj S O (m + 1) ↦ (g ω).obs) := by
    simpa [g, FullHist.snocAction_obs, Traj.toFullHist_obs] using measurable_traj_toObsHist (m + 1)
  have hacts : Measurable (fun ω : Traj S O (m + 1) ↦ (g ω).acts) := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [g, FullHist.snocAction_acts, Fin.snoc_last]
      exact (π.measurable_act (m + 1)).comp (measurable_traj_toObsHist (m + 1))
    · simp only [g, FullHist.snocAction_acts, Fin.snoc_castSucc]
      exact (measurable_pi_apply _).comp
        ((measurable_fullHist_acts (m + 1)).comp
          (measurable_traj_toFullHist π (fun _ ↦ none) (m + 1)))
  have heq : g = fun ω ↦ (preActionHistEquivProd (m + 1)).symm ((g ω).obs, (g ω).acts) :=
    funext fun _ ↦ rfl
  change Measurable g
  rw [heq]
  exact (preActionHistEquivProd (O := O) (A := A) (m + 1)).symm.measurable.comp
    (hobs.prodMk hacts)

private lemma mp_traj_snoc_local (m : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ S × O) (Fin.last (m + 1))).symm
      ((M.μS.prod M.μO).prod (trajRefMeasure M.μS M.μO (m + 1)))
      (trajRefMeasure M.μS M.μO (m + 2)) := by
  rw [trajRefMeasure_def, trajRefMeasure_def]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ M.μS.prod M.μO)
    (Fin.last (m + 1))).symm

private lemma lintegral_sigmaRefMeasure_snoc [Finite A] [MeasurableSingletonClass A]
    (m : ℕ) {f : PreActionHist O A (m + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ : PreActionHist O A (m + 1), f σ ∂(sigmaRefMeasure (A := A) M.μO (m + 1)) =
      let _ := Fintype.ofFinite A
      ∫⁻ σPrev : PreActionHist O A m, ∫⁻ oNew : O, ∑ aNew : A,
        f ⟨Fin.snoc σPrev.obs oNew, Fin.snoc σPrev.acts aNew⟩
      ∂M.μO ∂(sigmaRefMeasure (A := A) M.μO m) := by
  classical
  let _ := Fintype.ofFinite A
  let eSig1 := preActionHistEquivProd (O := O) (A := A) (m + 1)
  let eSig0 := preActionHistEquivProd (O := O) (A := A) m
  have hmp1 : MeasurePreserving eSig1.symm
      ((Measure.pi fun _ : Fin (m + 1) ↦ M.μO).prod
        (Measure.pi fun _ : Fin (m + 1) ↦ (Measure.count : Measure A)))
      (sigmaRefMeasure (A := A) M.μO (m + 1)) := by
    rw [sigmaRefMeasure_def]; exact ⟨eSig1.symm.measurable, rfl⟩
  have hmp0 : MeasurePreserving eSig0.symm
      ((Measure.pi fun _ : Fin m ↦ M.μO).prod
        (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A)))
      (sigmaRefMeasure (A := A) M.μO m) := by
    rw [sigmaRefMeasure_def]; exact ⟨eSig0.symm.measurable, rfl⟩
  let eO := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ O) (Fin.last m)).symm
  let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ A) (Fin.last m)).symm
  have hmpO : MeasurePreserving eO (M.μO.prod (Measure.pi fun _ : Fin m ↦ M.μO))
      (Measure.pi fun _ : Fin (m + 1) ↦ M.μO) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ M.μO) (Fin.last m)).symm
  have hmpA : MeasurePreserving eA
      ((Measure.count : Measure A).prod (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A)))
      (Measure.pi fun _ : Fin (m + 1) ↦ (Measure.count : Measure A)) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (Measure.count : Measure A)) (Fin.last m)).symm
  have heO_eq : ∀ o obs, eO (o, obs) = Fin.snoc obs o := fun o obs ↦ by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [eO, MeasurableEquiv.piFinSuccAbove]
  have heA_eq : ∀ a acts, eA (a, acts) = Fin.snoc acts a := fun a acts ↦ by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [eA, MeasurableEquiv.piFinSuccAbove]
  have hf1 : Measurable (fun p : (Fin (m + 1) → O) × (Fin (m + 1) → A) ↦ f (eSig1.symm p)) :=
    hf.comp eSig1.symm.measurable
  rw [← hmp1.lintegral_comp hf]
  have h1' : (∫⁻ a : (Fin (m + 1) → O) × (Fin (m + 1) → A), f (eSig1.symm a)
        ∂((Measure.pi fun _ : Fin (m + 1) ↦ M.μO).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ (Measure.count : Measure A)))) =
      ∫⁻ q : (O × (Fin m → O)) × (A × (Fin m → A)),
        f (eSig1.symm (eO q.1, eA q.2))
        ∂((M.μO.prod (Measure.pi fun _ : Fin m ↦ M.μO)).prod
          ((Measure.count : Measure A).prod
            (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A)))) :=
    (hmpO.prod hmpA).lintegral_comp hf1 |>.symm
  rw [h1']
  let G : (O × (Fin m → O)) × (A × (Fin m → A)) → ℝ≥0∞ := fun q ↦
    f ⟨Fin.snoc q.1.2 q.1.1, Fin.snoc q.2.2 q.2.1⟩
  have hG_eq : (fun q : (O × (Fin m → O)) × (A × (Fin m → A)) ↦
      f (eSig1.symm (eO q.1, eA q.2))) = G := by
    ext q; rw [heO_eq, heA_eq]; rfl
  have hm_G : Measurable G := by
    rw [← hG_eq]; exact hf1.comp (hmpO.measurable.prodMap hmpA.measurable)
  rw [hG_eq]
  let eRearr : ((O × (Fin m → O)) × (A × (Fin m → A))) ≃ᵐ
      (((Fin m → O) × (Fin m → A)) × (O × A)) :=
    { toFun := fun q ↦ ((q.1.2, q.2.2), (q.1.1, q.2.1))
      invFun := fun r ↦ ((r.2.1, r.1.1), (r.2.2, r.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      measurable_invFun := ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)) }
  have hmp_rearr : MeasurePreserving eRearr
      ((M.μO.prod (Measure.pi fun _ : Fin m ↦ M.μO)).prod
        ((Measure.count : Measure A).prod (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A))))
      (((Measure.pi fun _ : Fin m ↦ M.μO).prod
        (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A))).prod
        (M.μO.prod (Measure.count : Measure A))) := by
    let μ₁ := M.μO
    let μ₂ : Measure (Fin m → O) := Measure.pi fun _ : Fin m ↦ M.μO
    let μ₃ : Measure A := Measure.count
    let μ₄ : Measure (Fin m → A) := Measure.pi fun _ : Fin m ↦ Measure.count
    have hA := MeasureTheory.measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
    have hB := (MeasurePreserving.id μ₁).prod
      (MeasureTheory.measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
    have hC := (MeasurePreserving.id μ₁).prod
      ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄))
    have hD := (MeasurePreserving.id μ₁).prod
      (MeasureTheory.measurePreserving_prodAssoc μ₃ μ₂ μ₄)
    have hE := (MeasureTheory.measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
    have hF := Measure.measurePreserving_swap (μ := μ₁.prod μ₃) (ν := μ₂.prod μ₄)
    exact hF.comp (hE.comp (hD.comp (hC.comp (hB.comp hA))))
  have hm_Ge : Measurable (fun r : ((Fin m → O) × (Fin m → A)) × (O × A) ↦ G (eRearr.symm r)) :=
    hm_G.comp eRearr.symm.measurable
  have hrearr_eq : ∫⁻ q : (O × (Fin m → O)) × (A × (Fin m → A)), G q
        ∂((M.μO.prod (Measure.pi fun _ : Fin m ↦ M.μO)).prod
          ((Measure.count : Measure A).prod
            (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A)))) =
      ∫⁻ r : ((Fin m → O) × (Fin m → A)) × (O × A), G (eRearr.symm r)
        ∂(((Measure.pi fun _ : Fin m ↦ M.μO).prod
          (Measure.pi fun _ : Fin m ↦ (Measure.count : Measure A))).prod
          (M.μO.prod (Measure.count : Measure A))) := by
    have h := hmp_rearr.lintegral_comp hm_Ge
    simpa only [eRearr.symm_apply_apply] using h
  rw [hrearr_eq, MeasureTheory.lintegral_prod _ hm_Ge.aemeasurable]
  have hm_outer : Measurable (fun p : (Fin m → O) × (Fin m → A) ↦ ∫⁻ oa : O × A,
      G (eRearr.symm (p, oa)) ∂(M.μO.prod (Measure.count : Measure A))) :=
    hm_Ge.lintegral_prod_right'
  have hm_outer_sig : Measurable (fun σPrev : PreActionHist O A m ↦ ∫⁻ oa : O × A,
      G (eRearr.symm (eSig0 σPrev, oa)) ∂(M.μO.prod (Measure.count : Measure A))) :=
    hm_outer.comp eSig0.measurable
  have heq0 : (fun p : (Fin m → O) × (Fin m → A) ↦ ∫⁻ oa : O × A,
        G (eRearr.symm (p, oa)) ∂(M.μO.prod (Measure.count : Measure A))) =
      fun p ↦ (fun σPrev : PreActionHist O A m ↦ ∫⁻ oa : O × A,
        G (eRearr.symm (eSig0 σPrev, oa)) ∂(M.μO.prod (Measure.count : Measure A)))
        (eSig0.symm p) := by
    ext p; simp [eSig0.apply_symm_apply]
  rw [heq0, hmp0.lintegral_comp hm_outer_sig]
  refine lintegral_congr fun σPrev ↦ ?_
  have hm_oa : Measurable (fun oa : O × A ↦
      f ⟨Fin.snoc σPrev.obs oa.1, Fin.snoc σPrev.acts oa.2⟩) :=
    hm_Ge.comp ((measurable_const (a := (σPrev.obs, σPrev.acts))).prodMk measurable_id)
  change ∫⁻ oa : O × A, f ⟨Fin.snoc σPrev.obs oa.1, Fin.snoc σPrev.acts oa.2⟩
      ∂(M.μO.prod (Measure.count : Measure A)) = _
  rw [MeasureTheory.lintegral_prod _ hm_oa.aemeasurable]
  refine lintegral_congr fun oNew ↦ ?_
  change ∫⁻ aNew : A, f ⟨Fin.snoc σPrev.obs oNew, Fin.snoc σPrev.acts aNew⟩
      ∂(Measure.count : Measure A) = _
  rw [lintegral_count]; exact tsum_fintype _

private lemma lintegral_stateMarginalDet_local [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) :
    ∀ n : ℕ, ∫⁻ s : S, ENNReal.ofReal (M.stateMarginalDet θ π n s) ∂M.μS = 1
  | 0 => by
    simp_rw [M.stateMarginalDet_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one M.init_integral)
      (ae_of_all _ M.init_nonneg), M.init_integral, ENNReal.ofReal_one]
  | 1 => by
    simp_rw [M.stateMarginalDet_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one M.init_integral)
      (ae_of_all _ M.init_nonneg), M.init_integral, ENNReal.ofReal_one]
  | m + 2 => by
    classical
    let _ := Fintype.ofFinite A
    let ν := trajRefMeasure M.μS M.μO (m + 1)
    let p : Traj S O (m + 1) → ℝ := M.trajJointDensity θ π
    have hp_eq : p = M.trajJointDensityDo θ π (fun _ ↦ none) :=
      funext (M.trajJointDensity_def θ π)
    have hp_nn : ∀ τs, 0 ≤ p τs := fun τs ↦ by
      rw [hp_eq]; exact M.trajJointDensityDo_nonneg θ π _ τs
    have hp_lint : ∫⁻ τs, ENNReal.ofReal (p τs) ∂ν = 1 := by
      rw [hp_eq]; exact M.lintegral_trajJointDensityDo θ π _ _
    have hm_p : Measurable p := by
      rw [hp_eq]; exact M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m + 1)
    have hm_ker : Measurable (fun q : S × Traj S O (m + 1) ↦ p q.2 *
        M.transDensity θ (m + 1) q.1 q.2.lastState (π.act (m + 1) q.2.toObsHist)) := by
      refine (hm_p.comp measurable_snd).mul ?_
      rw [show (fun q : S × Traj S O (m + 1) ↦ M.transDensity θ (m + 1) q.1 q.2.lastState
          (π.act (m + 1) q.2.toObsHist)) = fun q ↦ ∑ a : A,
          if π.act (m + 1) q.2.toObsHist = a then M.transDensity θ (m + 1) q.1 q.2.lastState a
          else 0 from funext fun _ ↦ by simp]
      exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
        (((π.measurable_act (m + 1)).comp (measurable_traj_toObsHist (m + 1))).comp measurable_snd
          (measurableSet_singleton a))
        ((M.measurable_trans θ (m + 1) a).comp
          (measurable_fst.prodMk ((measurable_traj_lastState m).comp measurable_snd)))
        measurable_const
    have hton_1 : ∫⁻ s' : S, ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
        M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν ∂M.μS = 1 := by
      rw [← MeasureTheory.lintegral_prod _ hm_ker.ennreal_ofReal.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_ker.ennreal_ofReal.aemeasurable]
      simp_rw [fun τs : Traj S O (m + 1) ↦
        lintegral_ofReal_mul_eq_of_one (hp_nn τs)
          (M.lintegral_trans_eq_one θ (m + 1) τs.lastState (π.act (m + 1) τs.toObsHist))]
      exact hp_lint
    have hae_lt : ∀ᵐ s' ∂M.μS, ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
        M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν < ∞ :=
      ae_lt_top hm_ker.ennreal_ofReal.lintegral_prod_right' (hton_1.symm ▸ ENNReal.one_ne_top)
    have hae_eq : (fun s' ↦ ENNReal.ofReal (M.stateMarginalDet θ π (m + 2) s')) =ᵐ[M.μS]
        fun s' ↦ ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν := by
      filter_upwards [hae_lt] with s' hs'
      rw [M.stateMarginalDet_succ_succ]
      have hnn : ∀ τs, 0 ≤ p τs * M.transDensity θ (m + 1) s' τs.lastState
          (π.act (m + 1) τs.toObsHist) :=
        fun τs ↦ mul_nonneg (hp_nn τs) (M.trans_nonneg θ (m + 1) s' _ _)
      have hm_s : Measurable (fun τs : Traj S O (m + 1) ↦ p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) :=
        hm_ker.comp (measurable_const.prodMk measurable_id)
      have hint_s : Integrable (fun τs : Traj S O (m + 1) ↦ p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ν :=
        ⟨hm_s.aestronglyMeasurable, by
          simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (hnn _)] using hs'⟩
      exact ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ hnn)
    rw [lintegral_congr_ae hae_eq, hton_1]

private lemma traj_state_sigma_lintegral [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) :
    ∀ (g : S × PreActionHist O A (m' + 1) → ℝ≥0∞), Measurable g →
      ∫⁻ ω : Traj S O (m' + 1),
        g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1)) =
      ∫⁻ s : S, ∫⁻ σ : PreActionHist O A (m' + 1),
        g (s, σ) * ENNReal.ofReal (M.prefixHistoryDensity θ π m' s σ)
        ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS := by
  classical
  let _ := Fintype.ofFinite A
  induction m' with
  | zero =>
    intro g hg
    have hm_σ : Measurable (fun ω : Traj S O 1 ↦
        (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act 1 ω.toObsHist)) :=
      measurable_traj_toPreActionHist π 0
    have hm_g : Measurable (fun ω : Traj S O 1 ↦
        g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act 1 ω.toObsHist))) :=
      hg.comp ((measurable_traj_lastState 0).prodMk hm_σ)
    rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
      (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) 1).ennreal_ofReal hm_g]
    let eT := MeasurableEquiv.funUnique (Fin 1) (S × O)
    let eSig := preActionHistEquivProd (O := O) (A := A) 1
    let eO := MeasurableEquiv.funUnique (Fin 1) O
    let eA := MeasurableEquiv.funUnique (Fin 1) A
    have hmpT : MeasurePreserving eT (trajRefMeasure M.μS M.μO 1) (M.μS.prod M.μO) := by
      rw [trajRefMeasure_def]; exact measurePreserving_funUnique (M.μS.prod M.μO) (Fin 1)
    have hmpSig : MeasurePreserving eSig.symm
        ((Measure.pi fun _ : Fin 1 ↦ M.μO).prod
          (Measure.pi fun _ : Fin 1 ↦ (Measure.count : Measure A)))
        (sigmaRefMeasure (A := A) M.μO 1) := by
      rw [sigmaRefMeasure_def]
      exact ⟨eSig.symm.measurable, rfl⟩
    have hmpOA : MeasurePreserving (Prod.map eO.symm eA.symm)
        (M.μO.prod (Measure.count : Measure A))
        ((Measure.pi fun _ : Fin 1 ↦ M.μO).prod
          (Measure.pi fun _ : Fin 1 ↦ (Measure.count : Measure A))) :=
      (measurePreserving_funUnique M.μO (Fin 1)).symm.prod
        (measurePreserving_funUnique (Measure.count : Measure A) (Fin 1)).symm
    let F : S × O → ℝ≥0∞ := fun p ↦
      g (p.1, ⟨fun _ ↦ p.2, fun _ ↦ π.act 1 (fun _ ↦ p.2)⟩) *
        ENNReal.ofReal (M.initDensity p.1 * M.emitDensity θ 1 p.2 p.1)
    have hm_σSO : Measurable (fun p : S × O ↦
        (⟨fun _ ↦ p.2, fun _ ↦ π.act 1 (fun _ ↦ p.2)⟩ : PreActionHist O A 1)) := by
      let h : S × O → PreActionHist O A 1 := fun p ↦ ⟨fun _ ↦ p.2, fun _ ↦ π.act 1 (fun _ ↦ p.2)⟩
      have heq : h = fun p ↦ eSig.symm (fun _ ↦ p.2, fun _ ↦ π.act 1 (fun _ ↦ p.2)) :=
        funext fun _ ↦ rfl
      change Measurable h
      rw [heq]
      exact eSig.symm.measurable.comp ((Measurable.of_eval fun _ ↦ measurable_snd).prodMk
        (Measurable.of_eval fun _ ↦ (π.measurable_act 1).comp
          (Measurable.of_eval fun _ ↦ measurable_snd)))
    have hm_F : Measurable F :=
      (hg.comp (measurable_fst.prodMk hm_σSO)).mul
        (((M.measurable_init.comp measurable_fst).mul
          ((M.measurable_emit θ 1).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal)
    have hL : (∫⁻ ω : Traj S O 1,
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
          g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
            (π.act 1 ω.toObsHist)) ∂(trajRefMeasure M.μS M.μO 1)) =
        ∫⁻ s : S, ∫⁻ o : O, F (s, o) ∂M.μO ∂M.μS := by
      have hT_eq : (∫⁻ ω : Traj S O 1,
            ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
            g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
              (π.act 1 ω.toObsHist)) ∂(trajRefMeasure M.μS M.μO 1)) =
          ∫⁻ p : S × O, F p ∂(M.μS.prod M.μO) := by
        rw [← hmpT.lintegral_comp hm_F]
        refine lintegral_congr fun ω ↦ ?_
        have hobs : ω.toObsHist = fun _ : Fin 1 ↦ (ω 0).2 := by
          ext i; fin_cases i; simp [Traj.toObsHist_apply]
        have hσ : (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act 1 ω.toObsHist) =
            ⟨fun _ ↦ (ω 0).2, fun _ ↦ π.act 1 (fun _ ↦ (ω 0).2)⟩ := by
          ext i
          · fin_cases i; simp [FullHist.snocAction_obs, Traj.toFullHist_obs, Traj.toObsHist_apply]
          · fin_cases i
            simp only [FullHist.snocAction_acts, hobs]
            exact congrArg (π.act 1) (funext fun j ↦ by fin_cases j; rfl)
        rw [hσ, show ω.lastState = (ω 0).1 from by rw [Traj.lastState_def]; rfl,
          M.trajJointDensityDo_one, mul_comm]; rfl
      rw [hT_eq, MeasureTheory.lintegral_prod _ hm_F.aemeasurable]
    have hm_RHS : Measurable (fun p : S × PreActionHist O A 1 ↦
        g p * ENNReal.ofReal (M.prefixHistoryDensity θ π 0 p.1 p.2)) :=
      hg.mul ((M.measurable_prefixHistoryDensity θ π 0).ennreal_ofReal)
    change (∫⁻ ω : Traj S O 1,
        ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) *
        g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act 1 ω.toObsHist)) ∂(trajRefMeasure M.μS M.μO 1)) = _
    rw [hL]
    refine lintegral_congr fun s ↦ ?_
    have hm_s : Measurable (fun σ : PreActionHist O A 1 ↦
        g (s, σ) * ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s σ)) :=
      hm_RHS.comp (measurable_const.prodMk measurable_id)
    have hm_oa : Measurable (fun oa : (Fin 1 → O) × (Fin 1 → A) ↦
        g (s, eSig.symm oa) * ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s (eSig.symm oa))) :=
      hm_s.comp eSig.symm.measurable
    have hm_comp : Measurable (fun oa : O × A ↦
        g (s, eSig.symm (Prod.map eO.symm eA.symm oa)) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s
            (eSig.symm (Prod.map eO.symm eA.symm oa)))) :=
      hm_oa.comp (eO.symm.measurable.prodMap eA.symm.measurable)
    have hSig_eq : ∫⁻ σ : PreActionHist O A 1,
          g (s, σ) * ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s σ)
          ∂(sigmaRefMeasure (A := A) M.μO 1) =
        ∫⁻ oa : O × A,
          g (s, eSig.symm (Prod.map eO.symm eA.symm oa)) *
            ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s
              (eSig.symm (Prod.map eO.symm eA.symm oa)))
          ∂(M.μO.prod (Measure.count : Measure A)) := by
      rw [← hmpSig.lintegral_comp hm_s, ← hmpOA.lintegral_comp hm_oa]
    rw [hSig_eq, MeasureTheory.lintegral_prod _ hm_comp.aemeasurable]
    refine lintegral_congr fun o ↦ ?_
    have hinner_eq : ∫⁻ y : A,
          g (s, eSig.symm (Prod.map eO.symm eA.symm (o, y))) *
            ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s
              (eSig.symm (Prod.map eO.symm eA.symm (o, y))))
          ∂(Measure.count : Measure A) =
        ∫⁻ a : A, g (s, ⟨fun _ ↦ o, fun _ ↦ a⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π 0 s ⟨fun _ ↦ o, fun _ ↦ a⟩)
          ∂(Measure.count : Measure A) := by
      refine lintegral_congr fun a ↦ ?_
      have harg : eSig.symm (Prod.map eO.symm eA.symm (o, a)) =
          (⟨fun _ ↦ o, fun _ ↦ a⟩ : PreActionHist O A 1) := by
        ext i <;> rfl
      rw [harg]
    rw [hinner_eq, lintegral_count, tsum_fintype, Finset.sum_eq_single (π.act 1 (fun _ ↦ o))]
    · simp [prefixHistoryDensity, F]
    · intro a _ hne; simp [prefixHistoryDensity, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ m' ih =>
    intro g hg
    have hm_σ : Measurable (fun ω : Traj S O (m' + 2) ↦
        (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 2) ω.toObsHist)) :=
      measurable_traj_toPreActionHist π (m' + 1)
    have hm_g : Measurable (fun ω : Traj S O (m' + 2) ↦
        g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 2) ω.toObsHist))) :=
      hg.comp ((measurable_traj_lastState (m' + 1)).prodMk hm_σ)
    rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
      (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m' + 2)).ennreal_ofReal hm_g]
    let eT : (S × O) × Traj S O (m' + 1) ≃ᵐ Traj S O (m' + 2) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ S × O) (Fin.last (m' + 1))).symm
    have heT_init : ∀ (p : S × O) (ω : Traj S O (m' + 1)), Traj.init (eT (p, ω)) = ω :=
      fun p ω ↦ by ext i <;> simp [Traj.init_apply, eT, MeasurableEquiv.piFinSuccAbove]
    have heT_last : ∀ (p : S × O) (ω : Traj S O (m' + 1)),
        (eT (p, ω)) (Fin.last (m' + 1)) = p := fun p ω ↦
      Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m' + 1)) p ω
    have heT_obs : ∀ (p : S × O) (ω : Traj S O (m' + 1)),
        (eT (p, ω)).toObsHist = Fin.snoc ω.toObsHist p.2 := fun p ω ↦ by
      ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [Traj.toObsHist_apply, heT_last]
      · simp only [Traj.toObsHist_apply, Fin.snoc_castSucc]
        have h1 : (eT (p, ω)) k.castSucc = (Traj.init (eT (p, ω))) k := by
          simp [Traj.init_apply]
        rw [h1, heT_init]
    have heT_σ : ∀ (p : S × O) (ω : Traj S O (m' + 1)),
        (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω))).snocAction
          (π.act (m' + 2) (eT (p, ω)).toObsHist) =
        let σPrev := (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)
        ⟨Fin.snoc σPrev.obs p.2,
          Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs p.2))⟩ := fun p ω ↦ by
      have hobs := heT_obs p ω
      ext i
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · have h := congrFun hobs (Fin.last (m' + 1))
          rw [Traj.toObsHist_apply, Fin.snoc_last] at h
          simp [FullHist.snocAction_obs, Traj.toFullHist_obs, h]
        · have h := congrFun hobs k.castSucc
          rw [Traj.toObsHist_apply, Fin.snoc_castSucc] at h
          simp [FullHist.snocAction_obs, Traj.toFullHist_obs, h]
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp [FullHist.snocAction_acts, hobs]
        · simp only [FullHist.snocAction_acts, Fin.snoc_castSucc, Traj.toFullHist_acts]
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp only [Fin.snoc_last, Option.getD_none]
            congr 1; ext r
            rw [Traj.toObsHist_apply]
            have hidx : (Fin.castLE (by omega) r : Fin (m' + 2)) = r.castSucc := by ext; rfl
            rw [hidx, ← Traj.init_apply (eT (p, ω)), heT_init]
          · simp only [Fin.cast_castSucc, Fin.snoc_castSucc, Option.getD_none, Fin.val_castSucc]
            congr 1; ext r
            have hidx : (Fin.castLE (by omega) r : Fin (m' + 2)) =
                (Fin.castLE (by omega) r : Fin (m' + 1)).castSucc := by ext; rfl
            rw [hidx, ← Traj.init_apply (eT (p, ω)), heT_init]
    have hm_pair0 : Measurable (fun x : Traj S O (m' + 2) ↦
        ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) x) *
          g (x.lastState, (Traj.toFullHist π (fun _ ↦ none) x).snocAction
            (π.act (m' + 2) x.toObsHist))) :=
      ((M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m' + 2)).ennreal_ofReal).mul hm_g
    have hm_pair : Measurable (fun q : (S × O) × Traj S O (m' + 1) ↦
        ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT q)) *
          g ((eT q).lastState, (Traj.toFullHist π (fun _ ↦ none) (eT q)).snocAction
            (π.act (m' + 2) (eT q).toObsHist))) :=
      hm_pair0.comp eT.measurable
    have hcomp_emb : (∫⁻ x : Traj S O (m' + 2),
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) x) *
            g (x.lastState, (Traj.toFullHist π (fun _ ↦ none) x).snocAction
              (π.act (m' + 2) x.toObsHist)) ∂(trajRefMeasure M.μS M.μO (m' + 2))) =
        ∫⁻ ω : Traj S O (m' + 1), ∫⁻ p : S × O,
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT (p, ω))) *
            g ((eT (p, ω)).lastState, (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω))).snocAction
              (π.act (m' + 2) (eT (p, ω)).toObsHist))
          ∂(M.μS.prod M.μO) ∂(trajRefMeasure M.μS M.μO (m' + 1)) := by
      have h := (M.mp_traj_snoc_local m').lintegral_comp_emb eT.measurableEmbedding
        (fun x : Traj S O (m' + 2) ↦
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) x) *
            g (x.lastState, (Traj.toFullHist π (fun _ ↦ none) x).snocAction
              (π.act (m' + 2) x.toObsHist)))
      rw [← h, MeasureTheory.lintegral_prod_symm _ hm_pair.aemeasurable]
    change (∫⁻ x : Traj S O (m' + 2),
        ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) x) *
          g (x.lastState, (Traj.toFullHist π (fun _ ↦ none) x).snocAction
            (π.act (m' + 2) x.toObsHist)) ∂(trajRefMeasure M.μS M.μO (m' + 2))) = _
    rw [hcomp_emb]
    let H : S × PreActionHist O A (m' + 1) → ℝ≥0∞ := fun x ↦
      ∫⁻ p : S × O,
        g (p.1, ⟨Fin.snoc x.2.obs p.2,
          Fin.snoc x.2.acts (π.act (m' + 2) (Fin.snoc x.2.obs p.2))⟩) *
        ENNReal.ofReal (M.transDensity θ (m' + 1) p.1 x.1 (x.2.acts (Fin.last m')) *
          M.emitDensity θ (m' + 2) p.2 p.1) ∂(M.μS.prod M.μO)
    have hm_obs_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        Fin.snoc (α := fun _ ↦ O) q.1.2.obs q.2.2) := by
      refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [Fin.snoc_last]; exact measurable_snd.comp measurable_snd
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply k).comp
          ((Papers.arxiv_2204_09787.measurable_preActionHist_obs (m' + 1)).comp
            (measurable_snd.comp measurable_fst))
    have hm_acts0_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        q.1.2.acts) :=
      (Papers.arxiv_2204_09787.measurable_preActionHist_acts (m' + 1)).comp
        (measurable_snd.comp measurable_fst)
    let fσq : (S × PreActionHist O A (m' + 1)) × (S × O) → PreActionHist O A (m' + 2) :=
      fun q ↦ ⟨Fin.snoc q.1.2.obs q.2.2,
        Fin.snoc q.1.2.acts (π.act (m' + 2) (Fin.snoc q.1.2.obs q.2.2))⟩
    have hm_σ_q : Measurable fσq := by
      have heq : fσq = fun q ↦ (preActionHistEquivProd (m' + 2)).symm
          ((fσq q).obs, (fσq q).acts) := funext fun _ ↦ rfl
      change Measurable fσq
      rw [heq]
      refine (preActionHistEquivProd (O := O) (A := A) (m' + 2)).symm.measurable.comp
        (hm_obs_q.prodMk (Measurable.of_eval fun i ↦ ?_))
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [fσq, Fin.snoc_last]; exact (π.measurable_act (m' + 2)).comp hm_obs_q
      · simp only [fσq, Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp hm_acts0_q
    have hm_aPrev_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        q.1.2.acts (Fin.last m')) :=
      (measurable_pi_apply (Fin.last m')).comp hm_acts0_q
    have hm_trans_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        M.transDensity θ (m' + 1) q.2.1 q.1.1 (q.1.2.acts (Fin.last m'))) :=
      Papers.arxiv_2204_09787.measurable_act_choice hm_aPrev_q fun a ↦
        (M.measurable_trans θ (m' + 1) a).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
    have hm_emit_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        M.emitDensity θ (m' + 2) q.2.2 q.2.1) :=
      (M.measurable_emit θ (m' + 2)).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
    have hm_H_ker : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        g (q.2.1, fσq q) *
        ENNReal.ofReal (M.transDensity θ (m' + 1) q.2.1 q.1.1 (q.1.2.acts (Fin.last m')) *
          M.emitDensity θ (m' + 2) q.2.2 q.2.1)) :=
      (hg.comp ((measurable_fst.comp measurable_snd).prodMk hm_σ_q)).mul
        (hm_trans_q.mul hm_emit_q).ennreal_ofReal
    have hm_H : Measurable H := hm_H_ker.lintegral_prod_right'
    have hstep1 : (∫⁻ ω : Traj S O (m' + 1), ∫⁻ p : S × O,
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT (p, ω))) *
            g ((eT (p, ω)).lastState, (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω))).snocAction
              (π.act (m' + 2) (eT (p, ω)).toObsHist))
          ∂(M.μS.prod M.μO) ∂(trajRefMeasure M.μS M.μO (m' + 1))) =
        ∫⁻ ω : Traj S O (m' + 1), H (ω.lastState,
          (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist))
          ∂(M.trajMeasure θ π (m' + 1)) := by
      have hm_Hω : Measurable (fun ω : Traj S O (m' + 1) ↦ H (ω.lastState,
          (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist))) :=
        hm_H.comp ((measurable_traj_lastState m').prodMk (measurable_traj_toPreActionHist π m'))
      rw [M.trajMeasure_def, M.trajMeasureDo_def, lintegral_withDensity_eq_lintegral_mul _
        (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m' + 1)).ennreal_ofReal hm_Hω]
      refine lintegral_congr fun ω ↦ ?_
      change (∫⁻ p : S × O,
          ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT (p, ω))) *
          g ((eT (p, ω)).lastState, (Traj.toFullHist π (fun _ ↦ none) (eT (p, ω))).snocAction
            (π.act (m' + 2) (eT (p, ω)).toObsHist)) ∂(M.μS.prod M.μO)) = _
      rw [Pi.mul_apply, show H (ω.lastState,
          (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist)) =
          ∫⁻ p : S × O, _ ∂(M.μS.prod M.μO) from rfl,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p ↦ ?_
      have he_act : π.act (m' + 1) ω.toObsHist =
          ((Traj.toFullHist π (fun _ ↦ none) ω).snocAction
            (π.act (m' + 1) ω.toObsHist)).acts (Fin.last m') := by
        simp [FullHist.snocAction_acts]
      rw [M.trajJointDensityDo_succ_succ, Traj.lastState_def, Traj.lastObs_def,
        heT_init p ω, heT_last p ω, Option.getD_none, mul_assoc,
        ENNReal.ofReal_mul (M.trajJointDensityDo_nonneg ..), heT_σ p ω]
      dsimp only
      rw [mul_assoc, mul_comm (ENNReal.ofReal (_ * _)), ← he_act]
    rw [hstep1, ih H hm_H]
    have hm_pt : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × S ↦
        M.prefixHistoryDensity θ π m' q.2 q.1.2 *
          M.transDensity θ (m' + 1) q.1.1 q.2 (q.1.2.acts (Fin.last m'))) :=
      ((M.measurable_prefixHistoryDensity θ π m').comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        (Papers.arxiv_2204_09787.measurable_act_choice ((measurable_pi_apply (Fin.last m')).comp
          ((Papers.arxiv_2204_09787.measurable_preActionHist_acts (m' + 1)).comp
            (measurable_snd.comp measurable_fst)))
          fun a ↦ (M.measurable_trans θ (m' + 1) a).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hpt_lint : ∫⁻ q : S × PreActionHist O A (m' + 1), ∫⁻ sPrev : S,
        ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev q.2 *
          M.transDensity θ (m' + 1) q.1 sPrev (q.2.acts (Fin.last m'))) ∂M.μS
        ∂(M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) = 1 := by
      rw [MeasureTheory.lintegral_prod_symm _
        hm_pt.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
      simp_rw [fun σPrev : PreActionHist O A (m' + 1) ↦ show
          ∫⁻ s : S, ∫⁻ sPrev : S, ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m'))) ∂M.μS ∂M.μS =
          ∫⁻ sPrev : S, ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev) ∂M.μS by
        have hm_ss : Measurable (fun r : S × S ↦
            ENNReal.ofReal (M.prefixHistoryDensity θ π m' r.2 σPrev *
              M.transDensity θ (m' + 1) r.1 r.2 (σPrev.acts (Fin.last m')))) :=
          hm_pt.ennreal_ofReal.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [← MeasureTheory.lintegral_prod _ hm_ss.aemeasurable,
          MeasureTheory.lintegral_prod_symm _ hm_ss.aemeasurable]
        exact lintegral_congr fun sPrev ↦ lintegral_ofReal_mul_eq_of_one
          (M.prefixHistoryDensity_nonneg θ π m' sPrev σPrev)
          (M.lintegral_trans_eq_one θ (m' + 1) sPrev _)]
      have hm_ph : Measurable (fun p : S × PreActionHist O A (m' + 1) ↦
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' p.1 p.2)) :=
        (M.measurable_prefixHistoryDensity θ π m').ennreal_ofReal
      rw [← MeasureTheory.lintegral_prod_symm _ hm_ph.aemeasurable,
        MeasureTheory.lintegral_prod _ hm_ph.aemeasurable]
      have := M.isProbabilityMeasure_trajMeasure θ π (m' + 1)
      have hih := ih (fun _ ↦ 1) measurable_const
      simp only [one_mul, lintegral_const, measure_univ] at hih
      exact hih.symm
    have hpt_ae : ∀ᵐ s ∂M.μS, ∀ᵐ σPrev ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)),
        ∫⁻ sPrev : S, ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m'))) ∂M.μS =
        ENNReal.ofReal (∫ sPrev : S, M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) ∂M.μS) := by
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_lt_top hm_pt.ennreal_ofReal.lintegral_prod_right'
        (by rw [hpt_lint]; exact ENNReal.one_ne_top))] with s hs
      filter_upwards [hs] with σPrev hσPrev
      have hm_sPrev : Measurable (fun sPrev : S ↦
          M.prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m'))) :=
        hm_pt.comp (measurable_const (a := (s, σPrev)) |>.prodMk measurable_id)
      have hnn : ∀ sPrev : S, 0 ≤ M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) := fun sPrev ↦
        mul_nonneg (M.prefixHistoryDensity_nonneg θ π m' sPrev σPrev) (M.trans_nonneg ..)
      have hint_sPrev : Integrable (fun sPrev : S ↦
          M.prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m'))) M.μS :=
        ⟨hm_sPrev.aestronglyMeasurable, by
          simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (hnn _)] using hσPrev⟩
      exact (ofReal_integral_eq_lintegral_ofReal hint_sPrev (ae_of_all _ hnn)).symm
    have hm_rhs_full : Measurable (fun p : S × PreActionHist O A (m' + 2) ↦
        g p * ENNReal.ofReal (M.prefixHistoryDensity θ π (m' + 1) p.1 p.2)) :=
      hg.mul ((M.measurable_prefixHistoryDensity θ π (m' + 1)).ennreal_ofReal)
    have hRHS_rew : (∫⁻ s : S, ∫⁻ σ : PreActionHist O A (m' + 2),
          g (s, σ) * ENNReal.ofReal (M.prefixHistoryDensity θ π (m' + 1) s σ)
          ∂(sigmaRefMeasure (A := A) M.μO (m' + 2)) ∂M.μS) =
        ∫⁻ s : S, ∫⁻ σPrev : PreActionHist O A (m' + 1), ∫⁻ oNew : O,
          g (s, ⟨Fin.snoc σPrev.obs oNew,
            Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs oNew))⟩) *
          ENNReal.ofReal ((∫ sPrev, M.prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) ∂M.μS) *
            M.emitDensity θ (m' + 2) oNew s)
          ∂M.μO ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS := by
      refine lintegral_congr fun s ↦ ?_
      have hm_s : Measurable (fun σ : PreActionHist O A (m' + 2) ↦
          g (s, σ) * ENNReal.ofReal (M.prefixHistoryDensity θ π (m' + 1) s σ)) :=
        hm_rhs_full.comp (measurable_const.prodMk measurable_id)
      rw [M.lintegral_sigmaRefMeasure_snoc (m' + 1) hm_s]
      refine lintegral_congr fun σPrev ↦ lintegral_congr fun oNew ↦ ?_
      rw [Finset.sum_eq_single (π.act (m' + 2) (Fin.snoc σPrev.obs oNew))]
      · dsimp [prefixHistoryDensity]
        have hσ_eq : (⟨Fin.init (Fin.snoc (α := fun _ ↦ O) σPrev.obs oNew), fun i : Fin (m' + 1) ↦
            Fin.snoc (α := fun _ ↦ A) σPrev.acts
              (π.act (m' + 2) (Fin.snoc σPrev.obs oNew)) i.castSucc⟩ :
            PreActionHist O A (m' + 1)) = σPrev := by
          ext i <;> simp [Fin.init, Fin.snoc_castSucc]
        simp only [Fin.snoc_last, ↓reduceIte, mul_one]
        simp_rw [hσ_eq, Fin.snoc_castSucc]
      · intro aNew _ hne
        have hne' : π.act (m' + 2) (Fin.snoc σPrev.obs oNew) ≠ aNew := hne.symm
        simp [prefixHistoryDensity, hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hm_ph_q : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        M.prefixHistoryDensity θ π m' q.1.1 q.1.2) :=
      (M.measurable_prefixHistoryDensity θ π m').comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    have hm_big : Measurable (fun q : (S × PreActionHist O A (m' + 1)) × (S × O) ↦
        g (q.2.1, fσq q) *
        ENNReal.ofReal (M.prefixHistoryDensity θ π m' q.1.1 q.1.2 *
          M.transDensity θ (m' + 1) q.2.1 q.1.1 (q.1.2.acts (Fin.last m')) *
          M.emitDensity θ (m' + 2) q.2.2 q.2.1)) :=
      (hg.comp ((measurable_fst.comp measurable_snd).prodMk hm_σ_q)).mul
        ((hm_ph_q.mul hm_trans_q).mul hm_emit_q).ennreal_ofReal
    have hLHS_rew : (∫⁻ sPrev : S, ∫⁻ σPrev : PreActionHist O A (m' + 1),
          H (sPrev, σPrev) * ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev)
          ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS) =
        ∫⁻ s : S, ∫⁻ σPrev : PreActionHist O A (m' + 1), ∫⁻ oNew : O, ∫⁻ sPrev : S,
          g (s, ⟨Fin.snoc σPrev.obs oNew,
            Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs oNew))⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
            M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) *
            M.emitDensity θ (m' + 2) oNew s)
          ∂M.μS ∂M.μO ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS := by
      have hm_lhs1 : Measurable (fun x : S × PreActionHist O A (m' + 1) ↦
          H x * ENNReal.ofReal (M.prefixHistoryDensity θ π m' x.1 x.2)) :=
        hm_H.mul (M.measurable_prefixHistoryDensity θ π m').ennreal_ofReal
      rw [← MeasureTheory.lintegral_prod _ hm_lhs1.aemeasurable]
      have h1 : (∫⁻ x : S × PreActionHist O A (m' + 1),
            H x * ENNReal.ofReal (M.prefixHistoryDensity θ π m' x.1 x.2)
            ∂(M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1)))) =
          ∫⁻ x : S × PreActionHist O A (m' + 1), ∫⁻ p : S × O,
            g (p.1, ⟨Fin.snoc x.2.obs p.2,
              Fin.snoc x.2.acts (π.act (m' + 2) (Fin.snoc x.2.obs p.2))⟩) *
            ENNReal.ofReal (M.prefixHistoryDensity θ π m' x.1 x.2 *
              M.transDensity θ (m' + 1) p.1 x.1 (x.2.acts (Fin.last m')) *
              M.emitDensity θ (m' + 2) p.2 p.1)
            ∂(M.μS.prod M.μO) ∂(M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) := by
        refine lintegral_congr fun x ↦ ?_
        dsimp [H]
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun p ↦ ?_
        rw [mul_assoc, mul_comm (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul (M.prefixHistoryDensity_nonneg θ π m' x.1 x.2), ← mul_assoc]
      rw [h1, ← MeasureTheory.lintegral_prod _ hm_big.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_big.aemeasurable]
      have hm_inner1 : Measurable (fun p : S × O ↦ ∫⁻ x : S × PreActionHist O A (m' + 1),
          g (p.1, ⟨Fin.snoc x.2.obs p.2,
            Fin.snoc x.2.acts (π.act (m' + 2) (Fin.snoc x.2.obs p.2))⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' x.1 x.2 *
            M.transDensity θ (m' + 1) p.1 x.1 (x.2.acts (Fin.last m')) *
            M.emitDensity θ (m' + 2) p.2 p.1)
          ∂(M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1)))) :=
        hm_big.lintegral_prod_left'
      rw [MeasureTheory.lintegral_prod _ hm_inner1.aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      have hm_so_x : Measurable (fun r : O × (S × PreActionHist O A (m' + 1)) ↦
          g (s, ⟨Fin.snoc r.2.2.obs r.1,
            Fin.snoc r.2.2.acts (π.act (m' + 2) (Fin.snoc r.2.2.obs r.1))⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' r.2.1 r.2.2 *
            M.transDensity θ (m' + 1) s r.2.1 (r.2.2.acts (Fin.last m')) *
            M.emitDensity θ (m' + 2) r.1 s)) :=
        hm_big.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
      rw [← MeasureTheory.lintegral_prod _ hm_so_x.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_so_x.aemeasurable]
      have hm_outer_x : Measurable (fun x : S × PreActionHist O A (m' + 1) ↦ ∫⁻ oNew : O,
          g (s, ⟨Fin.snoc x.2.obs oNew,
            Fin.snoc x.2.acts (π.act (m' + 2) (Fin.snoc x.2.obs oNew))⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' x.1 x.2 *
            M.transDensity θ (m' + 1) s x.1 (x.2.acts (Fin.last m')) *
            M.emitDensity θ (m' + 2) oNew s) ∂M.μO) :=
        (hm_so_x.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
      rw [MeasureTheory.lintegral_prod_symm _ hm_outer_x.aemeasurable]
      refine lintegral_congr fun σPrev ↦ ?_
      have hm_sp_o : Measurable (fun r : S × O ↦
          g (s, ⟨Fin.snoc σPrev.obs r.2,
            Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs r.2))⟩) *
          ENNReal.ofReal (M.prefixHistoryDensity θ π m' r.1 σPrev *
            M.transDensity θ (m' + 1) s r.1 (σPrev.acts (Fin.last m')) *
            M.emitDensity θ (m' + 2) r.2 s)) :=
        hm_big.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_const.prodMk measurable_snd))
      rw [← MeasureTheory.lintegral_prod _ hm_sp_o.aemeasurable]
      exact MeasureTheory.lintegral_prod_symm _ hm_sp_o.aemeasurable
    rw [hLHS_rew, hRHS_rew]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt_ae] with s hs
    refine lintegral_congr_ae ?_
    filter_upwards [hs] with σPrev hσPrev
    refine lintegral_congr fun oNew ↦ ?_
    have hm_sPrev : Measurable (fun sPrev : S ↦
        ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')))) :=
      hm_pt.ennreal_ofReal.comp (measurable_const (a := (s, σPrev)) |>.prodMk measurable_id)
    have hmul : ∀ sPrev : S,
        g (s, ⟨Fin.snoc σPrev.obs oNew,
          Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs oNew))⟩) *
        ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m')) *
          M.emitDensity θ (m' + 2) oNew s) =
        (g (s, ⟨Fin.snoc σPrev.obs oNew,
          Fin.snoc σPrev.acts (π.act (m' + 2) (Fin.snoc σPrev.obs oNew))⟩) *
          ENNReal.ofReal (M.emitDensity θ (m' + 2) oNew s)) *
        ENNReal.ofReal (M.prefixHistoryDensity θ π m' sPrev σPrev *
          M.transDensity θ (m' + 1) s sPrev (σPrev.acts (Fin.last m'))) := fun sPrev ↦ by
      rw [ENNReal.ofReal_mul (mul_nonneg (M.prefixHistoryDensity_nonneg θ π m' sPrev σPrev)
        (M.trans_nonneg ..))]
      ring
    simp_rw [hmul, lintegral_const_mul _ hm_sPrev, hσPrev]
    rw [mul_assoc, mul_comm (ENNReal.ofReal (M.emitDensity θ (m' + 2) oNew s)),
      ← ENNReal.ofReal_mul (integral_nonneg fun sPrev ↦
        mul_nonneg (M.prefixHistoryDensity_nonneg θ π m' sPrev σPrev) (M.trans_nonneg ..))]

private lemma stateMarginalDet_nonneg_local (θ : Θ) (π : DetPolicy O A) :
    ∀ (n : ℕ) (s : S), 0 ≤ M.stateMarginalDet θ π n s
  | 0, s => by rw [M.stateMarginalDet_zero]; exact M.init_nonneg s
  | 1, s => by rw [M.stateMarginalDet_one]; exact M.init_nonneg s
  | h + 2, s' => by
    rw [M.stateMarginalDet_succ_succ]
    refine integral_nonneg fun τs ↦ mul_nonneg ?_ (M.trans_nonneg θ (h + 1) s' _ _)
    rw [M.trajJointDensity_def]
    exact M.trajJointDensityDo_nonneg θ π (fun _ ↦ none) τs

/-- Marginalizing `M.prefixHistoryDensity θ π m' s σ` over `σ` recovers
`M.stateMarginalDet θ π (m' + 1) s` $\mu_{\mathcal{S}}$-almost everywhere. -/
lemma prefixHistoryDensity_marginal_eq [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) :
    (∀ᵐ s ∂M.μS, Integrable (M.prefixHistoryDensity θ π m' s)
      (sigmaRefMeasure (A := A) M.μO (m' + 1))) ∧
    (fun s ↦ ∫ σ : PreActionHist O A (m' + 1), M.prefixHistoryDensity θ π m' s σ
      ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))) =ᵐ[M.μS]
      M.stateMarginalDet θ π (m' + 1) := by
  classical
  let _ := Fintype.ofFinite A
  have hm_ph := M.measurable_prefixHistoryDensity θ π m'
  have h1 : ∫⁻ s : S, ∫⁻ σ : PreActionHist O A (m' + 1),
      ENNReal.ofReal (M.prefixHistoryDensity θ π m' s σ)
      ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS = 1 := by
    have := M.isProbabilityMeasure_trajMeasure θ π (m' + 1)
    have hts := M.traj_state_sigma_lintegral θ π m' (fun _ ↦ 1) measurable_const
    simp only [one_mul, lintegral_const, measure_univ] at hts
    exact hts.symm
  have hint : ∀ᵐ s ∂M.μS, Integrable (M.prefixHistoryDensity θ π m' s)
      (sigmaRefMeasure (A := A) M.μO (m' + 1)) := by
    filter_upwards [ae_lt_top hm_ph.ennreal_ofReal.lintegral_prod_right'
      (by rw [h1]; exact ENNReal.one_ne_top)] with s hs
    exact ⟨(hm_ph.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, by
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (M.prefixHistoryDensity_nonneg θ π m' s _)] using hs⟩
  refine ⟨hint, ?_⟩
  let φ : S → ℝ≥0∞ := fun s ↦ ∫⁻ σ : PreActionHist O A (m' + 1),
    ENNReal.ofReal (M.prefixHistoryDensity θ π m' s σ) ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))
  let ψ : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (M.stateMarginalDet θ π (m' + 1) s)
  have hm_φ : Measurable φ := hm_ph.ennreal_ofReal.lintegral_prod_right'
  have hm_ψ : Measurable ψ := (M.measurable_stateMarginalDet θ π (m' + 1)).ennreal_ofReal
  have hmeas_eq : M.μS.withDensity φ = M.μS.withDensity ψ := by
    ext E hE
    rw [withDensity_apply _ hE, withDensity_apply _ hE]
    have hL : ∫⁻ s in E, φ s ∂M.μS = (M.trajMeasure θ π (m' + 1)).map Traj.lastState E := by
      have hg_m : Measurable (fun p : S × PreActionHist O A (m' + 1) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
        (measurable_const.indicator hE).comp measurable_fst
      have hts := M.traj_state_sigma_lintegral θ π m' _ hg_m
      have hmap : (M.trajMeasure θ π (m' + 1)).map Traj.lastState E =
          ∫⁻ ω : Traj S O (m' + 1), E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω.lastState
            ∂(M.trajMeasure θ π (m' + 1)) := by
        rw [Measure.map_apply (measurable_traj_lastState m') hE,
          ← lintegral_indicator_one ((measurable_traj_lastState m') hE)]
        rfl
      rw [hmap, hts, ← MeasureTheory.lintegral_indicator hE]
      refine lintegral_congr fun s ↦ ?_
      by_cases hsE : s ∈ E <;> simp [φ, hsE]
    have hR : (M.trajMeasure θ π (m' + 1)).map Traj.lastState E = ∫⁻ s in E, ψ s ∂M.μS := by
      rw [Measure.map_apply (measurable_traj_lastState m') hE, M.trajMeasure_def,
        M.trajMeasureDo_def, withDensity_apply _ ((measurable_traj_lastState m') hE),
        ← MeasureTheory.lintegral_indicator hE]
      cases m' with
      | zero =>
        let eT : Traj S O 1 ≃ᵐ S × O := MeasurableEquiv.funUnique (Fin 1) (S × O)
        have hmpT : MeasurePreserving eT (trajRefMeasure M.μS M.μO 1) (M.μS.prod M.μO) := by
          rw [trajRefMeasure_def]; exact measurePreserving_funUnique (M.μS.prod M.μO) (Fin 1)
        have hm_f : Measurable (fun p : S × O ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
              ENNReal.ofReal (M.initDensity p.1 * M.emitDensity θ 1 p.2 p.1)) :=
          ((measurable_const.indicator hE).comp measurable_fst).mul
            (((M.measurable_init.comp measurable_fst).mul
              ((M.measurable_emit θ 1).comp
                (measurable_snd.prodMk measurable_fst))).ennreal_ofReal)
        rw [← MeasureTheory.lintegral_indicator ((measurable_traj_lastState 0) hE)]
        have hrew : (fun ω : Traj S O 1 ↦ (Traj.lastState ⁻¹' E).indicator
            (fun ω ↦ ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω)) ω) =
            fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT ω).1 *
              ENNReal.ofReal (M.initDensity (eT ω).1 * M.emitDensity θ 1 (eT ω).2 (eT ω).1) := by
          ext ω
          have h0 : (eT ω).1 = ω.lastState := by rw [Traj.lastState_def]; rfl
          by_cases hω : ω.lastState ∈ E
          · have hmem1 : ω ∈ Traj.lastState ⁻¹' E := hω
            have hmem2 : (eT ω).1 ∈ E := h0 ▸ hω
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, one_mul,
              M.trajJointDensityDo_one]
            rfl
          · have hmem1 : ω ∉ Traj.lastState ⁻¹' E := hω
            have hmem2 : (eT ω).1 ∉ E := h0 ▸ hω
            rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, zero_mul]
        have hcomp0 : (∫⁻ ω : Traj S O 1, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT ω).1 *
              ENNReal.ofReal (M.initDensity (eT ω).1 * M.emitDensity θ 1 (eT ω).2 (eT ω).1)
              ∂(trajRefMeasure M.μS M.μO 1)) =
            ∫⁻ s : S, ∫⁻ o : O, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) s *
              ENNReal.ofReal (M.initDensity s * M.emitDensity θ 1 o s) ∂M.μO ∂M.μS := by
          have h := hmpT.lintegral_comp hm_f
          rw [MeasureTheory.lintegral_prod _ hm_f.aemeasurable] at h
          exact h
        rw [hrew, hcomp0]
        refine lintegral_congr fun s ↦ ?_
        simp_rw [ψ, M.stateMarginalDet_one]
        by_cases hsE : s ∈ E
        · simp only [Set.indicator_of_mem hsE, one_mul]
          exact lintegral_ofReal_mul_eq_of_one
            (M.init_nonneg s) (M.lintegral_emit_eq_one θ 1 s)
        · simp [Set.indicator_of_notMem hsE]
      | succ m'' =>
        let eT : (S × O) × Traj S O (m'' + 1) ≃ᵐ Traj S O (m'' + 2) :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m'' + 2) ↦ S × O)
            (Fin.last (m'' + 1))).symm
        have heT_init : ∀ (p : S × O) (ω : Traj S O (m'' + 1)), Traj.init (eT (p, ω)) = ω :=
          fun p ω ↦ by ext i <;> simp [Traj.init_apply, eT, MeasurableEquiv.piFinSuccAbove]
        have heT_last : ∀ (p : S × O) (ω : Traj S O (m'' + 1)),
            (eT (p, ω)) (Fin.last (m'' + 1)) = p := fun p ω ↦
          Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m'' + 1)) p ω
        have hm_pair : Measurable (fun q : (S × O) × Traj S O (m'' + 1) ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1.1 *
              ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT q))) :=
          ((measurable_const.indicator hE).comp (measurable_fst.comp measurable_fst)).mul
            ((M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m'' + 2)).ennreal_ofReal.comp
              eT.measurable)
        rw [← MeasureTheory.lintegral_indicator ((measurable_traj_lastState (m'' + 1)) hE)]
        have hrew : (fun ω : Traj S O (m'' + 2) ↦ (Traj.lastState ⁻¹' E).indicator
            (fun ω ↦ ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω)) ω) =
            fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT.symm ω).1.1 *
              ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω) := by
          ext ω
          have hlast : (eT.symm ω).1.1 = ω.lastState := by
            have := congrArg (fun t : Traj S O (m'' + 2) ↦ (t (Fin.last (m'' + 1))).1)
              (eT.apply_symm_apply ω)
            rw [heT_last] at this
            rw [Traj.lastState_def]
            exact this.symm
          by_cases hω : ω.lastState ∈ E
          · have hmem1 : ω ∈ Traj.lastState ⁻¹' E := hω
            have hmem2 : (eT.symm ω).1.1 ∈ E := hlast ▸ hω
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, one_mul]
          · have hmem1 : ω ∉ Traj.lastState ⁻¹' E := hω
            have hmem2 : (eT.symm ω).1.1 ∉ E := hlast ▸ hω
            rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, zero_mul]
        have hcomp_m : (∫⁻ ω : Traj S O (m'' + 2),
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT.symm ω).1.1 *
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω)
              ∂(trajRefMeasure M.μS M.μO (m'' + 2))) =
            ∫⁻ s : S, ∫⁻ o : O, ∫⁻ ω : Traj S O (m'' + 1),
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) s *
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, o), ω)))
              ∂(trajRefMeasure M.μS M.μO (m'' + 1)) ∂M.μO ∂M.μS := by
          have hm_e : Measurable (fun ω : Traj S O (m'' + 2) ↦
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT.symm ω).1.1 *
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) ω)) :=
            ((measurable_const.indicator hE).comp (measurable_fst.comp (measurable_fst.comp
              eT.symm.measurable))).mul
              (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m'' + 2)).ennreal_ofReal
          have h := (M.mp_traj_snoc_local m'').lintegral_comp hm_e
          have h1 : (∫⁻ x : (S × O) × Traj S O (m'' + 1),
                E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eT.symm (eT x)).1.1 *
                  ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT x))
                ∂((M.μS.prod M.μO).prod (trajRefMeasure M.μS M.μO (m'' + 1)))) =
              ∫⁻ x : (S × O) × Traj S O (m'' + 1),
                E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x.1.1 *
                  ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT x))
                ∂((M.μS.prod M.μO).prod (trajRefMeasure M.μS M.μO (m'' + 1))) :=
            lintegral_congr fun x ↦ by simp [eT.symm_apply_apply]
          rw [← h, h1, MeasureTheory.lintegral_prod _ hm_pair.aemeasurable,
            MeasureTheory.lintegral_prod _ hm_pair.lintegral_prod_right'.aemeasurable]
        have hfinite_lhs : (∫⁻ s : S, ∫⁻ o : O, ∫⁻ ω : Traj S O (m'' + 1),
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) s *
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, o), ω)))
              ∂(trajRefMeasure M.μS M.μO (m'' + 1)) ∂M.μO ∂M.μS) ≠ ⊤ := by
          rw [← hcomp_m, ← hrew,
            MeasureTheory.lintegral_indicator ((measurable_traj_lastState (m'' + 1)) hE),
            ← withDensity_apply _ ((measurable_traj_lastState (m'' + 1)) hE),
            ← M.trajMeasureDo_def, ← M.trajMeasure_def]
          have := M.isProbabilityMeasure_trajMeasure θ π (m'' + 2)
          exact measure_ne_top _ _
        have hae_fin : ∀ᵐ s ∂M.μS, ∫⁻ o : O, ∫⁻ ω : Traj S O (m'' + 1),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) s *
              ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, o), ω)))
            ∂(trajRefMeasure M.μS M.μO (m'' + 1)) ∂M.μO < ⊤ :=
          ae_lt_top hm_pair.lintegral_prod_right'.lintegral_prod_right' hfinite_lhs
        rw [hrew, hcomp_m]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_fin] with s hs_fin
        by_cases hsE : s ∈ E
        · simp only [Set.indicator_of_mem hsE, one_mul] at hs_fin ⊢
          have hm_s : Measurable (fun q : O × Traj S O (m'' + 1) ↦
              ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, q.1), q.2)))) :=
            (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m'' + 2)).ennreal_ofReal.comp
              (eT.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
          have hswap : (∫⁻ o : O, ∫⁻ ω : Traj S O (m'' + 1),
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, o), ω)))
                ∂(trajRefMeasure M.μS M.μO (m'' + 1)) ∂M.μO) =
              ∫⁻ ω : Traj S O (m'' + 1), ∫⁻ o : O,
                ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none) (eT ((s, o), ω)))
                ∂M.μO ∂(trajRefMeasure M.μS M.μO (m'' + 1)) := by
            rw [← MeasureTheory.lintegral_prod _ hm_s.aemeasurable,
              MeasureTheory.lintegral_prod_symm _ hm_s.aemeasurable]
          have hinner : ∀ ω : Traj S O (m'' + 1),
              ∫⁻ o : O, ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none)
                (eT ((s, o), ω))) ∂M.μO =
              ENNReal.ofReal (M.trajJointDensity θ π ω * M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist)) := fun ω ↦ by
            have hnn : 0 ≤ M.trajJointDensity θ π ω * M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist) :=
              mul_nonneg (by rw [M.trajJointDensity_def]; exact M.trajJointDensityDo_nonneg ..)
                (M.trans_nonneg ..)
            rw [show (fun o : O ↦ ENNReal.ofReal (M.trajJointDensityDo θ π (fun _ ↦ none)
                (eT ((s, o), ω)))) = fun o ↦ ENNReal.ofReal ((M.trajJointDensity θ π ω *
                M.transDensity θ (m'' + 1) s ω.lastState (π.act (m'' + 1) ω.toObsHist)) *
                M.emitDensity θ (m'' + 2) o s) from funext fun o ↦ by
              rw [M.trajJointDensityDo_succ_succ, Traj.lastState_def, Traj.lastObs_def,
                heT_init, heT_last, Option.getD_none, M.trajJointDensity_def]]
            exact lintegral_ofReal_mul_eq_of_one
              hnn (M.lintegral_emit_eq_one θ (m'' + 2) s)
          rw [hswap] at hs_fin ⊢
          simp_rw [hinner] at hs_fin ⊢
          have hm_p : Measurable (fun ω : Traj S O (m'' + 1) ↦ M.trajJointDensity θ π ω) := by
            rw [show (fun ω : Traj S O (m'' + 1) ↦ M.trajJointDensity θ π ω) =
                M.trajJointDensityDo θ π (fun _ ↦ none) from
              funext (M.trajJointDensity_def θ π)]
            exact M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m'' + 1)
          have hm_sm : Measurable (fun ω : Traj S O (m'' + 1) ↦
              M.trajJointDensity θ π ω * M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist)) := by
            refine hm_p.mul ?_
            rw [show (fun ω : Traj S O (m'' + 1) ↦ M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist)) = fun ω ↦ ∑ a : A,
                if π.act (m'' + 1) ω.toObsHist = a then
                  M.transDensity θ (m'' + 1) s ω.lastState a else 0 from funext fun _ ↦ by simp]
            exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
              (((π.measurable_act (m'' + 1)).comp (measurable_traj_toObsHist (m'' + 1)))
                (measurableSet_singleton a))
              ((M.measurable_trans θ (m'' + 1) a).comp
                (measurable_const.prodMk (measurable_traj_lastState m'')))
              measurable_const
          have hnn_sm : ∀ ω : Traj S O (m'' + 1),
              0 ≤ M.trajJointDensity θ π ω * M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist) := fun ω ↦
            mul_nonneg (by rw [M.trajJointDensity_def]; exact M.trajJointDensityDo_nonneg ..)
              (M.trans_nonneg ..)
          have hI : Integrable (fun ω : Traj S O (m'' + 1) ↦
              M.trajJointDensity θ π ω * M.transDensity θ (m'' + 1) s ω.lastState
                (π.act (m'' + 1) ω.toObsHist)) (trajRefMeasure M.μS M.μO (m'' + 1)) :=
            ⟨hm_sm.aestronglyMeasurable, by
              simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (hnn_sm _)] using hs_fin⟩
          dsimp only [ψ]
          rw [M.stateMarginalDet_succ_succ]
          exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn_sm)).symm
        · simp [ψ, Set.indicator_of_notMem hsE]
    exact hL.trans hR
  have heq_enn : φ =ᵐ[M.μS] ψ :=
    (MeasureTheory.withDensity_eq_iff hm_φ.aemeasurable hm_ψ.aemeasurable
      (by simp [φ, h1])).mp hmeas_eq
  filter_upwards [hint, heq_enn] with s hs_int hs_enn
  have hof := ofReal_integral_eq_lintegral_ofReal hs_int
    (ae_of_all _ (M.prefixHistoryDensity_nonneg θ π m' s))
  change ENNReal.ofReal (∫ σ, M.prefixHistoryDensity θ π m' s σ
    ∂(sigmaRefMeasure (A := A) M.μO (m' + 1))) = φ s at hof
  rw [hs_enn] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (M.prefixHistoryDensity_nonneg θ π m' s))
    (M.stateMarginalDet_nonneg_local θ π (m' + 1) s)).mp hof

/-- Expectation disintegration of bounded measurable functions of `(ω.lastState, σ_{m'+1})`
over `M.trajMeasure θ π (m' + 1)` against `M.prefixHistoryDensity θ π m' s σ`. -/
theorem traj_state_sigma_disintegration [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m' : ℕ) {g : S × PreActionHist O A (m' + 1) → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ x, |g x| ≤ B) :
    ∫ ω : Traj S O (m' + 1),
      g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
        (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1)) =
    ∫ s : S, ∫ σ : PreActionHist O A (m' + 1),
      g (s, σ) * M.prefixHistoryDensity θ π m' s σ
      ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS := by
  let _ := Fintype.ofFinite A
  have hm_σ : Measurable (fun ω : Traj S O (m' + 1) ↦
      (Traj.toFullHist π (fun _ ↦ none) ω).snocAction (π.act (m' + 1) ω.toObsHist)) :=
    measurable_traj_toPreActionHist π m'
  have hm_ph := M.measurable_prefixHistoryDensity θ π m'
  let gp : S × PreActionHist O A (m' + 1) → ℝ := fun x ↦ max (g x) 0
  let gn : S × PreActionHist O A (m' + 1) → ℝ := fun x ↦ max (-g x) 0
  have hgp_m : Measurable gp := hg_meas.max measurable_const
  have hgn_m : Measurable gn := hg_meas.neg.max measurable_const
  have hgp_b : ∀ x, gp x ≤ max B 0 := fun x ↦ max_le_max ((le_abs_self _).trans (hg_bdd x)) le_rfl
  have hgn_b : ∀ x, gn x ≤ max B 0 := fun x ↦ max_le_max ((neg_le_abs _).trans (hg_bdd x)) le_rfl
  have hnonneg : ∀ (u : S × PreActionHist O A (m' + 1) → ℝ),
      Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ max B 0) →
      Integrable (fun p : S × PreActionHist O A (m' + 1) ↦
        u p * M.prefixHistoryDensity θ π m' p.1 p.2)
        (M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) ∧
      ∫ ω : Traj S O (m' + 1),
        u (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1)) =
      ∫ s : S, ∫ σ : PreActionHist O A (m' + 1),
        u (s, σ) * M.prefixHistoryDensity θ π m' s σ
        ∂(sigmaRefMeasure (A := A) M.μO (m' + 1)) ∂M.μS := by
    intro u hu_m hu_nn hu_b
    have hm_prod : Measurable (fun p : S × PreActionHist O A (m' + 1) ↦
        u p * M.prefixHistoryDensity θ π m' p.1 p.2) :=
      hu_m.mul hm_ph
    have hlint_eq : ∫⁻ ω : Traj S O (m' + 1),
          ENNReal.ofReal (u (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
            (π.act (m' + 1) ω.toObsHist))) ∂(M.trajMeasure θ π (m' + 1)) =
        ∫⁻ p : S × PreActionHist O A (m' + 1),
          ENNReal.ofReal (u p * M.prefixHistoryDensity θ π m' p.1 p.2)
          ∂(M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) := by
      rw [MeasureTheory.lintegral_prod _ hm_prod.ennreal_ofReal.aemeasurable,
        M.traj_state_sigma_lintegral θ π m' (fun p ↦ ENNReal.ofReal (u p)) hu_m.ennreal_ofReal]
      exact lintegral_congr fun s ↦ lintegral_congr fun σ ↦ (ENNReal.ofReal_mul (hu_nn _)).symm
    have hint_prod : Integrable (fun p : S × PreActionHist O A (m' + 1) ↦
        u p * M.prefixHistoryDensity θ π m' p.1 p.2)
        (M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) := by
      refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (hu_nn _) (M.prefixHistoryDensity_nonneg θ π m' _ _))] using by
        rw [← hlint_eq]; have := M.isProbabilityMeasure_trajMeasure θ π (m' + 1)
        exact (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hu_b _)).trans_lt
          (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
    refine ⟨hint_prod, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (μ := M.trajMeasure θ π (m' + 1))
        (ae_of_all _ fun _ ↦ hu_nn _)
        (hu_m.comp ((measurable_traj_lastState m').prodMk hm_σ)).aestronglyMeasurable,
      hlint_eq, ← integral_eq_lintegral_of_nonneg_ae
        (μ := M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1)))
        (ae_of_all _ fun p ↦ mul_nonneg (hu_nn p) (M.prefixHistoryDensity_nonneg θ π m' p.1 p.2))
        hm_prod.aestronglyMeasurable,
      integral_prod _ hint_prod]
  obtain ⟨hp_int, hp_eq⟩ := hnonneg gp hgp_m (fun _ ↦ le_max_right _ _) hgp_b
  obtain ⟨hn_int, hn_eq⟩ := hnonneg gn hgn_m (fun _ ↦ le_max_right _ _) hgn_b
  have hsub : ∀ x, g x = gp x - gn x := fun x ↦ by
    dsimp [gp, gn]; cases le_total 0 (g x) with
    | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have := M.isProbabilityMeasure_trajMeasure θ π (m' + 1)
  have hg_int : Integrable (fun p : S × PreActionHist O A (m' + 1) ↦
      g p * M.prefixHistoryDensity θ π m' p.1 p.2)
      (M.μS.prod (sigmaRefMeasure (A := A) M.μO (m' + 1))) :=
    (hp_int.sub hn_int).congr (ae_of_all _ fun p ↦ by dsimp only [Pi.sub_apply]; rw [hsub]; ring)
  have hL : ∫ ω : Traj S O (m' + 1),
        g (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1)) =
      (∫ ω : Traj S O (m' + 1),
        gp (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1))) -
      ∫ ω : Traj S O (m' + 1),
        gn (ω.lastState, (Traj.toFullHist π (fun _ ↦ none) ω).snocAction
          (π.act (m' + 1) ω.toObsHist)) ∂(M.trajMeasure θ π (m' + 1)) := by
    simp_rw [hsub]
    exact integral_sub
      (Integrable.of_mem_Icc 0 (max B 0) ((hg_meas.max measurable_const).comp
        ((measurable_traj_lastState m').prodMk hm_σ)).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨le_max_right _ _, hgp_b _⟩))
      (Integrable.of_mem_Icc 0 (max B 0) ((hg_meas.neg.max measurable_const).comp
        ((measurable_traj_lastState m').prodMk hm_σ)).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨le_max_right _ _, hgn_b _⟩))
  rw [hL, hp_eq, hn_eq, ← integral_prod _ hg_int, ← integral_prod _ hp_int,
    ← integral_prod _ hn_int, ← integral_sub hp_int hn_int]
  congr 1; ext p; rw [hsub]; ring

end PrefixHistoryDisintegration

end EpisodicPOMDP

end Papers.arxiv_2204_09787
