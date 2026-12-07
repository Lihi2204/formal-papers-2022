module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v2), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Episodic POMDPs, Histories, Trajectories, and Interventional Densities

This module formalizes the episodic partially observable Markov decision process (POMDP)
framework, histories ($\tau_h$, $\overline{\tau}_h$, $\sigma_h$), deterministic and mixing
policies, trajectory probability laws, interventional laws, and conditional state/observation
densities from Cai, Yang, and Wang (`arXiv:2204.09787v2`).

## Main declarations

* `Papers.arxiv_2204_09787.ObsHist`, `Papers.arxiv_2204_09787.FullHist`,
  `Papers.arxiv_2204_09787.PreActionHist`: observation histories $\tau_h$, full histories
  $\overline{\tau}_h$, and pre-observation conditioning histories $\sigma_{h-1}$.
* `Papers.arxiv_2204_09787.DetPolicy`, `Papers.arxiv_2204_09787.MixingPolicy`: deterministic
  and mixing policies.
* `Papers.arxiv_2204_09787.EpisodicPOMDP`: parameterized episodic POMDP model with densities
  w.r.t. $\sigma$-finite reference measures $\mu_{\mathcal{S}}$ and $\mu_{\mathcal{O}}$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.trajMeasureDo`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.totalRewardValue`: trajectory probability measure
  (with optional action interventions) and expected total reward $J(\theta, \pi)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.emissionFun`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.bridgeFun`: pointwise emission and bridge kernel
  integrals.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.forwardStateDensitySet`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.backwardStateDensitySet`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.obsTripleDensitySet`: density families
  $\mathcal{F}_{\rm s}$, $\mathcal{F}'_{\rm s}$, and $\mathcal{F}_{\rm o}$.

## Source correspondence

* `body.tex` §2.1.

## Formalization Notes

* `forwardStateDensitySet` ranges over `1 ≤ h ∧ h ≤ M.H` together with `M.initDensity`
  (`body.tex:96-101`).
* `obsTripleDensitySet` uses the shifted range `2 ≤ h ∧ h ≤ M.H` matching `obsTripleMix` over
  $(\mathbf{o}_{h-1}, \mathbf{o}_h, \mathbf{o}_{h+1})$, Algorithm 1, and Lemma 3.3
  (`appendix.tex:119`).
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

universe u v w

namespace Papers.arxiv_2204_09787

/-! ### Observation Histories, Full Histories, and Conditioning Events -/

section Histories

/-- Observation history $\tau_h = (o_1, \dots, o_h)$ of length $h$ (`PUnit` at $h = 0$,
`O` at $h = 1$, and `(o₁, …, o_{h})` via inductive snoc for $h \ge 2$). -/
abbrev ObsHist (O : Type u) (h : ℕ) : Type u := Fin h → O

/-- Full history $\overline{\tau}_h = (o_1, a_1, \dots, o_{h-1}, a_{h-1}, o_h)$ at step $h$
represented by observations `Fin h → O` and prior actions `Fin (h - 1) → A`. -/
@[ext]
structure FullHist (O : Type u) (A : Type v) (h : ℕ) where
  /-- Sequence of observations $o_1, \dots, o_h$. -/
  obs : Fin h → O
  /-- Sequence of prior actions $a_1, \dots, a_{h-1}$. -/
  acts : Fin (h - 1) → A

/-- Pre-observation conditioning data $\sigma_{h-1} = (\overline{\tau}_{h-1}, a_{h-1})$ at
step `h` (corresponding to `h` prior observations $o_1, \dots, o_h$ and `h` actions
$a_1, \dots, a_h$). At `h = 0`, both are `Fin 0 → _` (empty conditioning $\sigma_0$). -/
@[ext]
structure PreActionHist (O : Type u) (A : Type v) (h : ℕ) where
  /-- Sequence of prior observations $o_1, \dots, o_h$. -/
  obs : Fin h → O
  /-- Sequence of prior actions $a_1, \dots, a_h$. -/
  acts : Fin h → A

/-- Measurable space instance on `FullHist O A h` induced from observation and action products. -/
scoped instance instMeasurableSpaceFullHist {O : Type u} {A : Type v}
    [MeasurableSpace O] [MeasurableSpace A] (h : ℕ) : MeasurableSpace (FullHist O A h) :=
  MeasurableSpace.comap (fun τ : FullHist O A h ↦ (τ.obs, τ.acts)) inferInstance

/-- Measurable space instance on `PreActionHist O A h` induced from observation and action
products. -/
scoped instance instMeasurableSpacePreActionHist {O : Type u} {A : Type v}
    [MeasurableSpace O] [MeasurableSpace A] (h : ℕ) : MeasurableSpace (PreActionHist O A h) :=
  MeasurableSpace.comap (fun σ : PreActionHist O A h ↦ (σ.obs, σ.acts)) inferInstance

/-- Measurable equivalence identifying `FullHist O A h` with `(Fin h → O) × (Fin (h - 1) → A)`. -/
@[expose]
def fullHistEquivProd {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A] (h : ℕ) :
    FullHist O A h ≃ᵐ (Fin h → O) × (Fin (h - 1) → A) where
  toFun τ := (τ.obs, τ.acts)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := fun t ⟨s, hs, hst⟩ ↦ by
    have hpre : (fun p : (Fin h → O) × (Fin (h - 1) → A) ↦ FullHist.mk p.1 p.2) ⁻¹' t = s := by
      ext p; rw [← hst]; rfl
    change MeasurableSet ((fun p : (Fin h → O) × (Fin (h - 1) → A) ↦ FullHist.mk p.1 p.2) ⁻¹' t)
    rwa [hpre]

/-- Measurable equivalence identifying `PreActionHist O A h` with `(Fin h → O) × (Fin h → A)`. -/
@[expose]
def preActionHistEquivProd {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) :
    PreActionHist O A h ≃ᵐ (Fin h → O) × (Fin h → A) where
  toFun σ := (σ.obs, σ.acts)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := fun t ⟨s, hs, hst⟩ ↦ by
    have hpre : (fun p : (Fin h → O) × (Fin h → A) ↦ PreActionHist.mk p.1 p.2) ⁻¹' t = s := by
      ext p; rw [← hst]; rfl
    change MeasurableSet ((fun p : (Fin h → O) × (Fin h → A) ↦ PreActionHist.mk p.1 p.2) ⁻¹' t)
    rwa [hpre]

lemma measurable_fullHist_obs {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (FullHist.obs (O := O) (A := A) (h := h)) :=
  measurable_fst.comp (fullHistEquivProd h).measurable

lemma measurable_fullHist_acts {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (FullHist.acts (O := O) (A := A) (h := h)) :=
  measurable_snd.comp (fullHistEquivProd h).measurable

/-- Reference $\sigma$-finite product measure on `FullHist O A h` built from `μO` and counting
measure on `A`. -/
def fullHistMeasure {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (μO : Measure O) (h : ℕ) : Measure (FullHist O A h) :=
  ((Measure.pi fun _ : Fin h ↦ μO).prod
    (Measure.pi fun _ : Fin (h - 1) ↦ (Measure.count : Measure A))).map
    (fullHistEquivProd h).symm

scoped instance instSigmaFiniteFullHistMeasure {O : Type u} {A : Type v}
    [MeasurableSpace O] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μO : Measure O) [SigmaFinite μO] (h : ℕ) :
    SigmaFinite (fullHistMeasure (A := A) μO h) :=
  (fullHistEquivProd h).symm.measurableEmbedding.sigmaFinite_map

/-- Forget the actions in a full history $\overline{\tau}_h$ to recover the observation history
$\tau_h$. -/
def FullHist.toObsHist {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A h) : ObsHist O h :=
  τ.obs

lemma measurable_toObsHist {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (FullHist.toObsHist (O := O) (A := A) (h := h)) :=
  measurable_fullHist_obs h

/-- Last observation $o_h$ of a full history $\overline{\tau}_h$ for $h \ge 1$. -/
def FullHist.lastObs {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A (h + 1)) : O :=
  τ.obs (Fin.last h)

lemma measurable_lastObs {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (FullHist.lastObs (O := O) (A := A) (h := h)) :=
  (measurable_pi_apply (Fin.last h)).comp (measurable_fullHist_obs (h + 1))

/-- Extend conditioning history $\sigma_{h} : \mathrm{PreActionHist}\;O\;A\;h$ by an
observation $o_{h+1} : O$ to obtain a full history in $\overline{\Gamma}_{h+1}$. -/
def fullHistSnoc {O : Type u} {A : Type v} {h : ℕ}
    (σ : PreActionHist O A h) (o : O) : FullHist O A (h + 1) :=
  ⟨Fin.snoc σ.obs o, fun i ↦ σ.acts (i.cast (by omega))⟩

/-- Tail-mirrored full history $\overline{\tau}_h^\dagger = (\overline{\tau}_{h-1}, a_{h-1},
\tilde{o}_h)$, replacing the last observation of $\overline{\tau}_h$ with $\tilde{o}_h$. -/
def tailMirror {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (o' : O) : FullHist O A (h + 1) :=
  ⟨Fin.snoc (Fin.init τ.obs) o', τ.acts⟩

/-- Pre-observation conditioning prefix $\sigma_{h-1}$ extracted from $\overline{\tau}_h$. -/
def FullHist.preAction {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) : PreActionHist O A h :=
  ⟨Fin.init τ.obs, fun i ↦ τ.acts (i.cast (by omega))⟩

/-- Append an action `a` to a full history `τ : FullHist O A (h + 1)` to form
`σ : PreActionHist O A (h + 1)`. -/
def FullHist.snocAction {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (a : A) : PreActionHist O A (h + 1) :=
  ⟨τ.obs, Fin.snoc (fun i : Fin h ↦ τ.acts (i.cast (by omega))) a⟩

lemma fullHistSnoc_preAction_lastObs {O : Type u} {A : Type v}
    {h : ℕ} (τ : FullHist O A (h + 1)) : fullHistSnoc τ.preAction τ.lastObs = τ := by
  ext i
  · exact congrFun (Fin.snoc_init_self τ.obs) i
  · rfl

@[simp]
lemma tailMirror_fullHistSnoc {O : Type u} {A : Type v}
    {h : ℕ} (σ : PreActionHist O A h) (o o' : O) :
    tailMirror (fullHistSnoc σ o) o' = fullHistSnoc σ o' := by
  ext i
  · dsimp [tailMirror, fullHistSnoc]
    rw [Fin.init_snoc]
  · rfl

@[simp]
lemma lastObs_fullHistSnoc {O : Type u} {A : Type v}
    {h : ℕ} (σ : PreActionHist O A h) (o : O) :
    (fullHistSnoc σ o).lastObs = o := by
  dsimp [FullHist.lastObs, fullHistSnoc]
  simp

@[simp]
lemma preAction_fullHistSnoc {O : Type u} {A : Type v}
    {h : ℕ} (σ : PreActionHist O A h) (o : O) :
    (fullHistSnoc σ o).preAction = σ := by
  ext i
  · dsimp [FullHist.preAction, fullHistSnoc]
    rw [Fin.init_snoc]
  · rfl

lemma measurable_fullHistSnoc {O : Type u} {A : Type v} [MeasurableSpace O] [MeasurableSpace A]
    (h : ℕ) : Measurable (fun p : PreActionHist O A h × O ↦ fullHistSnoc p.1 p.2) := by
  have hobs : Measurable (fun p : PreActionHist O A h × O ↦
      Fin.snoc (α := fun _ ↦ O) p.1.obs p.2) := by
    refine Measurable.of_eval fun j ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [Fin.snoc_last] using measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply k).comp (measurable_fst.comp
        ((preActionHistEquivProd h).measurable.comp measurable_fst))
  have hacts : Measurable (fun p : PreActionHist O A h × O ↦
      fun i : Fin h ↦ p.1.acts (i.cast (by omega))) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_snd.comp
      ((preActionHistEquivProd h).measurable.comp measurable_fst))
  exact (fullHistEquivProd (O := O) (A := A) (h + 1)).symm.measurable.comp (hobs.prodMk hacts)

/-- Total reward $R(\overline{\tau}_{H+1}) = \sum_{h=1}^H r(o_h, a_h)$ on full histories
(note `o_{H+1}` does not contribute to the sum). -/
def fullHistTotalReward {O : Type u} {A : Type v} (r : O → A → ℝ) (H : ℕ)
    (τ : FullHist O A (H + 1)) : ℝ :=
  ∑ i : Fin H, r (τ.obs i.castSucc) (τ.acts i)

@[simp]
lemma fullHistTotalReward_def {O : Type u} {A : Type v} (r : O → A → ℝ) (H : ℕ)
    (τ : FullHist O A (H + 1)) :
    fullHistTotalReward r H τ = ∑ i : Fin H, r (τ.obs i.castSucc) (τ.acts i) := by rfl

lemma fullHistTotalReward_zero {O : Type u} {A : Type v} (r : O → A → ℝ)
    (τ : FullHist O A 1) :
    fullHistTotalReward r 0 τ = 0 := by
  simp [fullHistTotalReward]

lemma fullHistTotalReward_nonneg {O : Type u} {A : Type v} {r : O → A → ℝ}
    (hr : ∀ o a, 0 ≤ r o a) (H : ℕ) (τ : FullHist O A (H + 1)) :
    0 ≤ fullHistTotalReward r H τ :=
  Finset.sum_nonneg fun _ _ ↦ hr _ _

lemma fullHistTotalReward_le {O : Type u} {A : Type v} {r : O → A → ℝ}
    (hr : ∀ o a, r o a ≤ 1) (H : ℕ) (τ : FullHist O A (H + 1)) :
    fullHistTotalReward r H τ ≤ H := by
  calc fullHistTotalReward r H τ
      ≤ ∑ _ : Fin H, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hr _ _
    _ = H := by simp

lemma measurable_fullHistTotalReward {O : Type u} {A : Type v}
    [MeasurableSpace O] [MeasurableSpace A]
    {r : O → A → ℝ} (hr : Measurable (Function.uncurry r)) (H : ℕ) :
    Measurable (fullHistTotalReward r H) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact hr.comp (((measurable_pi_apply i.castSucc).comp (measurable_fullHist_obs (H + 1))).prodMk
    ((measurable_pi_apply i).comp (measurable_fullHist_acts (H + 1))))

@[simp]
lemma FullHist.toObsHist_def {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A h) :
    τ.toObsHist = τ.obs := by rfl

lemma FullHist.lastObs_def {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A (h + 1)) :
    τ.lastObs = τ.obs (Fin.last h) := by rfl

@[simp]
lemma fullHistSnoc_obs {O : Type u} {A : Type v} {h : ℕ}
    (σ : PreActionHist O A h) (o : O) :
    (fullHistSnoc σ o).obs = Fin.snoc σ.obs o := by rfl

@[simp]
lemma fullHistSnoc_acts {O : Type u} {A : Type v} {h : ℕ}
    (σ : PreActionHist O A h) (o : O) :
    (fullHistSnoc σ o).acts = fun i ↦ σ.acts (i.cast (by omega)) := by rfl

@[simp]
lemma tailMirror_obs {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (o' : O) :
    (tailMirror τ o').obs = Fin.snoc (Fin.init τ.obs) o' := by rfl

@[simp]
lemma tailMirror_acts {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (o' : O) :
    (tailMirror τ o').acts = τ.acts := by rfl

@[simp]
lemma FullHist.preAction_obs {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A (h + 1)) :
    τ.preAction.obs = Fin.init τ.obs := by rfl

@[simp]
lemma FullHist.preAction_acts {O : Type u} {A : Type v} {h : ℕ} (τ : FullHist O A (h + 1)) :
    τ.preAction.acts = fun i ↦ τ.acts (i.cast (by omega)) := by rfl

@[simp]
lemma FullHist.snocAction_obs {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (a : A) :
    (τ.snocAction a).obs = τ.obs := by rfl

@[simp]
lemma FullHist.snocAction_acts {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (a : A) :
    (τ.snocAction a).acts = Fin.snoc (fun i : Fin h ↦ τ.acts (i.cast (by omega))) a := by rfl

@[simp]
lemma tailMirror_lastObs {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (o' : O) :
    (tailMirror τ o').lastObs = o' := by
  simp [FullHist.lastObs_def, tailMirror_obs]

@[simp]
lemma tailMirror_preAction {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) (o' : O) :
    (tailMirror τ o').preAction = τ.preAction := by
  ext i
  · simp [FullHist.preAction_obs, tailMirror_obs]
  · simp [FullHist.preAction_acts, tailMirror_acts]

@[simp]
lemma tailMirror_self {O : Type u} {A : Type v} {h : ℕ}
    (τ : FullHist O A (h + 1)) :
    tailMirror τ τ.lastObs = τ := by
  ext i
  · exact congrFun (Fin.snoc_init_self τ.obs) i
  · simp [tailMirror_acts]

end Histories

/-! ### Deterministic and Mixing Policies -/

section Policies

/-- A deterministic policy $\pi \in \Pi$ maps each observation history $\tau_h$ ($h \ge 1$) to
an action in $A$ measurably. -/
@[ext]
structure DetPolicy (O A : Type*) [MeasurableSpace O] [MeasurableSpace A] where
  /-- Action selection at step $h$ given observation history $\tau_h$. -/
  act : ∀ h : ℕ, ObsHist O h → A
  /-- Measurability of the policy at every step. -/
  measurable_act : ∀ h : ℕ, Measurable (act h)

/-- A mixing policy $\overline{\pi} \in \overline{\Pi}$ selects a deterministic policy randomly
at the start of an episode and executes it throughout. Represented via `PMF` over `DetPolicy`. -/
abbrev MixingPolicy (O A : Type*) [MeasurableSpace O] [MeasurableSpace A] :=
  PMF (DetPolicy O A)

/-- Embed a deterministic policy as a Dirac mixing policy. -/
def DetPolicy.toMixing {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) : MixingPolicy O A :=
  PMF.pure π

@[simp]
lemma DetPolicy.toMixing_def {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) : π.toMixing = PMF.pure π := by rfl

/-- Uniform mixing policy $\mathrm{mixing}\{\pi_0, \dots, \pi_{k-1}\}$ over $k \ge 1$
deterministic policies. -/
def uniformMixingPolicy {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    {k : ℕ} (hk : 0 < k) (πs : Fin k → DetPolicy O A) : MixingPolicy O A :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.ofFintype (fun _ : Fin k ↦ (k : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k))).map πs

lemma uniformMixingPolicy_def {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]
    {k : ℕ} (hk : 0 < k) (πs : Fin k → DetPolicy O A) :
    uniformMixingPolicy hk πs =
      (PMF.ofFintype (fun _ : Fin k ↦ (k : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k))).map
        πs := by rfl

end Policies

/-! ### State-Observation Trajectories -/

section Trajectories

/-- Sequence of $(s_1, o_1, \dots, s_h, o_h)$ up to step $h$ represented as `Fin h → S × O`. -/
abbrev Traj (S : Type u) (O : Type v) (h : ℕ) : Type (max u v) :=
  Fin h → S × O

/-- Reference $\sigma$-finite product measure on `Traj S O h`. -/
def trajRefMeasure {S : Type u} {O : Type v} [MeasurableSpace S] [MeasurableSpace O]
    (μS : Measure S) (μO : Measure O) (h : ℕ) : Measure (Traj S O h) :=
  Measure.pi fun _ : Fin h ↦ μS.prod μO

lemma trajRefMeasure_def {S : Type u} {O : Type v} [MeasurableSpace S] [MeasurableSpace O]
    (μS : Measure S) (μO : Measure O) (h : ℕ) :
    trajRefMeasure μS μO h = Measure.pi fun _ : Fin h ↦ μS.prod μO := by rfl

scoped instance instSigmaFiniteTrajRefMeasure {S : Type u} {O : Type v}
    [MeasurableSpace S] [MeasurableSpace O] (μS : Measure S) (μO : Measure O)
    [SigmaFinite μS] [SigmaFinite μO] (h : ℕ) : SigmaFinite (trajRefMeasure μS μO h) := by
  dsimp [trajRefMeasure]
  infer_instance

/-- Extract the observation history $\tau_h$ from a trajectory in `Traj S O h`. -/
def Traj.toObsHist {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O h) : ObsHist O h :=
  fun i ↦ (ω i).2

@[simp]
lemma Traj.toObsHist_apply {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O h) (i : Fin h) :
    ω.toObsHist i = (ω i).2 := by rfl

lemma measurable_traj_toObsHist {S : Type u} {O : Type v}
    [MeasurableSpace S] [MeasurableSpace O] (h : ℕ) :
    Measurable (Traj.toObsHist (S := S) (O := O) (h := h)) :=
  Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)

/-- Truncate a trajectory of length $h + 1$ to its prefix of length $h$. -/
def Traj.init {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) : Traj S O h :=
  Fin.init ω

@[simp]
lemma Traj.init_apply {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) (i : Fin h) :
    ω.init i = ω i.castSucc := by rfl

lemma measurable_traj_init {S : Type u} {O : Type v}
    [MeasurableSpace S] [MeasurableSpace O] (h : ℕ) :
    Measurable (Traj.init (S := S) (O := O) (h := h)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)

/-- Last state $s_h$ of a trajectory of length $h \ge 1$. -/
def Traj.lastState {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) : S :=
  (ω (Fin.last h)).1

/-- Last observation $o_h$ of a trajectory of length $h \ge 1$. -/
def Traj.lastObs {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) : O :=
  (ω (Fin.last h)).2

@[simp]
lemma Traj.lastState_def {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) :
    ω.lastState = (ω (Fin.last h)).1 := by rfl

@[simp]
lemma Traj.lastObs_def {S : Type u} {O : Type v} {h : ℕ} (ω : Traj S O (h + 1)) :
    ω.lastObs = (ω (Fin.last h)).2 := by rfl

lemma measurable_traj_lastState {S : Type u} {O : Type v}
    [MeasurableSpace S] [MeasurableSpace O] (h : ℕ) :
    Measurable (Traj.lastState (S := S) (O := O) (h := h)) :=
  measurable_fst.comp (measurable_pi_apply (Fin.last h))

lemma measurable_traj_lastObs {S : Type u} {O : Type v}
    [MeasurableSpace S] [MeasurableSpace O] (h : ℕ) :
    Measurable (Traj.lastObs (S := S) (O := O) (h := h)) :=
  measurable_snd.comp (measurable_pi_apply (Fin.last h))

/-- Extract the full history $\overline{\tau}_h$ generated by a trajectory under a deterministic
policy $\pi$ (with optional action interventions `ov`). -/
def Traj.toFullHist {S : Type u} {O : Type v} {A : Type w}
    [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (ov : ℕ → Option A := fun _ ↦ none) {h : ℕ}
    (ω : Traj S O h) : FullHist O A h where
  obs := ω.toObsHist
  acts i :=
    (ov (i.1 + 1)).getD
      (π.act (i.1 + 1) fun j : Fin (i.1 + 1) ↦ (ω (Fin.castLE (by omega) j)).2)

@[simp]
lemma Traj.toFullHist_obs {S : Type u} {O : Type v} {A : Type w}
    [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (ov : ℕ → Option A) {h : ℕ} (ω : Traj S O h) :
    (Traj.toFullHist π ov ω).obs = ω.toObsHist := by rfl

@[simp]
lemma Traj.toFullHist_acts {S : Type u} {O : Type v} {A : Type w}
    [MeasurableSpace O] [MeasurableSpace A]
    (π : DetPolicy O A) (ov : ℕ → Option A) {h : ℕ} (ω : Traj S O h) (i : Fin (h - 1)) :
    (Traj.toFullHist π ov ω).acts i =
      (ov (i.1 + 1)).getD
        (π.act (i.1 + 1) fun j : Fin (i.1 + 1) ↦ (ω (Fin.castLE (by omega) j)).2) := by rfl

lemma measurable_traj_toFullHist {S : Type u} {O : Type v} {A : Type w}
    [MeasurableSpace S] [MeasurableSpace O]
    [MeasurableSpace A] (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    Measurable (Traj.toFullHist (S := S) π ov (h := h)) := by
  have hacts : Measurable (fun ω : Traj S O h ↦ (Traj.toFullHist π ov ω).acts) := by
    refine Measurable.of_eval fun i ↦ ?_
    dsimp [Traj.toFullHist]
    cases ov (i.1 + 1) with
    | none =>
      refine (π.measurable_act (i.1 + 1)).comp ?_
      exact Measurable.of_eval fun j ↦
        measurable_snd.comp (measurable_pi_apply (Fin.castLE (by omega) j))
    | some _ => exact measurable_const
  exact (fullHistEquivProd (O := O) (A := A) h).symm.measurable.comp
    ((measurable_traj_toObsHist h).prodMk hacts)

end Trajectories

/-! ### Episodic Parameterized POMDP Model -/

/-- Parameterized episodic POMDP model $(\mathcal{S}, \mathcal{A}, \mathcal{O}, H,
\{\mathcal{T}^\theta, \mathcal{E}^\theta\}_{\theta \in \Theta}, \mu, r)$ with densities
relative to $\sigma$-finite reference measures $\mu_{\mathcal{S}}$ and $\mu_{\mathcal{O}}$. -/
structure EpisodicPOMDP (S O A Θ : Type*)
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] where
  /-- Reference $\sigma$-finite measure on the state space $\mathcal{S}$. -/
  μS : Measure S
  /-- Reference $\sigma$-finite measure on the observation space $\mathcal{O}$. -/
  μO : Measure O
  /-- Reference measure $\mu_{\mathcal{S}}$ is $\sigma$-finite. -/
  sigmaFinite_μS : SigmaFinite μS
  /-- Reference measure $\mu_{\mathcal{O}}$ is $\sigma$-finite. -/
  sigmaFinite_μO : SigmaFinite μO
  /-- Episode horizon $H \ge 1$. -/
  H : ℕ
  /-- Horizon positivity $0 < H$. -/
  H_pos : 0 < H
  /-- Initial state density $\mu : \mathcal{S} \to \mathbb{R}_{\ge 0}$. -/
  initDensity : S → ℝ
  /-- Measurability of initial state density. -/
  measurable_init : Measurable initDensity
  /-- Nonnegativity of initial state density. -/
  init_nonneg : ∀ s, 0 ≤ initDensity s
  /-- Normalization $\int_{\mathcal{S}} \mu(s)\,d\mu_{\mathcal{S}}(s) = 1$. -/
  init_integral : ∫ s, initDensity s ∂μS = 1
  /-- State transition density $\mathcal{T}^\theta_h(s' \mid s, a)$. -/
  transDensity : Θ → ℕ → S → S → A → ℝ
  /-- Joint measurability of transition density in $(s', s)$ for fixed $(\theta, h, a)$. -/
  measurable_trans : ∀ θ h a, Measurable (fun p : S × S ↦ transDensity θ h p.1 p.2 a)
  /-- Nonnegativity of transition density. -/
  trans_nonneg : ∀ θ h s' s a, 0 ≤ transDensity θ h s' s a
  /-- Normalization $\int_{\mathcal{S}} \mathcal{T}^\theta_h(s' \mid s, a)\,d\mu_{\mathcal{S}}(s')
  = 1$. -/
  trans_integral : ∀ θ h s a, ∫ s', transDensity θ h s' s a ∂μS = 1
  /-- Observation emission density $\mathcal{E}^\theta_h(o \mid s)$. -/
  emitDensity : Θ → ℕ → O → S → ℝ
  /-- Joint measurability of emission density in $(o, s)$ for fixed $(\theta, h)$. -/
  measurable_emit : ∀ θ h, Measurable (fun p : O × S ↦ emitDensity θ h p.1 p.2)
  /-- Nonnegativity of emission density. -/
  emit_nonneg : ∀ θ h o s, 0 ≤ emitDensity θ h o s
  /-- Normalization $\int_{\mathcal{O}} \mathcal{E}^\theta_h(o \mid s)\,d\mu_{\mathcal{O}}(o)
  = 1$. -/
  emit_integral : ∀ θ h s, ∫ o, emitDensity θ h o s ∂μO = 1
  /-- Bounded reward function $r : \mathcal{O} \times \mathcal{A} \to [0, 1]$. -/
  reward : O → A → ℝ
  /-- Measurability of reward function. -/
  measurable_reward : Measurable (Function.uncurry reward)
  /-- Lower reward bound $0 \le r(o, a)$. -/
  reward_nonneg : ∀ o a, 0 ≤ reward o a
  /-- Upper reward bound $r(o, a) \le 1$. -/
  reward_le_one : ∀ o a, reward o a ≤ 1
  /-- True environment parameter $\theta^* \in \Theta$. -/
  thetaStar : Θ
  /-- Known initialization transition kernel at step $1$:
  $\mathcal{T}^\theta_1 = \mathcal{T}^{\theta^*}_1$ for all $\theta$. -/
  trans_one_eq : ∀ θ, transDensity θ 1 = transDensity thetaStar 1
  /-- Known initialization emission kernel at step $1$:
  $\mathcal{E}^\theta_1 = \mathcal{E}^{\theta^*}_1$ for all $\theta$. -/
  emit_one_eq : ∀ θ, emitDensity θ 1 = emitDensity thetaStar 1
  /-- Known initialization emission kernel at step $2$:
  $\mathcal{E}^\theta_2 = \mathcal{E}^{\theta^*}_2$ for all $\theta$. -/
  emit_two_eq : ∀ θ, emitDensity θ 2 = emitDensity thetaStar 2

namespace EpisodicPOMDP

scoped instance instSigmaFinite_μS {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ) : SigmaFinite M.μS :=
  M.sigmaFinite_μS

scoped instance instSigmaFinite_μO {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ) : SigmaFinite M.μO :=
  M.sigmaFinite_μO

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- Trajectory joint density $p_{\theta, \pi}(s_1, o_1, \dots, s_h, o_h)$ under deterministic policy
$\pi$ and optional action interventions `ov`. -/
def trajJointDensityDo (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) :
    ∀ {h : ℕ}, Traj S O h → ℝ
  | 0, _ => 1
  | 1, ω => M.initDensity (ω 0).1 * M.emitDensity θ 1 (ω 0).2 (ω 0).1
  | h + 2, ω =>
    let p : Traj S O (h + 1) := ω.init
    let a := (ov (h + 1)).getD (π.act (h + 1) p.toObsHist)
    trajJointDensityDo θ π ov p * M.transDensity θ (h + 1) ω.lastState p.lastState a *
      M.emitDensity θ (h + 2) ω.lastObs ω.lastState

/-- Trajectory joint density without interventions. -/
def trajJointDensity (θ : Θ) (π : DetPolicy O A) {h : ℕ} (ω : Traj S O h) : ℝ :=
  M.trajJointDensityDo θ π (fun _ ↦ none) ω

lemma trajJointDensityDo_nonneg (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) :
    ∀ {h : ℕ} (ω : Traj S O h), 0 ≤ M.trajJointDensityDo θ π ov ω
  | 0, _ => zero_le_one
  | 1, ω => mul_nonneg (M.init_nonneg (ω 0).1) (M.emit_nonneg θ 1 (ω 0).2 (ω 0).1)
  | h + 2, ω => by
    refine mul_nonneg (mul_nonneg (trajJointDensityDo_nonneg θ π ov ω.init)
      (M.trans_nonneg θ (h + 1) ω.lastState ω.init.lastState _))
      (M.emit_nonneg θ (h + 2) ω.lastObs ω.lastState)

lemma measurable_trajJointDensityDo [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    Measurable (M.trajJointDensityDo θ π ov (h := h)) := by
  classical
  let _ := Fintype.ofFinite A
  induction h with
  | zero => exact measurable_const
  | succ n ih =>
    cases n with
    | zero =>
      exact (M.measurable_init.comp (measurable_fst.comp (measurable_pi_apply 0))).mul
        ((M.measurable_emit θ 1).comp ((measurable_snd.comp (measurable_pi_apply 0)).prodMk
          (measurable_fst.comp (measurable_pi_apply 0))))
    | succ m =>
      have h_init : Measurable (Traj.init (S := S) (O := O) (h := m + 1)) :=
        measurable_traj_init (m + 1)
      have hact : Measurable (fun p : Traj S O (m + 1) ↦
          (ov (m + 1)).getD (π.act (m + 1) p.toObsHist)) := by
        cases ov (m + 1) with
        | none => exact (π.measurable_act (m + 1)).comp (measurable_traj_toObsHist (m + 1))
        | some a => exact measurable_const
      have htrans : Measurable (fun ω : Traj S O (m + 2) ↦
          M.transDensity θ (m + 1) ω.lastState ω.init.lastState
            ((ov (m + 1)).getD (π.act (m + 1) ω.init.toObsHist))) := by
        have heq : (fun ω : Traj S O (m + 2) ↦
            M.transDensity θ (m + 1) ω.lastState ω.init.lastState
              ((ov (m + 1)).getD (π.act (m + 1) ω.init.toObsHist))) =
            fun ω ↦ ∑ a : A, if ((ov (m + 1)).getD (π.act (m + 1) ω.init.toObsHist) = a) then
              M.transDensity θ (m + 1) ω.lastState ω.init.lastState a else 0 := by
          ext ω; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
        have hpred : MeasurableSet {ω : Traj S O (m + 2) |
            (ov (m + 1)).getD (π.act (m + 1) ω.init.toObsHist) = a} :=
          (hact.comp h_init) (measurableSet_singleton a)
        have hbody : Measurable (fun ω : Traj S O (m + 2) ↦
            M.transDensity θ (m + 1) ω.lastState ω.init.lastState a) :=
          (M.measurable_trans θ (m + 1) a).comp
            ((measurable_traj_lastState (m + 1)).prodMk
              ((measurable_traj_lastState m).comp h_init))
        exact Measurable.ite hpred hbody measurable_const
      have hemit : Measurable (fun ω : Traj S O (m + 2) ↦
          M.emitDensity θ (m + 2) ω.lastObs ω.lastState) :=
        (M.measurable_emit θ (m + 2)).comp
          ((measurable_traj_lastObs (m + 1)).prodMk (measurable_traj_lastState (m + 1)))
      exact ((ih.comp h_init).mul htrans).mul hemit

private lemma lintegral_mul_trans_emit (θ : Θ) (h : ℕ) (s : S) (a : A) :
    ∫⁻ p : S × O, ENNReal.ofReal (M.transDensity θ h p.1 s a * M.emitDensity θ (h + 1) p.2 p.1)
      ∂(M.μS.prod M.μO) = 1 := by
  have hm_prod : Measurable (fun p : S × O ↦
      ENNReal.ofReal (M.transDensity θ h p.1 s a * M.emitDensity θ (h + 1) p.2 p.1)) :=
    ((M.measurable_trans θ h a).comp (measurable_fst.prodMk measurable_const) |>.mul
      ((M.measurable_emit θ (h + 1)).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm_prod.aemeasurable]
  have hinner : ∀ s' : S, ∫⁻ o' : O,
      ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o' s') ∂M.μO =
      ENNReal.ofReal (M.transDensity θ h s' s a) := fun s' ↦ by
    have heq : (fun o' : O ↦
        ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o' s')) =
        fun o' : O ↦ ENNReal.ofReal (M.transDensity θ h s' s a) *
          ENNReal.ofReal (M.emitDensity θ (h + 1) o' s') := funext fun o' ↦
      ENNReal.ofReal_mul (M.trans_nonneg θ h s' s a)
    have hme : Measurable (fun o' : O ↦ ENNReal.ofReal (M.emitDensity θ (h + 1) o' s')) :=
      ((M.measurable_emit θ (h + 1)).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [heq, lintegral_const_mul _ hme]
    have hemit1 : ∫⁻ o' : O, ENNReal.ofReal (M.emitDensity θ (h + 1) o' s') ∂M.μO = 1 := by
      have hint : Integrable (fun o' : O ↦ M.emitDensity θ (h + 1) o' s') M.μO :=
        integrable_of_integral_eq_one (M.emit_integral θ (h + 1) s')
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ (fun o' ↦ M.emit_nonneg θ (h + 1) o' s')),
        M.emit_integral θ (h + 1) s', ENNReal.ofReal_one]
    rw [hemit1, mul_one]
  simp_rw [hinner]
  have hint_t : Integrable (fun s' : S ↦ M.transDensity θ h s' s a) M.μS :=
    integrable_of_integral_eq_one (M.trans_integral θ h s a)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    (ae_of_all _ (fun s' ↦ M.trans_nonneg θ h s' s a)),
    M.trans_integral θ h s a, ENNReal.ofReal_one]

lemma lintegral_trajJointDensityDo [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    ∫⁻ ω : Traj S O h, ENNReal.ofReal (M.trajJointDensityDo θ π ov ω)
      ∂(trajRefMeasure M.μS M.μO h) = 1 := by
  induction h with
  | zero => simp [trajRefMeasure, trajJointDensityDo]
  | succ n ih =>
    cases n with
    | zero =>
      dsimp [trajRefMeasure]
      let e := MeasurableEquiv.funUnique (Fin 1) (S × O)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ M.μS.prod M.μO) (M.μS.prod M.μO) :=
        measurePreserving_funUnique (M.μS.prod M.μO) (Fin 1)
      have hm_so : Measurable (fun p : S × O ↦
          ENNReal.ofReal (M.initDensity p.1 * M.emitDensity θ 1 p.2 p.1)) :=
        ((M.measurable_init.comp measurable_fst).mul
          ((M.measurable_emit θ 1).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
      have hcomp : ∫⁻ ω : Traj S O 1, ENNReal.ofReal (M.trajJointDensityDo θ π ov ω)
          ∂(Measure.pi fun _ : Fin 1 ↦ M.μS.prod M.μO) =
          ∫⁻ p : S × O, ENNReal.ofReal (M.initDensity p.1 * M.emitDensity θ 1 p.2 p.1)
            ∂(M.μS.prod M.μO) := by
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        rfl
      rw [hcomp, MeasureTheory.lintegral_prod _ hm_so.aemeasurable]
      have hinner : ∀ s : S,
          ∫⁻ o : O, ENNReal.ofReal (M.initDensity s * M.emitDensity θ 1 o s) ∂M.μO =
          ENNReal.ofReal (M.initDensity s) := fun s ↦ by
        have heq_o : (fun o : O ↦ ENNReal.ofReal (M.initDensity s * M.emitDensity θ 1 o s)) =
            fun o : O ↦ ENNReal.ofReal (M.initDensity s) *
              ENNReal.ofReal (M.emitDensity θ 1 o s) := funext fun o ↦
          ENNReal.ofReal_mul (M.init_nonneg s)
        have hme : Measurable (fun o : O ↦ ENNReal.ofReal (M.emitDensity θ 1 o s)) :=
          ((M.measurable_emit θ 1).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [heq_o, lintegral_const_mul _ hme]
        have hint : Integrable (fun o : O ↦ M.emitDensity θ 1 o s) M.μO :=
          integrable_of_integral_eq_one (M.emit_integral θ 1 s)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ (fun o ↦ M.emit_nonneg θ 1 o s)),
          M.emit_integral θ 1 s, ENNReal.ofReal_one, mul_one]
      simp_rw [hinner]
      have hint_i : Integrable M.initDensity M.μS := integrable_of_integral_eq_one M.init_integral
      rw [← ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ M.init_nonneg),
        M.init_integral, ENNReal.ofReal_one]
    | succ m =>
      dsimp [trajRefMeasure] at ih ⊢
      let e :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ S × O) (Fin.last (m + 1))).symm
      have hmp : MeasurePreserving e
          ((M.μS.prod M.μO).prod (Measure.pi fun _ : Fin (m + 1) ↦ M.μS.prod M.μO))
          (Measure.pi fun _ : Fin (m + 2) ↦ M.μS.prod M.μO) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ M.μS.prod M.μO)
          (Fin.last (m + 1))).symm
      have hm_traj : Measurable (fun ω : Traj S O (m + 2) ↦
          ENNReal.ofReal (M.trajJointDensityDo θ π ov ω)) :=
        (M.measurable_trajJointDensityDo θ π ov (m + 2)).ennreal_ofReal
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      have hm_pair : Measurable (fun q : (S × O) × Traj S O (m + 1) ↦
          ENNReal.ofReal (M.trajJointDensityDo θ π ov (e q))) := hm_traj.comp e.measurable
      rw [MeasureTheory.lintegral_prod_symm _ hm_pair.aemeasurable]
      have hinner : ∀ ω : Traj S O (m + 1),
          ∫⁻ p : S × O, ENNReal.ofReal (M.trajJointDensityDo θ π ov (e (p, ω)))
            ∂(M.μS.prod M.μO) = ENNReal.ofReal (M.trajJointDensityDo θ π ov ω) := fun ω ↦ by
        have he_init : ∀ p : S × O, Traj.init (e (p, ω)) = ω := fun p ↦ by
          ext i
          · dsimp [Traj.init, Fin.init, e, MeasurableEquiv.piFinSuccAbove]
            simp
          · dsimp [Traj.init, Fin.init, e, MeasurableEquiv.piFinSuccAbove]
            simp
        have he_last : ∀ p : S × O, (e (p, ω)) (Fin.last (m + 1)) = p := fun p ↦ by
          dsimp [e, MeasurableEquiv.piFinSuccAbove]
          exact Fin.insertNth_apply_same (α := fun _ ↦ S × O) (Fin.last (m + 1)) p ω
        have heq : (fun p : S × O ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov (e (p, ω)))) =
            fun p : S × O ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov ω) *
              ENNReal.ofReal (M.transDensity θ (m + 1) p.1 ω.lastState
                ((ov (m + 1)).getD (π.act (m + 1) ω.toObsHist)) *
                M.emitDensity θ (m + 2) p.2 p.1) := by
          ext p
          dsimp [trajJointDensityDo]
          change ENNReal.ofReal (M.trajJointDensityDo θ π ov (Traj.init (e (p, ω))) *
            M.transDensity θ (m + 1) ((e (p, ω)) (Fin.last (m + 1))).1
              (Traj.init (e (p, ω))).lastState
              ((ov (m + 1)).getD (π.act (m + 1) (Traj.init (e (p, ω))).toObsHist)) *
            M.emitDensity θ (m + 2) ((e (p, ω)) (Fin.last (m + 1))).2
              ((e (p, ω)) (Fin.last (m + 1))).1) = _
          rw [he_init p, he_last p, mul_assoc,
            ENNReal.ofReal_mul (M.trajJointDensityDo_nonneg θ π ov ω)]
        have hmp_p : Measurable (fun p : S × O ↦ ENNReal.ofReal (M.transDensity θ (m + 1) p.1
            ω.lastState ((ov (m + 1)).getD (π.act (m + 1) ω.toObsHist)) *
            M.emitDensity θ (m + 2) p.2 p.1)) :=
          (((M.measurable_trans θ (m + 1) _).comp (measurable_fst.prodMk measurable_const)).mul
            ((M.measurable_emit θ (m + 2)).comp
              (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
        rw [heq, lintegral_const_mul _ hmp_p,
          M.lintegral_mul_trans_emit θ (m + 1) ω.lastState _, mul_one]
      simp_rw [hinner]
      exact ih

/-- Trajectory probability measure $\mathbb{P}_{\theta, \pi}$ (with optional action
interventions `ov`) on `Traj S O h`. -/
def trajMeasureDo (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    Measure (Traj S O h) :=
  (trajRefMeasure M.μS M.μO h).withDensity
    (fun ω ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov ω))

/-- Trajectory probability measure $\mathbb{P}_{\theta, \pi}$ on `Traj S O h` without
interventions. -/
def trajMeasure (θ : Θ) (π : DetPolicy O A) (h : ℕ) : Measure (Traj S O h) :=
  M.trajMeasureDo θ π (fun _ ↦ none) h

lemma isProbabilityMeasure_trajMeasureDo [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    IsProbabilityMeasure (M.trajMeasureDo θ π ov h) :=
  ⟨by rw [trajMeasureDo, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact M.lintegral_trajJointDensityDo θ π ov h⟩

lemma isProbabilityMeasure_trajMeasure [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) :
    IsProbabilityMeasure (M.trajMeasure θ π h) :=
  M.isProbabilityMeasure_trajMeasureDo θ π (fun _ ↦ none) h

/-- Expected total reward $J(\theta, \pi) = \mathbb{E}_{\theta, \pi}[\sum_{h=1}^H r(\mathbf{o}_h,
\mathbf{a}_h)]$ for a deterministic policy $\pi$. -/
def totalRewardValue (θ : Θ) (π : DetPolicy O A) : ℝ :=
  ∫ ω : Traj S O (M.H + 1), fullHistTotalReward M.reward M.H (Traj.toFullHist π (fun _ ↦ none) ω)
    ∂(M.trajMeasure θ π (M.H + 1))

/-- Expected total reward $J(\theta, \overline{\pi})$ for a mixing policy
$\overline{\pi} \in \overline{\Pi}$. -/
def mixingTotalRewardValue (θ : Θ) (πbar : MixingPolicy O A) : ℝ :=
  ∑' π : DetPolicy O A, (πbar π).toReal * M.totalRewardValue θ π

lemma totalRewardValue_eq_integral (θ : Θ) (π : DetPolicy O A) :
    M.totalRewardValue θ π =
      ∫ ω : Traj S O (M.H + 1),
        fullHistTotalReward M.reward M.H (Traj.toFullHist π (fun _ ↦ none) ω)
          ∂(M.trajMeasure θ π (M.H + 1)) := by rfl

lemma totalRewardValue_nonneg (θ : Θ) (π : DetPolicy O A) :
    0 ≤ M.totalRewardValue θ π := by
  refine integral_nonneg fun ω ↦ ?_
  exact fullHistTotalReward_nonneg M.reward_nonneg M.H _

lemma totalRewardValue_le [Finite A] [MeasurableSingletonClass A] (θ : Θ) (π : DetPolicy O A) :
    M.totalRewardValue θ π ≤ M.H := by
  have := M.isProbabilityMeasure_trajMeasure θ π (M.H + 1)
  have hle : ∀ ω : Traj S O (M.H + 1),
      fullHistTotalReward M.reward M.H (Traj.toFullHist π (fun _ ↦ none) ω) ≤ M.H := fun ω ↦
    fullHistTotalReward_le M.reward_le_one M.H _
  have hint : Integrable (fun ω : Traj S O (M.H + 1) ↦
      fullHistTotalReward M.reward M.H (Traj.toFullHist π (fun _ ↦ none) ω))
      (M.trajMeasure θ π (M.H + 1)) := by
    refine Integrable.of_mem_Icc 0 (M.H : ℝ) ?_ (ae_of_all _ fun ω ↦
      ⟨fullHistTotalReward_nonneg M.reward_nonneg M.H _, hle ω⟩)
    exact ((measurable_fullHistTotalReward M.measurable_reward M.H).comp
      (measurable_traj_toFullHist π (fun _ ↦ none) (M.H + 1))).aemeasurable
  calc M.totalRewardValue θ π
      ≤ ∫ _ : Traj S O (M.H + 1), (M.H : ℝ) ∂(M.trajMeasure θ π (M.H + 1)) :=
        integral_mono hint (integrable_const _) hle
    _ = M.H := by simp

/-! ### Conditional State and Observation Densities -/

/-- Unnormalized joint density of full prefix history $\overline{\tau}_h$ and current state $s_h$
(`h = 0` unused, `h = 1` gives $\mu(s_1) \mathcal{E}^\theta_1(o_1 \mid s_1)$, and `h + 2` gives
$(\int \mathrm{prefixJoint}(h+1) \cdot \mathcal{T}^\theta_{h+1}) \mathcal{E}^\theta_{h+2}$). -/
def prefixJointDensity (θ : Θ) : ∀ h : ℕ, FullHist O A h → S → ℝ
  | 0, _, _ => 1
  | 1, τ, s => M.initDensity s * M.emitDensity θ 1 (τ.obs 0) s
  | h + 2, τ, s' =>
    let τ_prev : FullHist O A (h + 1) := ⟨Fin.init τ.obs, fun i ↦ τ.acts i.castSucc⟩
    let a_prev := τ.acts (Fin.last h)
    (∫ s, prefixJointDensity θ (h + 1) τ_prev s * M.transDensity θ (h + 1) s' s a_prev ∂M.μS) *
      M.emitDensity θ (h + 2) τ.lastObs s'

/-- Unnormalized joint density of pre-observation history $\sigma_h$ and next state $s_{h+1}$
(`h = 0` gives $\sigma_0 = \emptyset$ and state $s_1$ density $\mu(s_1)$;
`h + 1` gives $\sigma_{h+1} = (\overline{\tau}_{h+1}, a_{h+1})$ and state $s_{h+2}$). -/
def sigmaStateJointDensity (θ : Θ) : ∀ h : ℕ, PreActionHist O A h → S → ℝ
  | 0, _, s => M.initDensity s
  | h + 1, σ, s' =>
    let τ : FullHist O A (h + 1) := ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩
    let a := σ.acts (Fin.last h)
    ∫ s, M.prefixJointDensity θ (h + 1) τ s * M.transDensity θ (h + 1) s' s a ∂M.μS

/-- Marginal density $p_\theta(\sigma_h)$ of pre-observation history $\sigma_h$. -/
def sigmaMarginalDensity (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) : ℝ :=
  ∫ s, M.sigmaStateJointDensity θ h σ s ∂M.μS

/-- Conditional state density $p_\theta(\mathbf{s}_{h+1} = s \mid \sigma_h)$ given
$\sigma_h$ (defaulting to $\mu$ on zero-marginal histories). -/
def condStateGivenSigma (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (s : S) : ℝ :=
  if M.sigmaMarginalDensity θ h σ = 0 then M.initDensity s
  else M.sigmaStateJointDensity θ h σ s / M.sigmaMarginalDensity θ h σ

/-- Conditional observation density $p_\theta(\mathbf{o}_{h+1} = o \mid \sigma_h)$ given
$\sigma_h$. -/
def condObsGivenSigma (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (o : O) : ℝ :=
  ∫ s, M.emitDensity θ (h + 1) o s * M.condStateGivenSigma θ h σ s ∂M.μS

/-! ### Emission and Bridge Integral Operators -/

/-- Action of the emission kernel $\mathcal{E}^\theta_h$ on $f : \mathcal{S} \to \mathbb{R}$:
$(\mathbb{O}^\theta_h f)(o) =
\int_{\mathcal{S}} \mathcal{E}^\theta_h(o \mid s) f(s)\,d\mu_{\mathcal{S}}(s)$. -/
def emissionFun (θ : Θ) (h : ℕ) (f : S → ℝ) (o : O) : ℝ :=
  ∫ s, M.emitDensity θ h o s * f s ∂M.μS

/-- Action of a bridge kernel $\mathcal{Z}^\theta_h : \mathcal{S} \times \mathcal{O} \to
\mathbb{R}$ on $g : \mathcal{O} \to \mathbb{R}$:
$(\mathbb{Z}^\theta_h g)(s) =
\int_{\mathcal{O}} \mathcal{Z}^\theta_h(s, o) g(o)\,d\mu_{\mathcal{O}}(o)$. -/
def bridgeFun (Z : Θ → ℕ → S → O → ℝ) (θ : Θ) (h : ℕ) (g : O → ℝ) (s : S) : ℝ :=
  ∫ o, Z θ h s o * g o ∂M.μO

/-! ### Conditional Distributions $\mathcal{F}_{\rm s}$, $\mathcal{F}'_{\rm s}$,
and $\mathcal{F}_{\rm o}$ -/

/-- State marginal density $p_{\theta, \pi}(\mathbf{s}_h = s)$ recursively over $h \ge 1$ under a
deterministic policy $\pi$. -/
def stateMarginalDet (θ : Θ) (π : DetPolicy O A) : ∀ _h : ℕ, S → ℝ
  | 0, s => M.initDensity s
  | 1, s => M.initDensity s
  | h + 2, s' =>
    ∫ τs : Traj S O (h + 1),
      M.trajJointDensity θ π τs * M.transDensity θ (h + 1) s' τs.lastState
        (π.act (h + 1) τs.toObsHist) ∂(trajRefMeasure M.μS M.μO (h + 1))

/-- Interventional joint density $p_{\theta, \pi}(\mathbf{s}_h = s, \mathbf{o}_{h+1} = o \mid
\mathrm{do}(\mathbf{a}_h = a))$ and observation-triple density $\rho^{\theta, \pi}_{h, a, a'}$
for a deterministic policy $\pi$. -/
def stateNextObsDoDet (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) (s : S) (o : O) : ℝ :=
  M.stateMarginalDet θ π h s *
    ∫ s', M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o s' ∂M.μS

/-- Three-step observation marginal density $\rho^{\theta, \pi}_{h, a, a'}(o_{h-1}, o_h, o_{h+1})
= p_{\theta, \pi}(\mathbf{o}_{h-1:h+1} \mid \mathrm{do}(\mathbf{a}_{h-1} = a, \mathbf{a}_h = a'))$
under a deterministic policy $\pi$ (for $h \ge 2$). -/
def obsTripleDet (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A)
    (x : O × O × O) : ℝ :=
  ∫ s₀ : S, M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) x.1 s₀ *
    ∫ s₁ : S, M.transDensity θ (h - 1) s₁ s₀ a * M.emitDensity θ h x.2.1 s₁ *
      ∫ s₂ : S, M.transDensity θ h s₂ s₁ a' * M.emitDensity θ (h + 1) x.2.2 s₂ ∂M.μS ∂M.μS ∂M.μS

/-- Three-step observation density $\rho^{\theta, \overline{\pi}}_{h, a, a'}$ under a mixing
policy $\overline{\pi} \in \overline{\Pi}$. -/
def obsTripleMix (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (a a' : A)
    (x : O × O × O) : ℝ :=
  ∑' π : DetPolicy O A, (πbar π).toReal * M.obsTripleDet θ π h a a' x

/-- Interventional backward conditional state density $p_{\theta, \overline{\pi}}(\mathbf{s}_h = s
\mid \mathbf{o}_{h+1} = o, \mathrm{do}(\mathbf{a}_h = a))$ in $\mathcal{F}'_{\rm s}$. -/
def condStateFutureMix (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (o : O) (a : A)
    (s : S) : ℝ :=
  let num := ∑' π : DetPolicy O A, (πbar π).toReal * M.stateNextObsDoDet θ π h a s o
  let den := ∫ s', ∑' π : DetPolicy O A,
    (πbar π).toReal * M.stateNextObsDoDet θ π h a s' o ∂M.μS
  if den = 0 then M.initDensity s else num / den

/-- Forward conditional state density family $\mathcal{F}_{\rm s}$ (initial density $\mu$ and
transition densities $\mathcal{T}^\theta_h(\cdot \mid s, a)$). -/
def forwardStateDensitySet : Set (S → ℝ) :=
  insert M.initDensity
    {f | ∃ (h : ℕ) (θ : Θ) (s : S) (a : A),
      1 ≤ h ∧ h ≤ M.H ∧ f = fun s' ↦ M.transDensity θ h s' s a}

/-- Backward conditional state density family $\mathcal{F}'_{\rm s}$. -/
def backwardStateDensitySet : Set (S → ℝ) :=
  {f | ∃ (h : ℕ) (θ : Θ) (o : O) (a : A) (πbar : MixingPolicy O A),
    1 ≤ h ∧ h ≤ M.H ∧ f = M.condStateFutureMix θ πbar h o a}

/-- Three-step interventional observation density family $\mathcal{F}_{\rm o}$. -/
def obsTripleDensitySet : Set (O × O × O → ℝ) :=
  {f | ∃ (h : ℕ) (θ : Θ) (a a' : A) (πbar : MixingPolicy O A),
    2 ≤ h ∧ h ≤ M.H ∧ f = M.obsTripleMix θ πbar h a a'}

/-! ### API Lemmas for Model Definitions -/

@[simp]
lemma trajJointDensity_def (θ : Θ) (π : DetPolicy O A) {h : ℕ} (ω : Traj S O h) :
    M.trajJointDensity θ π ω = M.trajJointDensityDo θ π (fun _ ↦ none) ω := by rfl

@[simp]
lemma trajJointDensityDo_zero (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A)
    (ω : Traj S O 0) : M.trajJointDensityDo θ π ov ω = 1 := by rfl

@[simp]
lemma trajJointDensityDo_one (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A)
    (ω : Traj S O 1) :
    M.trajJointDensityDo θ π ov ω =
      M.initDensity (ω 0).1 * M.emitDensity θ 1 (ω 0).2 (ω 0).1 := by rfl

@[simp]
lemma trajJointDensityDo_succ_succ (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A)
    {h : ℕ} (ω : Traj S O (h + 2)) :
    M.trajJointDensityDo θ π ov ω =
      M.trajJointDensityDo θ π ov ω.init *
        M.transDensity θ (h + 1) ω.lastState ω.init.lastState
          ((ov (h + 1)).getD (π.act (h + 1) ω.init.toObsHist)) *
        M.emitDensity θ (h + 2) ω.lastObs ω.lastState := by rfl

@[simp]
lemma trajMeasureDo_def (θ : Θ) (π : DetPolicy O A) (ov : ℕ → Option A) (h : ℕ) :
    M.trajMeasureDo θ π ov h =
      (trajRefMeasure M.μS M.μO h).withDensity
        (fun ω ↦ ENNReal.ofReal (M.trajJointDensityDo θ π ov ω)) := by rfl

@[simp]
lemma trajMeasure_def (θ : Θ) (π : DetPolicy O A) (h : ℕ) :
    M.trajMeasure θ π h = M.trajMeasureDo θ π (fun _ ↦ none) h := by rfl

@[simp]
lemma totalRewardValue_apply (θ : Θ) (π : DetPolicy O A) :
    M.totalRewardValue θ π =
      ∫ ω : Traj S O (M.H + 1),
        fullHistTotalReward M.reward M.H (Traj.toFullHist π (fun _ ↦ none) ω)
          ∂(M.trajMeasure θ π (M.H + 1)) := by rfl

@[simp]
lemma mixingTotalRewardValue_apply (θ : Θ) (πbar : MixingPolicy O A) :
    M.mixingTotalRewardValue θ πbar =
      ∑' π : DetPolicy O A, (πbar π).toReal * M.totalRewardValue θ π := by rfl

@[simp]
lemma prefixJointDensity_zero (θ : Θ) (τ : FullHist O A 0) (s : S) :
    M.prefixJointDensity θ 0 τ s = 1 := by rfl

@[simp]
lemma prefixJointDensity_one (θ : Θ) (τ : FullHist O A 1) (s : S) :
    M.prefixJointDensity θ 1 τ s =
      M.initDensity s * M.emitDensity θ 1 (τ.obs 0) s := by rfl

@[simp]
lemma prefixJointDensity_succ_succ (θ : Θ) (h : ℕ) (τ : FullHist O A (h + 2)) (s' : S) :
    M.prefixJointDensity θ (h + 2) τ s' =
      (∫ s, M.prefixJointDensity θ (h + 1) ⟨Fin.init τ.obs, fun i ↦ τ.acts i.castSucc⟩ s *
          M.transDensity θ (h + 1) s' s (τ.acts (Fin.last h)) ∂M.μS) *
        M.emitDensity θ (h + 2) τ.lastObs s' := by rfl

lemma prefixJointDensity_nonneg (θ : Θ) :
    ∀ (h : ℕ) (τ : FullHist O A h) (s : S), 0 ≤ M.prefixJointDensity θ h τ s
  | 0, _, _ => zero_le_one
  | 1, τ, s => mul_nonneg (M.init_nonneg s) (M.emit_nonneg θ 1 (τ.obs 0) s)
  | h + 2, τ, s' => by
    refine mul_nonneg (integral_nonneg fun s ↦ mul_nonneg
      (prefixJointDensity_nonneg θ (h + 1) _ s)
      (M.trans_nonneg θ (h + 1) s' s (τ.acts (Fin.last h))))
      (M.emit_nonneg θ (h + 2) τ.lastObs s')

@[simp]
lemma sigmaStateJointDensity_zero (θ : Θ) (σ : PreActionHist O A 0) (s : S) :
    M.sigmaStateJointDensity θ 0 σ s = M.initDensity s := by rfl

@[simp]
lemma sigmaStateJointDensity_succ (θ : Θ) (h : ℕ) (σ : PreActionHist O A (h + 1)) (s' : S) :
    M.sigmaStateJointDensity θ (h + 1) σ s' =
      ∫ s, M.prefixJointDensity θ (h + 1) ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ s *
        M.transDensity θ (h + 1) s' s (σ.acts (Fin.last h)) ∂M.μS := by rfl

@[simp]
lemma sigmaMarginalDensity_def (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) :
    M.sigmaMarginalDensity θ h σ = ∫ s, M.sigmaStateJointDensity θ h σ s ∂M.μS := by rfl

lemma condStateGivenSigma_def (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (s : S) :
    M.condStateGivenSigma θ h σ s =
      if M.sigmaMarginalDensity θ h σ = 0 then M.initDensity s
      else M.sigmaStateJointDensity θ h σ s / M.sigmaMarginalDensity θ h σ := by rfl

@[simp]
lemma condStateGivenSigma_zero (θ : Θ) (σ : PreActionHist O A 0) (s : S) :
    M.condStateGivenSigma θ 0 σ s = M.initDensity s := by
  have h0 : M.sigmaMarginalDensity θ 0 σ = 1 := by
    simp [sigmaMarginalDensity_def, sigmaStateJointDensity_zero, M.init_integral]
  rw [condStateGivenSigma_def, h0]
  simp

@[simp]
lemma condObsGivenSigma_apply (θ : Θ) (h : ℕ) (σ : PreActionHist O A h) (o : O) :
    M.condObsGivenSigma θ h σ o =
      ∫ s, M.emitDensity θ (h + 1) o s * M.condStateGivenSigma θ h σ s ∂M.μS := by rfl

@[simp]
lemma emissionFun_apply (θ : Θ) (h : ℕ) (f : S → ℝ) (o : O) :
    M.emissionFun θ h f o = ∫ s, M.emitDensity θ h o s * f s ∂M.μS := by rfl

@[simp]
lemma bridgeFun_apply (Z : Θ → ℕ → S → O → ℝ) (θ : Θ) (h : ℕ) (g : O → ℝ) (s : S) :
    M.bridgeFun Z θ h g s = ∫ o, Z θ h s o * g o ∂M.μO := by rfl

@[simp]
lemma stateMarginalDet_zero (θ : Θ) (π : DetPolicy O A) (s : S) :
    M.stateMarginalDet θ π 0 s = M.initDensity s := by rfl

@[simp]
lemma stateMarginalDet_one (θ : Θ) (π : DetPolicy O A) (s : S) :
    M.stateMarginalDet θ π 1 s = M.initDensity s := by rfl

@[simp]
lemma stateMarginalDet_succ_succ (θ : Θ) (π : DetPolicy O A) (h : ℕ) (s' : S) :
    M.stateMarginalDet θ π (h + 2) s' =
      ∫ τs : Traj S O (h + 1),
        M.trajJointDensity θ π τs * M.transDensity θ (h + 1) s' τs.lastState
          (π.act (h + 1) τs.toObsHist) ∂(trajRefMeasure M.μS M.μO (h + 1)) := by rfl

@[simp]
lemma stateNextObsDoDet_apply (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) (s : S) (o : O) :
    M.stateNextObsDoDet θ π h a s o =
      M.stateMarginalDet θ π h s *
        ∫ s', M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o s' ∂M.μS := by rfl

@[simp]
lemma obsTripleDet_apply (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) (x : O × O × O) :
    M.obsTripleDet θ π h a a' x =
      ∫ s₀ : S, M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) x.1 s₀ *
        ∫ s₁ : S, M.transDensity θ (h - 1) s₁ s₀ a * M.emitDensity θ h x.2.1 s₁ *
          ∫ s₂ : S, M.transDensity θ h s₂ s₁ a' * M.emitDensity θ (h + 1) x.2.2 s₂
            ∂M.μS ∂M.μS ∂M.μS := by rfl

@[simp]
lemma obsTripleMix_apply (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (a a' : A)
    (x : O × O × O) :
    M.obsTripleMix θ πbar h a a' x =
      ∑' π : DetPolicy O A, (πbar π).toReal * M.obsTripleDet θ π h a a' x := by rfl

lemma condStateFutureMix_def (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (o : O) (a : A)
    (s : S) :
    M.condStateFutureMix θ πbar h o a s =
      let num := ∑' π : DetPolicy O A, (πbar π).toReal * M.stateNextObsDoDet θ π h a s o
      let den := ∫ s', ∑' π : DetPolicy O A,
        (πbar π).toReal * M.stateNextObsDoDet θ π h a s' o ∂M.μS
      if den = 0 then M.initDensity s else num / den := by rfl

lemma forwardStateDensitySet_def :
    M.forwardStateDensitySet =
      insert M.initDensity
        {f | ∃ (h : ℕ) (θ : Θ) (s : S) (a : A),
          1 ≤ h ∧ h ≤ M.H ∧ f = fun s' ↦ M.transDensity θ h s' s a} := by rfl

lemma backwardStateDensitySet_def :
    M.backwardStateDensitySet =
      {f | ∃ (h : ℕ) (θ : Θ) (o : O) (a : A) (πbar : MixingPolicy O A),
        1 ≤ h ∧ h ≤ M.H ∧ f = M.condStateFutureMix θ πbar h o a} := by rfl

lemma obsTripleDensitySet_def :
    M.obsTripleDensitySet =
      {f | ∃ (h : ℕ) (θ : Θ) (a a' : A) (πbar : MixingPolicy O A),
        2 ≤ h ∧ h ≤ M.H ∧ f = M.obsTripleMix θ πbar h a a'} := by rfl

end EpisodicPOMDP

end Papers.arxiv_2204_09787


