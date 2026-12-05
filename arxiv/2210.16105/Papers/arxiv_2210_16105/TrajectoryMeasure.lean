module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.StepRecurrence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trajectory Mask Measure, Fresh-Mask Decoupling, and Step Splitting (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms the product Bernoulli$(\xi)$ trajectory
measure `maskSeqMeasure`, the fresh-mask delayed trajectory `asyncDropFreshTrajectory`, the
trajectory ball event `trajBallEvent`, Fubini step-mask splitting `integral_pi_step_bound`, and
measurability and integrability lemmas used in the global convergence and perturbation-stability
proofs of Section 4 and Appendices D.5–D.6 of arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.maskSeqMeasure`: product i.i.d. Bernoulli$(\xi)$ measure over $T$
  multi-client mask steps.
* `Papers.arxiv_2210_16105.asyncDropFreshTrajectory`: delayed `AsyncDrop` trajectory applying a
  fresh step mask $\mathbf{M}_t$ at step $t$ with delayed gradient weights $\mathbf{W}_{t -
  \delta_t}$, modeling the per-step conditional independence $\mathbb{E}_{\mathbf{M}_t}[\cdot \mid
  \mathcal{F}_{t-1}]$ in Appendix D.5 and coinciding identically with `asyncDropTrajectory` when
  $\delta_t = 0$.
* `Papers.arxiv_2210_16105.trajBallEvent`: event $E_t$ that weights remain within $R / 2$ of
  initialization $\mathbf{W}_0$ through step $t$.
* `Papers.arxiv_2210_16105.integral_pi_step_bound`: Fubini step-wise conditional expectation
  lifting across `Fin (T' + 1)` mask sequences.

## Source correspondence

* Appendix D.5 (`AsyncDrop.tex`, lines 1332–1518): per-step conditional expectation decoupling,
  trajectory radius event, and telescoping weight-difference representation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Mask Sequence Measure, Trajectory Variants, and Radius Event -/

/-- Product i.i.d. Bernoulli$(\xi)$ trajectory measure over $T$ multi-client dropout mask matrices
$\mathbf{M}_0, \dots, \mathbf{M}_{T-1} \in \mathbb{R}^{S \times m}$. -/
def maskSeqMeasure (T S m : ℕ) (ξ : I) : Measure (Fin T → Fin S → Fin m → ℝ) :=
  Measure.pi fun _ : Fin T ↦ stepMaskMeasure S m ξ

theorem maskSeqMeasure_def (T S m : ℕ) (ξ : I) :
    maskSeqMeasure T S m ξ = Measure.pi fun _ : Fin T ↦ stepMaskMeasure S m ξ := rfl

instance isProbabilityMeasure_maskSeqMeasure (T S m : ℕ) (ξ : I) :
    IsProbabilityMeasure (maskSeqMeasure T S m ξ) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Extend a finite mask sequence `Fin T → Fin S → Fin m → ℝ` to `ℕ → Fin S → Fin m → ℝ` by zero
outside `Fin T`. -/
def extendMasks {T S m : ℕ} (Ms : Fin T → Fin S → Fin m → ℝ) (t : ℕ) :
    Fin S → Fin m → ℝ :=
  if h : t < T then Ms ⟨t, h⟩ else fun _ _ ↦ 0

@[simp] theorem extendMasks_of_lt {T S m : ℕ} (Ms : Fin T → Fin S → Fin m → ℝ) {t : ℕ}
    (ht : t < T) : extendMasks Ms t = Ms ⟨t, ht⟩ := by
  unfold extendMasks
  split_ifs
  rfl

theorem ae_isBinaryMask_maskSeqMeasure (T S m : ℕ) (ξ : I) :
    ∀ᵐ Ms ∂(maskSeqMeasure T S m ξ), ∀ t : Fin T, IsBinaryMask (Ms t) := by
  have ht : ∀ t : Fin T, ∀ᵐ Ms ∂(maskSeqMeasure T S m ξ), IsBinaryMask (Ms t) := fun t ↦ by
    have hlaw : HasLaw (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ Ms t)
        (stepMaskMeasure S m ξ) (maskSeqMeasure T S m ξ) :=
      ⟨(measurable_pi_apply t).aemeasurable, (measurePreserving_eval _ t).map_eq⟩
    have hmeas_set : MeasurableSet {M : Fin S → Fin m → ℝ | IsBinaryMask M} := by
      have heq : {M : Fin S → Fin m → ℝ | IsBinaryMask M} =
          ⋂ q : Fin S × Fin m,
            ({M : Fin S → Fin m → ℝ | M q.1 q.2 = 0} ∪
              {M : Fin S → Fin m → ℝ | M q.1 q.2 = 1}) := by
        ext M; simp [isBinaryMask_iff, Prod.forall]
      rw [heq]
      exact MeasurableSet.iInter fun q ↦
        ((measurableSet_singleton _).preimage (measurable_maskEntry q.1 q.2)).union
          ((measurableSet_singleton _).preimage (measurable_maskEntry q.1 q.2))
    have hae_comp : (stepMaskMeasure S m ξ) {M : Fin S → Fin m → ℝ | ¬ IsBinaryMask M} = 0 :=
      ae_iff.mp (ae_isBinaryMask_stepMaskMeasure S m ξ)
    rw [ae_iff]
    change (maskSeqMeasure T S m ξ)
      ((fun Ms : Fin T → Fin S → Fin m → ℝ ↦ Ms t) ⁻¹' {M | ¬ IsBinaryMask M}) = 0
    rw [← Measure.map_apply (measurable_pi_apply t) hmeas_set.compl, hlaw.map_eq, hae_comp]
  exact ae_all_iff.mpr ht

/-- Asynchronous delayed `AsyncDrop` trajectory with fresh independent step mask $\mathbf{M}_t$ at
step $t$ paired with stale gradient weights $\mathbf{W}_{t - \delta_t}$. This models the
conditional-expectation decoupling $\mathbb{E}_{\mathbf{M}_t}[\cdot \mid \mathcal{F}_{t-1}]$ in
Appendix D.5 of arXiv:2210.16105 (v1) and coincides identically with `asyncDropTrajectory` when
$\delta_t = 0$. -/
def asyncDropFreshTrajectory {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => W₀
  | t + 1 =>
      let W_curr := asyncDropFreshTrajectory η a X y W₀ M δ t
      let t_del := t - min (δ t) t
      let W_del := asyncDropFreshTrajectory η a X y W₀ M δ t_del
      asyncDropStep η (M t) a X y W_curr W_del

@[simp] theorem asyncDropFreshTrajectory_zero {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) :
    asyncDropFreshTrajectory η a X y W₀ M δ 0 = W₀ := by rw [asyncDropFreshTrajectory]

theorem asyncDropFreshTrajectory_succ {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (t : ℕ) (hδ : δ t ≤ t) :
    asyncDropFreshTrajectory η a X y W₀ M δ (t + 1) =
      asyncDropStep η (M t) a X y
        (asyncDropFreshTrajectory η a X y W₀ M δ t)
        (asyncDropFreshTrajectory η a X y W₀ M δ (t - δ t)) := by
  conv_lhs => rw [asyncDropFreshTrajectory]
  simp [Nat.min_eq_left hδ]

theorem asyncDropTrajectory_eq_asyncDropFreshTrajectory_of_zero {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (t : ℕ) :
    asyncDropTrajectory η a X y W₀ M (fun _ ↦ 0) t =
      asyncDropFreshTrajectory η a X y W₀ M (fun _ ↦ 0) t := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [asyncDropTrajectory_succ _ _ _ _ _ _ _ k (Nat.zero_le k),
        asyncDropFreshTrajectory_succ _ _ _ _ _ _ _ k (Nat.zero_le k)]
      simp [ih]

theorem asyncDropTrajectory_eq_asyncDropFreshTrajectory_comp {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (t : ℕ) :
    asyncDropTrajectory η a X y W₀ M δ t =
      asyncDropFreshTrajectory η a X y W₀ (fun s ↦ M (s - min (δ s) s)) δ t := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ s =>
      rw [asyncDropTrajectory_succ_min, asyncDropFreshTrajectory]
      have h1 := ih s (Nat.lt_succ_self s)
      have h2 := ih (s - min (δ s) s) (Nat.lt_succ_of_le (Nat.sub_le s _))
      rw [h1, h2]

theorem asyncDropFreshTrajectory_eq_of_prefix {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    {M₁ M₂ : ℕ → Fin S → Fin m → ℝ} (δ : ℕ → ℕ) {t : ℕ}
    (hpre : ∀ s < t, M₁ s = M₂ s) :
    ∀ s ≤ t, asyncDropFreshTrajectory η a X y W₀ M₁ δ s =
      asyncDropFreshTrajectory η a X y W₀ M₂ δ s := by
  intro s hst
  induction s using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ u =>
      have hu_lt : u < t := lt_of_lt_of_le (Nat.lt_succ_self u) hst
      have hM := hpre u hu_lt
      have h1 := ih u (Nat.lt_succ_self u) hu_lt.le
      have h2 := ih (u - min (δ u) u) (Nat.lt_succ_of_le (Nat.sub_le u _))
        ((Nat.sub_le u _).trans hu_lt.le)
      rw [asyncDropFreshTrajectory, asyncDropFreshTrajectory]
      rw [hM, h1, h2]

theorem asyncDropFreshTrajectory_sub_eq_neg_smul_sum {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (r : Fin m) :
    ∀ k t₀ : ℕ,
      asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + k) r -
          asyncDropFreshTrajectory η a X y W₀ M δ t₀ r =
        (-η) • ∑ u ∈ Finset.Ico t₀ (t₀ + k),
          aggSurrogateGrad (M u) a X y
            (asyncDropFreshTrajectory η a X y W₀ M δ (u - min (δ u) u)) r := by
  intro k
  induction k with
  | zero =>
      intro t₀
      simp
  | succ k ih =>
      intro t₀
      have hrec : asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + (k + 1)) r -
            asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + k) r =
          (-η) • aggSurrogateGrad (M (t₀ + k)) a X y
            (asyncDropFreshTrajectory η a X y W₀ M δ
              ((t₀ + k) - min (δ (t₀ + k)) (t₀ + k))) r := by
        rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
        conv_lhs => enter [1]; rw [asyncDropFreshTrajectory]
        rw [asyncDropStep_def, sub_sub_cancel_left, neg_smul]
      calc
        asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + (k + 1)) r -
            asyncDropFreshTrajectory η a X y W₀ M δ t₀ r
          = (asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + (k + 1)) r -
              asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + k) r) +
            (asyncDropFreshTrajectory η a X y W₀ M δ (t₀ + k) r -
              asyncDropFreshTrajectory η a X y W₀ M δ t₀ r) := by abel
        _ = (-η) • aggSurrogateGrad (M (t₀ + k)) a X y
              (asyncDropFreshTrajectory η a X y W₀ M δ
                ((t₀ + k) - min (δ (t₀ + k)) (t₀ + k))) r +
            (-η) • ∑ u ∈ Finset.Ico t₀ (t₀ + k),
              aggSurrogateGrad (M u) a X y
                (asyncDropFreshTrajectory η a X y W₀ M δ (u - min (δ u) u)) r := by
            rw [hrec, ih t₀]
        _ = (-η) • (∑ u ∈ Finset.Ico t₀ (t₀ + k),
              aggSurrogateGrad (M u) a X y
                (asyncDropFreshTrajectory η a X y W₀ M δ (u - min (δ u) u)) r +
              aggSurrogateGrad (M (t₀ + k)) a X y
                (asyncDropFreshTrajectory η a X y W₀ M δ
                  ((t₀ + k) - min (δ (t₀ + k)) (t₀ + k))) r) := by
            rw [← smul_add, add_comm]
        _ = (-η) • ∑ u ∈ Finset.Ico t₀ (t₀ + (k + 1)),
              aggSurrogateGrad (M u) a X y
                (asyncDropFreshTrajectory η a X y W₀ M δ (u - min (δ u) u)) r := by
            rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega,
              Finset.sum_Ico_succ_top (Nat.le_add_right t₀ k)]

/-- Event $E_t$ that the `AsyncDrop` fresh-mask trajectory stays within the $R/2$-ball around
initialization $\mathbf{W}_0$ across all steps $0 \le s \le t$ and all filters $r \in [m]$. -/
def trajBallEvent {n m p d : ℕ} (T S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) (R : ℝ) (t : ℕ) :
    Set (Fin T → Fin S → Fin m → ℝ) :=
  {Ms | ∀ s ≤ t, ∀ r : Fin m,
    ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖ ≤ R / 2}

theorem trajBallEvent_antitone {n m p d : ℕ} (T S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) (R : ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    trajBallEvent T S η a X y W₀ δ R t₂ ⊆ trajBallEvent T S η a X y W₀ δ R t₁ :=
  fun _ hMs s hs r ↦ hMs s (hs.trans h) r

theorem mem_trajBallEvent_iff {n m p d T S : ℕ} {η : ℝ} {a : Fin m → Fin p → ℝ}
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} {δ : ℕ → ℕ} {R : ℝ} {t : ℕ}
    {Ms : Fin T → Fin S → Fin m → ℝ} :
    Ms ∈ trajBallEvent T S η a X y W₀ δ R t ↔
      ∀ s ≤ t, ∀ r : Fin m,
        ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖ ≤ R / 2 := Iff.rfl

theorem asyncDropFreshTrajectory_succ_min {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (t : ℕ) :
    asyncDropFreshTrajectory η a X y W₀ M δ (t + 1) =
      asyncDropStep η (M t) a X y
        (asyncDropFreshTrajectory η a X y W₀ M δ t)
        (asyncDropFreshTrajectory η a X y W₀ M δ (t - min (δ t) t)) := by
  conv_lhs => rw [asyncDropFreshTrajectory]

private lemma measurable_asyncDropStep_joint {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) {Ω : Type*} [MeasurableSpace Ω]
    {fM : Ω → Fin S → Fin m → ℝ} {fWc fWd : Ω → Fin m → EuclideanSpace ℝ (Fin d)}
    (hfM : Measurable fM) (hfWc : Measurable fWc) (hfWd : Measurable fWd) :
    Measurable (fun ω ↦ asyncDropStep η (fM ω) a X y (fWc ω) (fWd ω)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  have hw_c : Measurable (fun ω ↦ fWc ω r) := (measurable_pi_apply r).comp hfWc
  have hm_g : Measurable (fun ω ↦ aggSurrogateGrad (fM ω) a X y (fWd ω) r) := by
    simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
    have hm_pref : Measurable (fun ω ↦
        filterActiveInd (fM ω) r / filterNormalizer (fM ω) r) :=
      ((measurable_filterActiveInd r).comp hfM).div ((measurable_filterNormalizer r).comp hfM)
    refine hm_pref.smul (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
    have hm_Msr : Measurable (fun ω ↦ fM ω s r) := (measurable_maskEntry s r).comp hfM
    refine hm_Msr.smul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    have hm_sub : Measurable (fun ω ↦
        ∑ r' : Fin m, ∑ j' : Fin p,
          fM ω s r' * a r' j' * relu ⟪X i j', fWd ω r'⟫) := by
      refine Finset.measurable_sum Finset.univ fun r' _ ↦
        Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
      have hm_relu : Measurable (fun ω ↦ relu ⟪X i j', fWd ω r'⟫) :=
        ((continuous_id.max continuous_const).comp
          (Continuous.inner continuous_const continuous_id)).measurable.comp
            ((measurable_pi_apply r').comp hfWd)
      exact (((measurable_maskEntry s r').comp hfM).mul_const _).mul hm_relu
    have hm_act : Measurable (fun ω ↦ actInd (X i j) (fWd ω r)) := by
      simp only [actInd_def]
      exact Measurable.ite
        (measurableSet_le measurable_const ((Continuous.inner continuous_const
          continuous_id).measurable.comp ((measurable_pi_apply r).comp hfWd)))
        measurable_const measurable_const
    exact (((hm_sub.sub_const _).mul_const _).mul hm_act).smul_const (X i j)
  exact hw_c.sub (hm_g.const_smul η)

lemma measurable_extendMasks (T S m : ℕ) (t : ℕ) :
    Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ extendMasks Ms t) := by
  by_cases ht : t < T
  · simp_rw [extendMasks_of_lt _ ht]
    exact measurable_pi_apply (⟨t, ht⟩ : Fin T)
  · have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ extendMasks Ms t) =
        fun _ _ _ ↦ 0 := funext fun Ms ↦ by unfold extendMasks; split_ifs; rfl
    rw [heq]
    exact measurable_const

lemma measurable_asyncDropFreshTrajectory {n S m p d : ℕ} (T : ℕ) (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (δ : ℕ → ℕ) (t : ℕ) :
    Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t) := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [asyncDropFreshTrajectory_zero]
      exact measurable_const
    | succ u =>
      simp only [asyncDropFreshTrajectory]
      exact measurable_asyncDropStep_joint η a X y (measurable_extendMasks T S m u)
        (ih u (Nat.lt_succ_self u)) (ih (u - min (δ u) u) (Nat.lt_succ_of_le (Nat.sub_le u _)))

lemma measurable_predVec_of_measurable {n m p d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℝ) (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    {fW : Ω → Fin m → EuclideanSpace ℝ (Fin d)} (hfW : Measurable fW) :
    Measurable (fun ω ↦ predVec ξ a X (fW ω)) := by
  have hcont : Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) ↦ predVec ξ a X W) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_)
    exact (Continuous.inner continuous_const (continuous_apply r)).max continuous_const
  exact hcont.measurable.comp hfW

lemma measurableSet_trajBallEvent {n m p d : ℕ} (T S : ℕ) (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (δ : ℕ → ℕ) (R : ℝ) (t : ℕ) :
    MeasurableSet (trajBallEvent T S η a X y W₀ δ R t) := by
  have heq : trajBallEvent T S η a X y W₀ δ R t =
      ⋂ s ∈ Finset.Iic t, ⋂ r : Fin m,
        {Ms : Fin T → Fin S → Fin m → ℝ |
          ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖ ≤ R / 2} := by
    ext Ms; simp [trajBallEvent]
  rw [heq]
  refine MeasurableSet.biInter (Finset.Iic t).countable_toSet fun s _ ↦
    MeasurableSet.iInter fun r ↦ ?_
  have hm_norm : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r - W₀ r‖) :=
    continuous_norm.measurable.comp (((measurable_pi_apply r).comp
      (measurable_asyncDropFreshTrajectory T η a X y W₀ δ s)).sub_const _)
  exact measurableSet_le hm_norm measurable_const

/-! ### Part 2: Fubini Step-Mask Splitting and Integrability Helpers -/

theorem extendMasks_insertNth_self {T' S m : ℕ} (k : Fin (T' + 1))
    (M : Fin S → Fin m → ℝ) (Ms' : Fin T' → Fin S → Fin m → ℝ) :
    extendMasks (k.insertNth M Ms') (k : ℕ) = M := by
  rw [extendMasks_of_lt _ k.isLt]
  exact Fin.insertNth_apply_same (α := fun _ ↦ Fin S → Fin m → ℝ) k M Ms'

theorem extendMasks_insertNth_eq_of_lt {T' S m : ℕ} (k : Fin (T' + 1))
    (M₁ M₂ : Fin S → Fin m → ℝ) (Ms' : Fin T' → Fin S → Fin m → ℝ)
    {s : ℕ} (hs : s < (k : ℕ)) :
    extendMasks (k.insertNth M₁ Ms') s = extendMasks (k.insertNth M₂ Ms') s := by
  have hsT : s < T' + 1 := hs.trans k.isLt
  rw [extendMasks_of_lt _ hsT, extendMasks_of_lt _ hsT]
  have hne : (⟨s, hsT⟩ : Fin (T' + 1)) ≠ k := by
    intro h; exact hs.ne (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
  rw [← hi, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem asyncDropFreshTrajectory_insertNth_le {n S m p d T' : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (δ : ℕ → ℕ) (k : Fin (T' + 1)) (M₁ M₂ : Fin S → Fin m → ℝ)
    (Ms' : Fin T' → Fin S → Fin m → ℝ) {s : ℕ} (hs : s ≤ (k : ℕ)) :
    asyncDropFreshTrajectory η a X y W₀ (extendMasks (k.insertNth M₁ Ms')) δ s =
      asyncDropFreshTrajectory η a X y W₀ (extendMasks (k.insertNth M₂ Ms')) δ s :=
  asyncDropFreshTrajectory_eq_of_prefix η a X y W₀ δ
    (fun _ hu ↦ extendMasks_insertNth_eq_of_lt k M₁ M₂ Ms' hu) s hs

theorem mem_trajBallEvent_insertNth_iff {n m p d T' S : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (δ : ℕ → ℕ) (R : ℝ) (k : Fin (T' + 1)) (M₁ M₂ : Fin S → Fin m → ℝ)
    (Ms' : Fin T' → Fin S → Fin m → ℝ) {t : ℕ} (ht : t ≤ (k : ℕ)) :
    k.insertNth M₁ Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R t ↔
      k.insertNth M₂ Ms' ∈ trajBallEvent (T' + 1) S η a X y W₀ δ R t := by
  simp only [trajBallEvent, Set.mem_ofPred_eq]
  refine forall₂_congr fun s hs ↦ ?_
  rw [asyncDropFreshTrajectory_insertNth_le η a X y W₀ δ k M₁ M₂ Ms' (hs.trans ht)]

theorem integral_pi_step_bound {T' S m : ℕ} (ξ : I) (k : Fin (T' + 1))
    (F G : (Fin (T' + 1) → Fin S → Fin m → ℝ) → ℝ)
    (hF_int : Integrable F (maskSeqMeasure (T' + 1) S m ξ))
    (hG_int : Integrable G (maskSeqMeasure (T' + 1) S m ξ))
    (hG_indep : ∀ M Ms', G (k.insertNth M Ms') = G (k.insertNth (fun _ _ ↦ 0) Ms'))
    (hstep : ∀ Ms' : Fin T' → Fin S → Fin m → ℝ,
      ∫ M : Fin S → Fin m → ℝ, F (k.insertNth M Ms') ∂(stepMaskMeasure S m ξ) ≤
        G (k.insertNth (fun _ _ ↦ 0) Ms')) :
    ∫ Ms, F Ms ∂(maskSeqMeasure (T' + 1) S m ξ) ≤
      ∫ Ms, G Ms ∂(maskSeqMeasure (T' + 1) S m ξ) := by
  let μ₀ := stepMaskMeasure S m ξ
  let μ' : Measure (Fin T' → Fin S → Fin m → ℝ) := Measure.pi fun _ : Fin T' ↦ μ₀
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ Fin S → Fin m → ℝ) k).symm
  have he_eq : ∀ q : (Fin S → Fin m → ℝ) × (Fin T' → Fin S → Fin m → ℝ),
      e q = k.insertNth q.1 q.2 := fun _ ↦ rfl
  have hmp : MeasurePreserving e (μ₀.prod μ') (maskSeqMeasure (T' + 1) S m ξ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) ↦ μ₀) k).symm
  have hF_prod : Integrable (fun q : (Fin S → Fin m → ℝ) × (Fin T' → Fin S → Fin m → ℝ) ↦
      F (k.insertNth q.1 q.2)) (μ₀.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
  have hG_prod : Integrable (fun q : (Fin S → Fin m → ℝ) × (Fin T' → Fin S → Fin m → ℝ) ↦
      G (k.insertNth q.1 q.2)) (μ₀.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  have hF_eq : ∫ Ms, F Ms ∂(maskSeqMeasure (T' + 1) S m ξ) =
      ∫ Ms', (∫ M, F (k.insertNth M Ms') ∂μ₀) ∂μ' := by
    rw [← hmp.integral_comp' F]
    simp_rw [he_eq]
    exact integral_prod_symm _ hF_prod
  have hG_eq : ∫ Ms, G Ms ∂(maskSeqMeasure (T' + 1) S m ξ) =
      ∫ Ms', G (k.insertNth (fun _ _ ↦ 0) Ms') ∂μ' := by
    rw [← hmp.integral_comp' G]
    simp_rw [he_eq]
    rw [integral_prod_symm _ hG_prod]
    refine integral_congr_ae (ae_of_all _ fun Ms' ↦ ?_)
    have hconst : (fun M ↦ G (k.insertNth M Ms')) = fun _ ↦ G (k.insertNth (fun _ _ ↦ 0) Ms') :=
      funext fun M ↦ hG_indep M Ms'
    dsimp only
    rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hG'_int : Integrable (fun Ms' : Fin T' → Fin S → Fin m → ℝ ↦
      G (k.insertNth (fun _ _ ↦ 0) Ms')) μ' := by
    have h1 := hG_prod.integral_prod_right
    have heq : (fun Ms' : Fin T' → Fin S → Fin m → ℝ ↦ ∫ M, G (k.insertNth M Ms') ∂μ₀) =
        fun Ms' ↦ G (k.insertNth (fun _ _ ↦ 0) Ms') := by
      funext Ms'
      have hc : (fun M ↦ G (k.insertNth M Ms')) = fun _ ↦ G (k.insertNth (fun _ _ ↦ 0) Ms') :=
        funext fun M ↦ hG_indep M Ms'
      rw [hc, integral_const, smul_eq_mul, probReal_univ, one_mul]
    rwa [heq] at h1
  rw [hF_eq, hG_eq]
  exact integral_mono hF_prod.integral_prod_right hG'_int hstep

theorem integrable_indicator_of_ae_bound {T S m : ℕ} (ξ : I)
    {E : Set (Fin T → Fin S → Fin m → ℝ)} (hE : MeasurableSet E)
    {f : (Fin T → Fin S → Fin m → ℝ) → ℝ} (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B)
    (hae : ∀ᵐ Ms ∂(maskSeqMeasure T S m ξ), Ms ∈ E → |f Ms| ≤ B) :
    Integrable (E.indicator f) (maskSeqMeasure T S m ξ) := by
  refine Integrable.of_bound (hf.indicator hE).aestronglyMeasurable B ?_
  filter_upwards [hae] with Ms hMs
  by_cases hmem : Ms ∈ E
  · simp [hmem, Real.norm_eq_abs, hMs hmem]
  · simp [hmem, hB]

lemma integrable_norm_sq_aggSurrogateGrad' {n S m p d : ℕ} (ξ : I)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W r‖ ^ 2)
      (stepMaskMeasure S m ξ) := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin p, |a r j| *
    ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) * ‖X i j‖
  refine Integrable.of_bound
    ((measurable_aggSurrogateGrad a X y W r).norm.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_aggSurrogateGrad_le_univ_of_isBinaryMask hM a X y W r) 2

lemma integrable_trajBallEvent_mseLoss {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t_e t_w : ℕ} (ht : t_w ≤ t_e) :
    Integrable ((trajBallEvent T S η a X y W₀ δ R t_e).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w)))
      (maskSeqMeasure T S m ξ) := by
  let B : ℝ := (Real.sqrt n * |(ξ : ℝ)| * Real.sqrt m * (R / 2) +
    ‖predVec (ξ : ℝ) a X W₀ - y‖) ^ 2
  have hm_f : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      mseLoss (ξ : ℝ) a X y (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w)) := by
    simp only [mseLoss_def]
    exact ((measurable_predVec_of_measurable (ξ : ℝ) a X
      (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t_w)).sub_const y).norm.pow_const 2
  refine integrable_indicator_of_ae_bound ξ (measurableSet_trajBallEvent T S η a X y W₀ δ R t_e)
    hm_f B (sq_nonneg _) (ae_of_all _ fun Ms hMs ↦ ?_)
  rw [mseLoss_def, abs_of_nonneg (sq_nonneg _)]
  have hW_ball : ∀ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r -
      W₀ r‖ ≤ R / 2 := hMs t_w ht
  have hfrob : weightsFrobNorm (fun r ↦
      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r) ≤
      Real.sqrt m * (R / 2) := by
    rw [weightsFrobNorm_def, Real.sqrt_le_left (by positivity)]
    calc
      ∑ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r‖ ^ 2
        ≤ ∑ _r : Fin m, (R / 2) ^ 2 := Finset.sum_le_sum fun r _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hW_ball r) 2
      _ = (Real.sqrt m * (R / 2)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hlip := norm_predVec_sub_le (ξ : ℝ) ha hX
    (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) W₀
  have htri : ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) -
      y‖ ≤ Real.sqrt n * |(ξ : ℝ)| * Real.sqrt m * (R / 2) +
      ‖predVec (ξ : ℝ) a X W₀ - y‖ := by
    have heq : predVec (ξ : ℝ) a X
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) - y =
        (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) -
          predVec (ξ : ℝ) a X W₀) + (predVec (ξ : ℝ) a X W₀ - y) := by abel
    rw [heq]
    have hmul : Real.sqrt n * |(ξ : ℝ)| * weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w r - W₀ r) ≤
        Real.sqrt n * |(ξ : ℝ)| * (Real.sqrt m * (R / 2)) :=
      mul_le_mul_of_nonneg_left hfrob (by positivity)
    linarith only [norm_add_le
      (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t_w) -
        predVec (ξ : ℝ) a X W₀)
      (predVec (ξ : ℝ) a X W₀ - y), hlip, hmul]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

lemma integrable_trajBallEvent_mseLoss_succ {n S m p d T' : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hball_eta : |η| * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2)
    {t : ℕ} (ht : t < T' + 1) :
    Integrable ((trajBallEvent (T' + 1) S η a X y W₀ δ R t).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1))))
      (maskSeqMeasure (T' + 1) S m ξ) := by
  let B : ℝ := (Real.sqrt n * |(ξ : ℝ)| * Real.sqrt m * R +
    ‖predVec (ξ : ℝ) a X W₀ - y‖) ^ 2
  have hm_f : Measurable (fun Ms : Fin (T' + 1) → Fin S → Fin m → ℝ ↦
      mseLoss (ξ : ℝ) a X y (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1))) := by
    simp only [mseLoss_def]
    exact ((measurable_predVec_of_measurable (ξ : ℝ) a X
      (measurable_asyncDropFreshTrajectory (T' + 1) η a X y W₀ δ (t + 1))).sub_const
        y).norm.pow_const 2
  refine integrable_indicator_of_ae_bound ξ
    (measurableSet_trajBallEvent (T' + 1) S η a X y W₀ δ R t) hm_f B (sq_nonneg _) ?_
  filter_upwards [ae_isBinaryMask_maskSeqMeasure (T' + 1) S m ξ] with Ms hbin hMs
  rw [mseLoss_def, abs_of_nonneg (sq_nonneg _)]
  have hW_next : ∀ r : Fin m,
      ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1) r - W₀ r‖ ≤ R := by
    intro r
    rw [asyncDropFreshTrajectory]
    refine norm_asyncDropStep_sub_le (extendMasks_of_lt Ms ht ▸ hbin ⟨t, ht⟩) ha hX hC hy hκ
      (fun r' ↦ hMs t le_rfl r')
      (fun r' ↦ (hMs (t - min (δ t) t) (Nat.sub_le _ _) r').trans (by linarith only [hR]))
      hinner hball_eta r
  have hfrob : weightsFrobNorm (fun r ↦
      asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1) r - W₀ r) ≤
      Real.sqrt m * R := by
    rw [weightsFrobNorm_def, Real.sqrt_le_left (by positivity)]
    calc
      ∑ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1) r - W₀ r‖ ^ 2
        ≤ ∑ _r : Fin m, R ^ 2 := Finset.sum_le_sum fun r _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hW_next r) 2
      _ = (Real.sqrt m * R) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hlip := norm_predVec_sub_le (ξ : ℝ) ha hX
    (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1)) W₀
  have htri : ‖predVec (ξ : ℝ) a X
      (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1)) - y‖ ≤
      Real.sqrt n * |(ξ : ℝ)| * Real.sqrt m * R + ‖predVec (ξ : ℝ) a X W₀ - y‖ := by
    have heq : predVec (ξ : ℝ) a X
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1)) - y =
        (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1)) -
          predVec (ξ : ℝ) a X W₀) + (predVec (ξ : ℝ) a X W₀ - y) := by abel
    rw [heq]
    have hmul : Real.sqrt n * |(ξ : ℝ)| * weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1) r - W₀ r) ≤
        Real.sqrt n * |(ξ : ℝ)| * (Real.sqrt m * R) :=
      mul_le_mul_of_nonneg_left hfrob (by positivity)
    linarith only [norm_add_le
      (predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t + 1)) -
        predVec (ξ : ℝ) a X W₀)
      (predVec (ξ : ℝ) a X W₀ - y), hlip, hmul]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

lemma integrable_trajBallEvent_sum_sq_grad {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    {s : ℕ} (hs : s < T) :
    Integrable ((trajBallEvent T S η a X y W₀ δ R s).indicator
        (fun Ms ↦ ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms s) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ ^ 2))
      (maskSeqMeasure T S m ξ) := by
  let B : ℝ := (m : ℝ) * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ^ 2
  have hm_f : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    by_cases hη0 : η = 0
    · have hconst_g : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r) := by
        simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
        refine (((measurable_filterActiveInd r).comp (measurable_extendMasks T S m s)).div
          ((measurable_filterNormalizer r).comp (measurable_extendMasks T S m s))).smul
            (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        refine ((measurable_maskEntry k r).comp (measurable_extendMasks T S m s)).smul
          (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
            ?_)
        have hm_sub_out : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
            ∑ r' : Fin m, ∑ j' : Fin p, extendMasks Ms s k r' * a r' j' * relu ⟪X i j',
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s) r'⟫) := by
          refine Finset.measurable_sum Finset.univ fun r' _ ↦
            Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
          have hm_rel : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ relu ⟪X i j',
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s) r'⟫) :=
            ((continuous_id.max continuous_const).comp
              (Continuous.inner continuous_const continuous_id)).measurable.comp
                ((measurable_pi_apply r').comp
                  (measurable_asyncDropFreshTrajectory T η a X y W₀ δ (s - min (δ s) s)))
          exact (((measurable_maskEntry k r').comp (measurable_extendMasks T S m s)).mul_const
            _).mul hm_rel
        have hm_act : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ actInd (X i j)
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s) r)) := by
          simp only [actInd_def]
          exact Measurable.ite
            (measurableSet_le measurable_const ((Continuous.inner continuous_const
              continuous_id).measurable.comp ((measurable_pi_apply r).comp
                (measurable_asyncDropFreshTrajectory T η a X y W₀ δ (s - min (δ s) s)))))
            measurable_const measurable_const
        exact (((hm_sub_out.sub_const _).mul_const _).mul hm_act).smul_const (X i j)
      exact hconst_g.norm.pow_const 2
    · have hm_sub : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1) r) :=
        ((measurable_pi_apply r).comp
          (measurable_asyncDropFreshTrajectory T η a X y W₀ δ s)).sub
          ((measurable_pi_apply r).comp
            (measurable_asyncDropFreshTrajectory T η a X y W₀ δ (s + 1)))
      have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r) =
          fun Ms ↦ η⁻¹ • (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1) r) := by
        funext Ms
        have hrec : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1) =
            asyncDropStep η (extendMasks Ms s) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s)
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) := by
          rw [asyncDropFreshTrajectory]
        rw [hrec, asyncDropStep_def, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hη0, one_smul]
      have heq_norm : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
          ‖aggSurrogateGrad (extendMasks Ms s) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ ^ 2) =
          fun Ms ↦ ‖η⁻¹ • (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ s r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s + 1) r)‖ ^ 2 := by
        funext Ms; rw [congrFun heq Ms]
      rw [heq_norm]
      exact (hm_sub.const_smul η⁻¹).norm.pow_const 2
  refine integrable_indicator_of_ae_bound ξ
    (measurableSet_trajBallEvent T S η a X y W₀ δ R s) hm_f B (by positivity) ?_
  filter_upwards [ae_isBinaryMask_maskSeqMeasure T S m ξ] with Ms hbin hMs
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    ∑ r : Fin m, ‖aggSurrogateGrad (extendMasks Ms s) a X y
        (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (s - min (δ s) s)) r‖ ^ 2
      ≤ ∑ _r : Fin m, (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact norm_aggSurrogateGrad_det_le_of_isBinaryMask
            (extendMasks_of_lt Ms hs ▸ hbin ⟨s, hs⟩) ha hX hC hy hκ
            (fun r' ↦ (hMs (s - min (δ s) s) (Nat.sub_le _ _) r').trans (by linarith only [hR]))
            hinner r
    _ = B := by simp [B]

lemma integrable_trajBallEvent_weightsFrobNorm_sq_sub {n S m p d T : ℕ} (ξ : I) (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (δ : ℕ → ℕ)
    {R : ℝ} {t s_e : ℕ} (ht : t ≤ s_e) :
    Integrable ((trajBallEvent T S η a X y W₀ δ R s_e).indicator
        (fun Ms ↦ weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2))
      (maskSeqMeasure T S m ξ) := by
  have hm_f : Measurable (fun Ms : Fin T → Fin S → Fin m → ℝ ↦
      weightsFrobNorm (fun r ↦
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2) := by
    have heq : (fun Ms : Fin T → Fin S → Fin m → ℝ ↦ weightsFrobNorm (fun r ↦
          asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r) ^ 2) =
        fun Ms ↦ ∑ r : Fin m,
          ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
            asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ^ 2 :=
      funext fun Ms ↦ weightsFrobNorm_sq _
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (((measurable_pi_apply r).comp
        (measurable_asyncDropFreshTrajectory T η a X y W₀ δ (t - min (δ t) t))).sub
        ((measurable_pi_apply r).comp
          (measurable_asyncDropFreshTrajectory T η a X y W₀ δ t))).norm.pow_const 2
  refine integrable_indicator_of_ae_bound ξ
    (measurableSet_trajBallEvent T S η a X y W₀ δ R s_e) hm_f ((m : ℝ) * R ^ 2) (by positivity)
    (ae_of_all _ fun Ms hMs ↦ ?_)
  rw [abs_of_nonneg (sq_nonneg _), weightsFrobNorm_sq]
  calc
    ∑ r : Fin m, ‖asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
        asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r‖ ^ 2
      ≤ ∑ _r : Fin m, R ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h1 := hMs (t - min (δ t) t) ((Nat.sub_le _ _).trans ht) r
          have h2 := hMs t ht r
          have heq : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
              asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r =
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ (t - min (δ t) t) r -
                W₀ r) -
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ t r - W₀ r) := by abel
          rw [heq]
          exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
    _ = (m : ℝ) * R ^ 2 := by simp

end

end Papers.arxiv_2210_16105
