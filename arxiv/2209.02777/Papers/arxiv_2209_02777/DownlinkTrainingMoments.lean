module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.ChannelMoments

/-!
# Downlink Training, Channel Estimation, and Data Moments

This module derives the exact first- and second-order moments of the processed downlink pilot
observation `\breve{y}_{dp, k}`, the downlink MMSE effective channel estimate `d̂_{kk}`, the
downlink estimation error `d̃_{kk}`, and the time-varying effective downlink channels `d_{kk'}[n]`,
establishing Equations `(8)`–`(9)`, `(41)`, `(43)`, and `(45)` of Anand–Murthy–Chopra
(`arXiv:2209.02777v1`).

## Main declarations

- **Poly-2 integrability & uncorrelatedness**: `isPoly2Mode_dlNoiseVec`,
  `isPoly2Mode_dlPilotProcessed`, `isPoly2Mode_effChannelEst`, `isPoly2Mode_effChannelErr`,
  `integral_dlNoiseVec_mul_conj`, `integral_effChannel_mul_conj_dlNoiseVec`,
  `integral_agingInnovEff_mul_conj_effChannel`, `integral_agingInnovEff_mul_conj_dlNoiseVec`.
- **Downlink training & MMSE estimation moments (Equations `(9)`, `(41)`, `(45)`)**:
  `integral_dlPilotProcessed`, `integral_effChannelEst`, `integral_effChannelErr`,
  `integral_effChannelErr_mul_conj_effChannelEst`, `integral_normSq_effChannelEst`,
  `integral_normSq_effChannelErr`, `dlGainEstVar_nonneg`, `dlGainEstVar_le_effChannelVar`.
- **Time-varying channel second moments (Equation `(43)`)**: `integral_normSq_effChannelAt_eq`,
  `integral_normSq_effChannelAt_self`, `integral_agingInnovEff_mul_conj_effChannelEst`,
  `integral_agingInnovEff_mul_conj_effChannelErr`.

## Source correspondence

- `main.tex`:
  - Section II-B: downlink pilot
    correlation `\breve{y}_{dp, k}`, MMSE estimate `d̂_{kk}`, and orthogonality of `d̃_{kk}`
    and `d̂_{kk}`.
  - Appendix A: closed-form second moments `𝔼[|d̂_{kk}|^2]`, `𝔼[|d_{kk'}[n]|^2]`,
    and `𝔼[|d̃_{kk}|^2]`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2209_02777

namespace CellFreeNetwork

/-! ### 1. Degree-2 Membership and Cross-Orthogonality Lemmas -/

private lemma pilotInner_symm_eq_zero {n : ℕ} {u v : Fin n → ℂ}
    (h : pilotInner u v = 0) : pilotInner v u = 0 := by
  have h2 := congrArg (starRingEnd ℂ) h
  rw [map_zero, pilotInner_conj_symm, starRingEnd_self_apply] at h2
  exact h2

lemma isPoly2Mode_dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (t : Fin τDp) :
    IsPoly2Mode (fun ω ↦ net.dlNoiseVec k ω t) :=
  IsPoly2Mode.linear (net.isLinearMode_dlNoiseVec k t).choose_spec

lemma dlPilotProcessed_eq_sum {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.dlPilotProcessed k =
      fun ω ↦
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          (∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) *
            net.effChannel k k' ω) +
        ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t := by
  ext ω
  rw [dlPilotProcessed_def, net.dlPilotReceive_mulVec_pilotDp k ω]
  congr 1
  · have hmul : ∀ a b c : ℂ, a * b + a * c = a * (b + c) := fun a b c ↦ (mul_add a b c).symm
    rw [hmul, ← mul_one (net.effChannel k k ω)]
    conv_lhs => rhs; lhs; rw [← net.pilotDp_norm_sq k]
    rw [Finset.add_sum_erase Finset.univ
      (fun k' ↦ net.effChannel k k' ω * pilotInner (net.pilotDp k') (net.pilotDp k))
      (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun k' _ ↦ mul_comm _ _
  · simp only [dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

lemma isPoly2Mode_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    IsPoly2Mode (net.dlPilotProcessed k) := by
  rw [net.dlPilotProcessed_eq_sum]
  exact IsPoly2Mode.add
    (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun k' _ ↦
      isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')))
    (isPoly2Mode_sum Finset.univ fun t _ ↦
      isPoly2Mode_const_mul _ (net.isPoly2Mode_dlNoiseVec k t))

private lemma effChannelEst_eq_affine {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.effChannelEst k =
      fun ω ↦
        ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) +
          ((Real.sqrt (τDp * net.snrDp) *
            (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
              net.largeScaleFading m k) /
            (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
              (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
                Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) : ℝ) : ℂ) *
            (net.dlPilotProcessed k ω - ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
              ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) *
                net.estVarUp m k : ℝ) : ℂ)) :=
  funext (net.effChannelEst_def k)

lemma isPoly2Mode_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    IsPoly2Mode (net.effChannelEst k) := by
  rw [net.effChannelEst_eq_affine k]
  exact IsPoly2Mode.add (IsPoly2Mode.const _)
    (isPoly2Mode_const_mul _ (isPoly2Mode_sub (net.isPoly2Mode_dlPilotProcessed k)
      (IsPoly2Mode.const _)))

lemma isPoly2Mode_effChannelErr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    IsPoly2Mode (net.effChannelErr k) := by
  have h1 : net.effChannelErr k = fun ω ↦ net.effChannel k k ω - net.effChannelEst k ω :=
    funext (net.effChannelErr_def k)
  rw [h1]
  exact isPoly2Mode_sub (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannelEst k)

/-- Downlink pilot noise has zero mean: `𝔼[w_{dp, k, t}] = 0`. -/
@[simp]
theorem integral_dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (t : Fin τDp) :
    ∫ ω, net.dlNoiseVec k ω t ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  simp [dlNoiseVec_apply, integral_stdMode]

/-- Downlink pilot noise is i.i.d. unit-variance:
`𝔼[w_{dp, k, t} w_{dp, k', t'}^*] = 1` if `(k, t) = (k', t')` and `0` otherwise. -/
theorem integral_dlNoiseVec_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (t t' : Fin τDp) :
    ∫ ω, net.dlNoiseVec k ω t * starRingEnd ℂ (net.dlNoiseVec k' ω t')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = if k = k' ∧ t = t' then 1 else 0 := by
  simp only [dlNoiseVec_apply, integral_stdMode_mul_conj]
  by_cases h : k = k' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := h
    have hidx : (CellFreeNoiseIdx.dlNoise k t : CellFreeNoiseIdx M L K τUp τDp τDd) =
        CellFreeNoiseIdx.dlNoise k t := rfl
    have hself : k = k ∧ t = t := ⟨rfl, rfl⟩
    rw [ite_eq_left hidx, ite_eq_left hself]
  · have hidx : (CellFreeNoiseIdx.dlNoise k t : CellFreeNoiseIdx M L K τUp τDp τDd) ≠
        CellFreeNoiseIdx.dlNoise k' t' := by
      intro eq
      obtain ⟨rfl, rfl⟩ := CellFreeNoiseIdx.dlNoise.inj eq
      exact h ⟨rfl, rfl⟩
    rw [ite_eq_right hidx, ite_eq_right h]

/-- Effective downlink channels and downlink pilot noise are uncorrelated:
`𝔼[d_{kk₁} w_{dp, k₂, t}^*] = 0`. -/
theorem integral_effChannel_mul_conj_dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k₁ k₂ : Fin K) (t : Fin τDp) :
    ∫ ω, net.effChannel k k₁ ω * starRingEnd ℂ (net.dlNoiseVec k₂ ω t)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.effChannel k k₁) (fun ω ↦ net.dlNoiseVec k₂ ω t) = 0
  have hm_poly : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k₁) : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k₁ ω l)) :=
    fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
        (net.isLinearMode_channelEstUp m k₁ l).choose_spec)
  have hl_poly : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode (fun ω ↦ net.channelVecZero m k ω l *
        starRingEnd ℂ (net.channelEstUp m k₁ ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
      (net.isLinearMode_channelEstUp m k₁ l).choose_spec
  have h1 : net.effChannel k k₁ =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k₁) : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k₁ ω l) :=
    funext (net.effChannel_def k k₁)
  rw [h1, cfInner_sum_left Finset.univ hm_poly (net.isPoly2Mode_dlNoiseVec k₂ t)]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [cfInner_const_mul_left,
    cfInner_sum_left Finset.univ (hl_poly m) (net.isPoly2Mode_dlNoiseVec k₂ t)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
  exact (net.isLinearMode_channelVecZero m k l).choose_spec.cfInner_quad_linear
    (net.isLinearMode_channelEstUp m k₁ l).choose_spec
    (net.isLinearMode_dlNoiseVec k₂ t).choose_spec

/-- Channel-aging innovations and effective downlink channels are uncorrelated:
`𝔼[z_{k₁k₁'}[n] d_{k₂k₂'}^*] = 0`. -/
theorem integral_agingInnovEff_mul_conj_effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k₁ k₁' k₂ k₂' : Fin K) (n : ℕ) :
    ∫ ω, net.agingInnovEff k₁ k₁' n ω * starRingEnd ℂ (net.effChannel k₂ k₂' ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.agingInnovEff k₁ k₁' n) (net.effChannel k₂ k₂') = 0
  have hz_poly : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k₁') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k₁ n ω l * starRingEnd ℂ (net.channelEstUp m k₁' ω l)) :=
    fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_innovVec m k₁ n l).choose_spec
        (net.isLinearMode_channelEstUp m k₁' l).choose_spec)
  have hd_poly : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k₂') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k₂ ω l * starRingEnd ℂ (net.channelEstUp m k₂' ω l)) :=
    fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k₂ l).choose_spec
        (net.isLinearMode_channelEstUp m k₂' l).choose_spec)
  have h1 : net.agingInnovEff k₁ k₁' n =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k₁') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k₁ n ω l * starRingEnd ℂ (net.channelEstUp m k₁' ω l) :=
    funext (net.agingInnovEff_def k₁ k₁' n)
  have h2 : net.effChannel k₂ k₂' =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k₂') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k₂ ω l * starRingEnd ℂ (net.channelEstUp m k₂' ω l) :=
    funext (net.effChannel_def k₂ k₂')
  rw [h1, h2, cfInner_sum_left Finset.univ hz_poly (isPoly2Mode_sum Finset.univ hd_poly)]
  refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
  rw [cfInner_sum_right Finset.univ (hz_poly m₁ (Finset.mem_univ m₁)) hd_poly]
  refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
  rw [cfInner_const_mul_left, cfInner_const_mul_right,
    cfInner_sum_left Finset.univ (fun l₁ _ ↦ IsPoly2Mode.quad
      (net.isLinearMode_innovVec m₁ k₁ n l₁).choose_spec
      (net.isLinearMode_channelEstUp m₁ k₁' l₁).choose_spec)
      (isPoly2Mode_sum Finset.univ fun l₂ _ ↦ IsPoly2Mode.quad
        (net.isLinearMode_channelVecZero m₂ k₂ l₂).choose_spec
        (net.isLinearMode_channelEstUp m₂ k₂' l₂).choose_spec)]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l₁ _ ↦ ?_))
  rw [cfInner_sum_right Finset.univ (IsPoly2Mode.quad
    (net.isLinearMode_innovVec m₁ k₁ n l₁).choose_spec
    (net.isLinearMode_channelEstUp m₁ k₁' l₁).choose_spec) fun l₂ _ ↦ IsPoly2Mode.quad
      (net.isLinearMode_channelVecZero m₂ k₂ l₂).choose_spec
      (net.isLinearMode_channelEstUp m₂ k₂' l₂).choose_spec]
  refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
  rw [(net.isLinearMode_innovVec m₁ k₁ n l₁).choose_spec.cfInner_quad_quad
    (net.isLinearMode_channelEstUp m₁ k₁' l₁).choose_spec
    (net.isLinearMode_channelVecZero m₂ k₂ l₂).choose_spec
    (net.isLinearMode_channelEstUp m₂ k₂' l₂).choose_spec]
  have ha : cfInner (fun ω ↦ net.innovVec m₁ k₁ n ω l₁)
      (fun ω ↦ net.channelVecZero m₂ k₂ ω l₂) = 0 := by
    rw [cfInner_conj_symm, cfInner_def, net.integral_channelVecZero_mul_conj_innovVec, map_zero]
  have hb : cfInner (fun ω ↦ net.innovVec m₁ k₁ n ω l₁)
      (fun ω ↦ net.channelEstUp m₁ k₁' ω l₁) = 0 :=
    net.integral_innovVec_mul_conj_channelEstUp m₁ m₁ k₁ k₁' n l₁ l₁
  rw [ha, hb, zero_mul, zero_mul, add_zero]

/-- Channel-aging innovations and downlink pilot noise are uncorrelated:
`𝔼[z_{kk'}[n] w_{dp, k₂, t}^*] = 0`. -/
theorem integral_agingInnovEff_mul_conj_dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' k₂ : Fin K) (n : ℕ) (t : Fin τDp) :
    ∫ ω, net.agingInnovEff k k' n ω * starRingEnd ℂ (net.dlNoiseVec k₂ ω t)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.agingInnovEff k k' n) (fun ω ↦ net.dlNoiseVec k₂ ω t) = 0
  have h1 : net.agingInnovEff k k' n =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.agingInnovEff_def k k' n)
  rw [h1, cfInner_sum_left Finset.univ (fun m _ ↦ isPoly2Mode_const_mul _
    (isPoly2Mode_sum Finset.univ fun l _ ↦ IsPoly2Mode.quad
      (net.isLinearMode_innovVec m k n l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec))
    (net.isPoly2Mode_dlNoiseVec k₂ t)]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [cfInner_const_mul_left, cfInner_sum_left Finset.univ (fun l _ ↦ IsPoly2Mode.quad
    (net.isLinearMode_innovVec m k n l).choose_spec
    (net.isLinearMode_channelEstUp m k' l).choose_spec) (net.isPoly2Mode_dlNoiseVec k₂ t)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
  exact (net.isLinearMode_innovVec m k n l).choose_spec.cfInner_quad_linear
    (net.isLinearMode_channelEstUp m k' l).choose_spec
    (net.isLinearMode_dlNoiseVec k₂ t).choose_spec

/-! ### 2. Downlink Training Observations and MMSE Channel Estimation Moments -/

lemma effChannel_mean_mul_pilotDp_eq_zero_of_ne {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    {k k' : Fin K} (hkk' : k' ≠ k) :
    (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
      pilotInner (net.pilotDp k') (net.pilotDp k) = 0 := by
  rw [net.integral_effChannel k k']
  rcases hphi.2 k k' with hup | hup
  · rw [pilotInner_symm_eq_zero (hdisj k' k hkk' hup.symm), mul_zero]
  · rw [hup, mul_zero, zero_mul]

/-- Mean of the correlated downlink pilot observation `\breve{y}_{dp, k}` under orthogonal
uplink pilots and disjoint pilot pairs:
`𝔼[\breve{y}_{dp, k}] = √(τ_dp E_dp) ∑_m L √(η_{mk}) γ_{mk}`. -/
@[simp]
theorem integral_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.dlPilotProcessed k ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((Real.sqrt (τDp * net.snrDp) *
        ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
  have h1 : net.dlPilotProcessed k =
      fun ω ↦
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          (∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) *
            net.effChannel k k' ω) +
        ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t :=
    net.dlPilotProcessed_eq_sum k
  have hsig_int : Integrable
      (fun ω ↦ ∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) *
        net.effChannel k k' ω) (cellFreeMeasure M L K τUp τDp τDd) :=
    (isPoly2Mode_sum Finset.univ fun k' _ ↦
      isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')).integrable
  have hnoi_int : Integrable (fun ω ↦ ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t)
      (cellFreeMeasure M L K τUp τDp τDd) :=
    (isPoly2Mode_sum Finset.univ fun t _ ↦
      isPoly2Mode_const_mul _ (net.isPoly2Mode_dlNoiseVec k t)).integrable
  rw [h1, integral_add (hsig_int.const_mul _) hnoi_int, integral_const_mul,
    integral_finsetSum Finset.univ fun k' _ ↦
      (isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')).integrable,
    integral_finsetSum Finset.univ fun t _ ↦
      (isPoly2Mode_const_mul _ (net.isPoly2Mode_dlNoiseVec k t)).integrable]
  simp_rw [integral_const_mul, net.integral_dlNoiseVec, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hoff : (∑ k' ∈ Finset.univ.erase k,
      pilotInner (net.pilotDp k') (net.pilotDp k) *
        ∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    rw [mul_comm, net.effChannel_mean_mul_pilotDp_eq_zero_of_ne hphi hdisj
      (Finset.mem_erase.mp hk').1]
  rw [hoff, add_zero, net.pilotDp_norm_sq k, one_mul, net.integral_effChannel_self]
  push_cast
  rfl

/-- Unbiasedness of the downlink MMSE effective channel estimate `d̂_{kk}`:
`𝔼[d̂_{kk}] = ∑_m L √(η_{mk}) γ_{mk}`. -/
@[simp]
theorem integral_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.effChannelEst k ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
  have hint : ∫ ω, net.effChannelEst k ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      cfInner (net.effChannelEst k) (fun _ ↦ 1) := by
    simp [cfInner_def]
  rw [hint, net.effChannelEst_eq_affine k,
    cfInner_add_left (IsPoly2Mode.const _) (isPoly2Mode_const_mul _
      (isPoly2Mode_sub (net.isPoly2Mode_dlPilotProcessed k) (IsPoly2Mode.const _)))
      (IsPoly2Mode.const _),
    cfInner_const_mul_left,
    cfInner_sub_left (net.isPoly2Mode_dlPilotProcessed k) (IsPoly2Mode.const _)
      (IsPoly2Mode.const _)]
  have hyp1 : cfInner (net.dlPilotProcessed k)
      (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) =
      ((Real.sqrt (τDp * net.snrDp) *
        ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
    rw [cfInner_def]
    simp only [map_one, mul_one, net.integral_dlPilotProcessed hphi hdisj k]
  have hcc1 : ∀ z : ℂ, cfInner (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ z)
      (fun _ ↦ 1) = z := fun z ↦ by
    rw [cfInner_def]; simp
  rw [hcc1, hyp1, hcc1]
  push_cast
  ring

/-- Downlink channel estimation error `d̃_{kk}` has zero mean: `𝔼[d̃_{kk}] = 0`. -/
@[simp]
theorem integral_effChannelErr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.effChannelErr k ω ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have h1 : net.effChannelErr k = fun ω ↦ net.effChannel k k ω - net.effChannelEst k ω :=
    funext (net.effChannelErr_def k)
  rw [h1, integral_sub (net.isPoly2Mode_effChannel k k).integrable
      (net.isPoly2Mode_effChannelEst k).integrable,
    net.integral_effChannel_self, net.integral_effChannelEst hphi hdisj, sub_self]

private lemma effChannel_mul_conj_pilotDp_eq_zero_of_ne {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    (k : Fin K) {k₁ k₂ : Fin K} (h12 : k₁ ≠ k₂) :
    pilotInner (net.pilotDp k₁) (net.pilotDp k) *
      starRingEnd ℂ (pilotInner (net.pilotDp k₂) (net.pilotDp k)) *
      (∫ ω, net.effChannel k k₁ ω * starRingEnd ℂ (net.effChannel k k₂ ω)
        ∂(cellFreeMeasure M L K τUp τDp τDd)) = 0 := by
  rcases hpsi.2 k k₁ with hdp1 | hdp1
  · rcases hpsi.2 k k₂ with hdp2 | hdp2
    · have hdp12 : net.pilotDp k₂ = net.pilotDp k₁ := hdp2.trans hdp1.symm
      have hdp_inner : pilotInner (net.pilotDp k₂) (net.pilotDp k₁) = 1 := by
        rw [hdp12, net.pilotDp_norm_sq]
      have hup_zero : pilotInner (net.pilotUp k₂) (net.pilotUp k₁) = 0 := by
        rcases hphi.2 k₁ k₂ with hup | hup
        · exact absurd (hdisj k₁ k₂ h12 hup) (by rw [hdp_inner]; exact one_ne_zero)
        · exact hup
      have hmean12 :
          (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            starRingEnd ℂ (∫ ω, net.effChannel k k₂ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) =
            0 := by
        by_cases h1k : k₁ = k
        · subst h1k
          rw [net.integral_effChannel k₁ k₂, hup_zero, mul_zero, map_zero, mul_zero]
        · have hup1 : pilotInner (net.pilotUp k₁) (net.pilotUp k) = 0 := by
            rcases hphi.2 k k₁ with hup | hup
            · have hdp1_in : pilotInner (net.pilotDp k₁) (net.pilotDp k) = 1 := by
                rw [hdp1, net.pilotDp_norm_sq]
              exact absurd (hdisj k k₁ (fun eq ↦ h1k eq.symm) hup)
                (by rw [hdp1_in]; exact one_ne_zero)
            · exact hup
          rw [net.integral_effChannel k k₁, hup1, mul_zero, zero_mul]
      rw [net.integral_effChannel_mul_conj, hmean12, zero_add]
      have hsum : ∀ m : Fin M,
          ∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
            pilotInner (net.pilotUp j) (net.pilotUp k₁) *
            pilotInner (net.pilotUp k₂) (net.pilotUp j) = 0 := fun m ↦ by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases hphi.2 j k₂ with hjk2 | hjk2
        · have hup21 : pilotInner (net.pilotUp j) (net.pilotUp k₁) = 0 := by
            rw [← hjk2]; exact hup_zero
          rw [hup21, mul_zero, zero_mul]
        · rw [hjk2, mul_zero]
      have hzero_term : (∑ m : Fin M, ((L : ℝ) * Real.sqrt (net.powerControl m k₁) *
          Real.sqrt (net.powerControl m k₂) * net.largeScaleFading m k : ℂ) *
          starRingEnd ℂ (net.mmseCoeffUp m k₁ * net.mmseCoeffUp m k₂ *
            (((τUp * net.snrUp : ℝ) : ℂ) *
              (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
                pilotInner (net.pilotUp j) (net.pilotUp k₁) *
                pilotInner (net.pilotUp k₂) (net.pilotUp j)) +
              pilotInner (net.pilotUp k₂) (net.pilotUp k₁)))) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hsum m, mul_zero, zero_add, hup_zero, mul_zero, map_zero, mul_zero]
      rw [hzero_term, mul_zero]
    · rw [hdp2, map_zero, mul_zero, zero_mul]
  · rw [hdp1, zero_mul, zero_mul]

lemma effChannel_mul_conj_of_disjointPilotDp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    (k k₁ k₂ : Fin K) :
    pilotInner (net.pilotDp k₁) (net.pilotDp k) *
      starRingEnd ℂ (pilotInner (net.pilotDp k₂) (net.pilotDp k)) *
      (∫ ω, net.effChannel k k₁ ω * starRingEnd ℂ (net.effChannel k k₂ ω)
        ∂(cellFreeMeasure M L K τUp τDp τDd)) =
      if k₁ = k₂ then
        ((net.effChannelVar k k₁ *
          Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℝ) : ℂ) +
        (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
          starRingEnd ℂ (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
          (Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℂ)
      else 0 := by
  by_cases h12 : k₁ = k₂
  · subst h12
    rw [ite_eq_left rfl, Complex.mul_conj,
      ← cfInner_def, cfInner_self_eq_integral_normSq, net.integral_normSq_effChannel]
    push_cast
    rw [Complex.mul_conj]
    ring
  · rw [ite_eq_right h12, effChannel_mul_conj_pilotDp_eq_zero_of_ne net hphi hpsi hdisj k h12]

private lemma cfInner_right_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} (hF : IsPoly2Mode F) (k : Fin K) :
    cfInner F (net.dlPilotProcessed k) =
      ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        (∑ k' : Fin K, starRingEnd ℂ (pilotInner (net.pilotDp k') (net.pilotDp k)) *
          cfInner F (net.effChannel k k')) +
      ∑ t : Fin τDp, starRingEnd ℂ (net.pilotDp k t) *
        cfInner F (fun ω ↦ net.dlNoiseVec k ω t) := by
  have hsig : ∀ k' ∈ (Finset.univ : Finset (Fin K)),
      IsPoly2Mode (fun ω ↦ pilotInner (net.pilotDp k') (net.pilotDp k) *
        net.effChannel k k' ω) := fun k' _ ↦
    isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')
  have hnoi : ∀ t ∈ (Finset.univ : Finset (Fin τDp)),
      IsPoly2Mode (fun ω ↦ net.pilotDp k t * net.dlNoiseVec k ω t) := fun t _ ↦
    isPoly2Mode_const_mul _ (net.isPoly2Mode_dlNoiseVec k t)
  rw [net.dlPilotProcessed_eq_sum,
    cfInner_add_right hF (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ hsig))
      (isPoly2Mode_sum Finset.univ hnoi),
    cfInner_const_mul_right, cfInner_sum_right Finset.univ hF hsig,
    cfInner_sum_right Finset.univ hF hnoi, Complex.conj_ofReal]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k' _ ↦ cfInner_const_mul_right _ _ _
  · exact Finset.sum_congr rfl fun t _ ↦ cfInner_const_mul_right _ _ _

/-- Covariance between desired effective channel `d_{kk}` and correlated downlink pilot
observation `\breve{y}_{dp, k}` under orthogonal/disjoint pilot assignment:
`𝔼[d_{kk} \breve{y}_{dp, k}^*] = √(τ_dp E_dp) (ς_{kk} + |𝔼[d_{kk}]|^2)`. -/
theorem integral_effChannel_mul_conj_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.effChannel k k ω * starRingEnd ℂ (net.dlPilotProcessed k ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((Real.sqrt (τDp * net.snrDp) *
        (net.effChannelVar k k +
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) *
            net.estVarUp m k) ^ 2) : ℝ) : ℂ) := by
  change cfInner (net.effChannel k k) (net.dlPilotProcessed k) = _
  rw [net.cfInner_right_dlPilotProcessed (net.isPoly2Mode_effChannel k k) k]
  have hn_zero : (∑ t : Fin τDp, starRingEnd ℂ (net.pilotDp k t) *
      cfInner (net.effChannel k k) (fun ω ↦ net.dlNoiseVec k ω t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [cfInner_def, net.integral_effChannel_mul_conj_dlNoiseVec, mul_zero]
  rw [hn_zero, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hoff : (∑ k' ∈ Finset.univ.erase k,
      starRingEnd ℂ (pilotInner (net.pilotDp k') (net.pilotDp k)) *
        cfInner (net.effChannel k k) (net.effChannel k k')) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hkk' : k ≠ k' := (Finset.mem_erase.mp hk').1.symm
    rw [cfInner_def]
    have hmul : starRingEnd ℂ (pilotInner (net.pilotDp k') (net.pilotDp k)) *
        ∫ ω, net.effChannel k k ω * starRingEnd ℂ (net.effChannel k k' ω)
          ∂(cellFreeMeasure M L K τUp τDp τDd) =
        pilotInner (net.pilotDp k) (net.pilotDp k) *
          starRingEnd ℂ (pilotInner (net.pilotDp k') (net.pilotDp k)) *
          ∫ ω, net.effChannel k k ω * starRingEnd ℂ (net.effChannel k k' ω)
            ∂(cellFreeMeasure M L K τUp τDp τDd) := by
      rw [net.pilotDp_norm_sq k, one_mul]
    rw [hmul, effChannel_mul_conj_pilotDp_eq_zero_of_ne net hphi hpsi hdisj k hkk']
  rw [hoff, add_zero, net.pilotDp_norm_sq k, map_one, one_mul,
    cfInner_self_eq_integral_normSq, net.integral_normSq_effChannel k k,
    net.integral_effChannel_self, Complex.normSq_ofReal, ← sq]
  push_cast
  ring

/-- Second moment of the correlated downlink pilot observation `\breve{y}_{dp, k}` under
orthogonal/disjoint pilot assignment:
`𝔼[|\breve{y}_{dp, k}|^2] = 1 + τ_dp E_dp (∑_m L √(η_{mk}) γ_{mk})^2 +`
`τ_dp E_dp ∑_{k'} ς_{kk'} |ψ_{k'}ᴴ ψ_k|^2`. -/
theorem integral_normSq_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, Complex.normSq (net.dlPilotProcessed k ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      1 + τDp * net.snrDp *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
      τDp * net.snrDp * ∑ k' : Fin K, net.effChannelVar k k' *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq, net.dlPilotProcessed_eq_sum]
  have hsig : ∀ k' ∈ (Finset.univ : Finset (Fin K)),
      IsPoly2Mode (fun ω ↦ pilotInner (net.pilotDp k') (net.pilotDp k) *
        net.effChannel k k' ω) := fun k' _ ↦
    isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')
  have hnoi : ∀ t ∈ (Finset.univ : Finset (Fin τDp)),
      IsPoly2Mode (fun ω ↦ net.pilotDp k t * net.dlNoiseVec k ω t) := fun t _ ↦
    isPoly2Mode_const_mul _ (net.isPoly2Mode_dlNoiseVec k t)
  have hS : IsPoly2Mode (fun ω ↦ ∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) *
      net.effChannel k k' ω) := isPoly2Mode_sum Finset.univ hsig
  have hN : IsPoly2Mode (fun ω ↦ ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t) :=
    isPoly2Mode_sum Finset.univ hnoi
  rw [cfInner_add_left (isPoly2Mode_const_mul _ hS) hN
      (IsPoly2Mode.add (isPoly2Mode_const_mul _ hS) hN),
    cfInner_add_right (isPoly2Mode_const_mul _ hS) (isPoly2Mode_const_mul _ hS) hN,
    cfInner_add_right hN (isPoly2Mode_const_mul _ hS) hN]
  have hcross : cfInner
      (fun ω ↦ ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        ∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) * net.effChannel k k' ω)
      (fun ω ↦ ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t) = 0 := by
    rw [cfInner_const_mul_left, cfInner_sum_left Finset.univ hsig hN]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k' _ ↦ ?_)
    rw [cfInner_const_mul_left,
      cfInner_sum_right Finset.univ (net.isPoly2Mode_effChannel k k') hnoi]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ ?_)
    rw [cfInner_const_mul_right, cfInner_def, net.integral_effChannel_mul_conj_dlNoiseVec, mul_zero]
  have hcross' : cfInner
      (fun ω ↦ ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t)
      (fun ω ↦ ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        ∑ k' : Fin K, pilotInner (net.pilotDp k') (net.pilotDp k) * net.effChannel k k' ω) = 0 := by
    rw [cfInner_conj_symm, hcross, map_zero]
  rw [hcross, hcross', add_zero, zero_add]
  have hNN : cfInner
      (fun ω ↦ ∑ t : Fin τDp, net.pilotDp k t * net.dlNoiseVec k ω t)
      (fun ω ↦ ∑ t' : Fin τDp, net.pilotDp k t' * net.dlNoiseVec k ω t') = 1 := by
    rw [cfInner_sum_left Finset.univ hnoi hN]
    simp_rw [cfInner_sum_right Finset.univ (hnoi _ (Finset.mem_univ _)) hnoi,
      cfInner_const_mul_left, cfInner_const_mul_right, cfInner_def,
      net.integral_dlNoiseVec_mul_conj]
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    simp_rw [mul_comm (net.pilotDp k _)]
    rw [← pilotInner_def, net.pilotDp_norm_sq k]
  have hSS : cfInner
      (fun ω ↦ ∑ k₁ : Fin K, pilotInner (net.pilotDp k₁) (net.pilotDp k) *
        net.effChannel k k₁ ω)
      (fun ω ↦ ∑ k₂ : Fin K, pilotInner (net.pilotDp k₂) (net.pilotDp k) *
        net.effChannel k k₂ ω) =
      ((∑ k' : Fin K, net.effChannelVar k k' *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) : ℝ) : ℂ) +
        ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) *
          net.estVarUp m k : ℝ) : ℂ) ^ 2 := by
    rw [cfInner_sum_left Finset.univ hsig hS]
    simp_rw [cfInner_sum_right Finset.univ (hsig _ (Finset.mem_univ _)) hsig,
      cfInner_const_mul_left, cfInner_const_mul_right, cfInner_def,
      ← mul_assoc, net.effChannel_mul_conj_of_disjointPilotDp hphi hpsi hdisj k]
    have hdiag : ∀ k₁ : Fin K,
        (∑ k₂ : Fin K, if k₁ = k₂ then
          ((net.effChannelVar k k₁ *
            Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℝ) : ℂ) +
          (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            starRingEnd ℂ (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            (Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℂ)
        else 0) =
          ((net.effChannelVar k k₁ *
            Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℝ) : ℂ) +
          (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            starRingEnd ℂ (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            (Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℂ) := fun k₁ ↦ by
      have hsub : ∀ k₂ : Fin K,
          (if k₁ = k₂ then
            ((net.effChannelVar k k₁ *
              Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℝ) : ℂ) +
            (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
              starRingEnd ℂ (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
              (Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℂ)
          else 0) =
            if k₂ = k₁ then
              ((net.effChannelVar k k₁ *
                Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℝ) : ℂ) +
              (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
                starRingEnd ℂ (∫ ω, net.effChannel k k₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
                (Complex.normSq (pilotInner (net.pilotDp k₁) (net.pilotDp k)) : ℂ)
            else 0 := fun k₂ ↦ by simp only [eq_comm]
      rw [Finset.sum_congr rfl fun k₂ _ ↦ hsub k₂, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun k₁ _ ↦ hdiag k₁, Finset.sum_add_distrib]
    congr 1
    · push_cast; rfl
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hoff2 : (∑ x ∈ Finset.univ.erase k,
          (∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            starRingEnd ℂ (∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            (Complex.normSq (pilotInner (net.pilotDp x) (net.pilotDp k)) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hzero1 := net.effChannel_mean_mul_pilotDp_eq_zero_of_ne hphi hdisj
          (Finset.mem_erase.mp hx).1
        have hnorm : ((Complex.normSq (pilotInner (net.pilotDp x) (net.pilotDp k)) : ℝ) : ℂ) =
            pilotInner (net.pilotDp x) (net.pilotDp k) *
              starRingEnd ℂ (pilotInner (net.pilotDp x) (net.pilotDp k)) :=
          (Complex.mul_conj _).symm
        rw [hnorm]
        calc (∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
              starRingEnd ℂ (∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
              (pilotInner (net.pilotDp x) (net.pilotDp k) *
                starRingEnd ℂ (pilotInner (net.pilotDp x) (net.pilotDp k)))
            = ((∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
                pilotInner (net.pilotDp x) (net.pilotDp k)) *
              starRingEnd ℂ ((∫ ω, net.effChannel k x ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
                pilotInner (net.pilotDp x) (net.pilotDp k)) := by
                rw [map_mul]; ring
          _ = 0 := by rw [hzero1, map_zero, mul_zero]
      rw [hoff2, add_zero, net.pilotDp_norm_sq k, Complex.normSq_one, Complex.ofReal_one, mul_one,
        net.integral_effChannel_self, Complex.conj_ofReal, ← sq]
  rw [cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal, hNN, hSS]
  have hsq_dp : ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
      ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) = ((τDp * net.snrDp : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le)]
  have hreal :
      ((1 : ℝ) + (τDp * net.snrDp) *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
        (τDp * net.snrDp) * ∑ k' : Fin K, net.effChannelVar k k' *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) =
        (τDp * net.snrDp) *
          ((∑ k' : Fin K, net.effChannelVar k k' *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) +
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) *
            net.estVarUp m k) ^ 2) + 1 := by ring
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  push_cast at hcast ⊢
  rw [← mul_assoc _ ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ), hsq_dp]
  push_cast
  exact hcast.symm

private lemma dlGainEstVar_denom_pos {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    0 < 1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
      (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) := by
  have hsum : 0 ≤ ∑ m : Fin M, ∑ k' : Fin K,
      (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) := by
    refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k' _ ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg L)
      (net.powerControl_nonneg m k')) (net.estVarUp_nonneg m k'))
      (net.largeScaleFading_pos m k).le) (Complex.normSq_nonneg _)
  have hprod : 0 ≤ (τDp : ℝ) * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
      (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le) hsum
  linarith

private lemma sum_effChannelVar_mul_normSq_pilotDp_eq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    (∑ k' : Fin K, net.effChannelVar k k' *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) =
      ∑ m : Fin M, ∑ k' : Fin K,
        (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) := by
  simp_rw [effChannelVar_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- Nonnegativity of the downlink channel estimation variance `κ_k ≥ 0`. -/
theorem dlGainEstVar_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    0 ≤ net.dlGainEstVar k := by
  rw [dlGainEstVar_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le) (sq_nonneg _))
    (net.dlGainEstVar_denom_pos k).le

/-- The downlink channel estimation variance never exceeds the effective channel variance:
`κ_k ≤ ς_{kk}`. -/
theorem dlGainEstVar_le_effChannelVar {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.dlGainEstVar k ≤ net.effChannelVar k k := by
  rw [dlGainEstVar_def]
  set s0 := net.effChannelVar k k
  have hs0 : 0 ≤ s0 := net.effChannelVar_nonneg k k
  have hs0_def : (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
      net.largeScaleFading m k) = s0 := rfl
  have hden : 1 + τDp * net.snrDp * s0 ≤
      1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
        (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) := by
    rw [← net.sum_effChannelVar_mul_normSq_pilotDp_eq k,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), net.pilotDp_norm_sq k,
      Complex.normSq_one, mul_one]
    have hrest : 0 ≤ ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) :=
      Finset.sum_nonneg fun k' _ ↦
        mul_nonneg (net.effChannelVar_nonneg k k') (Complex.normSq_nonneg _)
    have hmul : (τDp : ℝ) * net.snrDp * s0 ≤ (τDp : ℝ) * net.snrDp *
        (s0 + ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrest)
        (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le)
    linarith
  rw [hs0_def, div_le_iff₀ (net.dlGainEstVar_denom_pos k)]
  calc τDp * net.snrDp * s0 ^ 2
      = s0 * (τDp * net.snrDp * s0) := by ring
    _ ≤ s0 * (1 + τDp * net.snrDp * s0) := by nlinarith
    _ ≤ s0 * (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
          (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) :=
        mul_le_mul_of_nonneg_left hden hs0

/-- Equation `(41)` /  of `arXiv:2209.02777v1`: second moment of the
downlink MMSE effective channel estimate `d̂_{kk}`:
`𝔼[|d̂_{kk}|^2] = (∑_m L √(η_{mk}) γ_{mk})^2 + κ_k`. -/
theorem integral_normSq_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, Complex.normSq (net.effChannelEst k ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
        net.dlGainEstVar k := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq]
  set m0 : ℝ := ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k
  set s0 : ℝ := net.effChannelVar k k
  set a0 : ℝ := Real.sqrt (τDp * net.snrDp)
  set d0 : ℝ := 1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
    (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
      Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))
  set c0 : ℝ := a0 * s0 / d0
  have hd0_pos : 0 < d0 := net.dlGainEstVar_denom_pos k
  have ha0_sq : a0 * a0 = τDp * net.snrDp :=
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le)
  have hest_eq : net.effChannelEst k =
      fun ω ↦ ((((1 - c0 * a0) * m0 : ℝ) : ℂ) * (1 : ℂ)) +
        (c0 : ℂ) * net.dlPilotProcessed k ω := by
    ext ω
    rw [effChannelEst_def]
    change (m0 : ℂ) + (c0 : ℂ) * (net.dlPilotProcessed k ω - (a0 : ℂ) * (m0 : ℂ)) = _
    push_cast
    ring
  rw [hest_eq]
  have hS := net.isPoly2Mode_dlPilotProcessed k
  have h1S : IsPoly2Mode (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) :=
    IsPoly2Mode.const 1
  rw [cfInner_add_left (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ hS)
      (IsPoly2Mode.add (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ hS)),
    cfInner_add_right (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _ hS),
    cfInner_add_right (isPoly2Mode_const_mul _ hS) (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _ hS)]
  simp only [cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
  have hcc : cfInner (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) (fun _ ↦ 1) = 1 := by
    rw [cfInner_def]
    simp
  have hcY : cfInner (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ))
      (net.dlPilotProcessed k) = ((a0 * m0 : ℝ) : ℂ) := by
    rw [cfInner_def]
    simp only [one_mul, integral_conj, net.integral_dlPilotProcessed hphi hdisj k,
      Complex.conj_ofReal]
    rfl
  have hYc : cfInner (net.dlPilotProcessed k)
      (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) = ((a0 * m0 : ℝ) : ℂ) := by
    rw [cfInner_conj_symm, hcY, Complex.conj_ofReal]
  have hYY : cfInner (net.dlPilotProcessed k) (net.dlPilotProcessed k) =
      ((a0 * a0 * m0 ^ 2 + d0 : ℝ) : ℂ) := by
    rw [cfInner_self_eq_integral_normSq, net.integral_normSq_dlPilotProcessed hphi hpsi hdisj k]
    have hd0_eq : (∑ k' : Fin K, net.effChannelVar k k' *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) =
        ∑ m : Fin M, ∑ k' : Fin K,
          (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) :=
      net.sum_effChannelVar_mul_normSq_pilotDp_eq k
    exact_mod_cast (by
      simp only [d0, hd0_eq, ← ha0_sq]
      ring :
        1 + (τDp * net.snrDp) * m0 ^ 2 +
          (τDp * net.snrDp) * ∑ k' : Fin K, net.effChannelVar k k' *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)) =
          a0 * a0 * m0 ^ 2 + d0)
  rw [hcc, hcY, hYc, hYY]
  have halg : ((1 - c0 * a0) * m0) * (((1 - c0 * a0) * m0) * 1) +
      c0 * (((1 - c0 * a0) * m0) * (a0 * m0)) +
      (((1 - c0 * a0) * m0) * (c0 * (a0 * m0)) +
      c0 * (c0 * (a0 * a0 * m0 ^ 2 + d0))) =
      m0 ^ 2 + net.dlGainEstVar k := by
    rw [dlGainEstVar_def]
    have hc_sq : c0 * (c0 * d0) = τDp * net.snrDp * s0 ^ 2 / d0 := by
      simp only [c0]
      rw [← ha0_sq]
      field_simp [hd0_pos.ne']
    calc ((1 - c0 * a0) * m0) * (((1 - c0 * a0) * m0) * 1) +
          c0 * (((1 - c0 * a0) * m0) * (a0 * m0)) +
          (((1 - c0 * a0) * m0) * (c0 * (a0 * m0)) +
          c0 * (c0 * (a0 * a0 * m0 ^ 2 + d0)))
        = ((1 - c0 * a0) + c0 * a0) ^ 2 * m0 ^ 2 + c0 * (c0 * d0) := by ring
      _ = 1 ^ 2 * m0 ^ 2 + c0 * (c0 * d0) := by rw [sub_add_cancel]
      _ = m0 ^ 2 + (τDp * net.snrDp * s0 ^ 2 / d0) := by rw [one_pow, one_mul, hc_sq]
  exact_mod_cast halg

/-- Exact MMSE cross-moment between `d_{kk}` and `d̂_{kk}`:
`𝔼[d_{kk} d̂_{kk}^*] = (∑_m L √(η_{mk}) γ_{mk})^2 + κ_k`. -/
theorem integral_effChannel_self_mul_conj_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.effChannel k k ω * starRingEnd ℂ (net.effChannelEst k ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
        net.dlGainEstVar k : ℝ) : ℂ) := by
  change cfInner (net.effChannel k k) (net.effChannelEst k) = _
  set m0 : ℝ := ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k
  set s0 : ℝ := net.effChannelVar k k
  set a0 : ℝ := Real.sqrt (τDp * net.snrDp)
  set d0 : ℝ := 1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
    (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
      Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))
  set c0 : ℝ := a0 * s0 / d0
  have hd0_pos : 0 < d0 := net.dlGainEstVar_denom_pos k
  have ha0_sq : a0 * a0 = τDp * net.snrDp :=
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le)
  have hest_eq : net.effChannelEst k =
      fun ω ↦ ((((1 - c0 * a0) * m0 : ℝ) : ℂ) * (1 : ℂ)) +
        (c0 : ℂ) * net.dlPilotProcessed k ω := by
    ext ω
    rw [effChannelEst_def]
    change (m0 : ℂ) + (c0 : ℂ) * (net.dlPilotProcessed k ω - (a0 : ℂ) * (m0 : ℂ)) = _
    push_cast
    ring
  have h1S : IsPoly2Mode (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) :=
    IsPoly2Mode.const 1
  rw [hest_eq,
    cfInner_add_right (net.isPoly2Mode_effChannel k k) (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _ (net.isPoly2Mode_dlPilotProcessed k)),
    cfInner_const_mul_right, cfInner_const_mul_right, Complex.conj_ofReal]
  have hd1 : cfInner (net.effChannel k k)
      (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) = (m0 : ℂ) := by
    rw [cfInner_def]
    simp only [map_one, mul_one]
    exact net.integral_effChannel_self k
  have hdY : cfInner (net.effChannel k k) (net.dlPilotProcessed k) =
      ((a0 * (s0 + m0 ^ 2) : ℝ) : ℂ) :=
    net.integral_effChannel_mul_conj_dlPilotProcessed hphi hpsi hdisj k
  rw [hd1, hdY]
  have halg : (1 - c0 * a0) * m0 * m0 + c0 * (a0 * (s0 + m0 ^ 2)) =
      m0 ^ 2 + net.dlGainEstVar k := by
    rw [dlGainEstVar_def]
    have hc_prod : c0 * a0 * s0 = τDp * net.snrDp * s0 ^ 2 / d0 := by
      simp only [c0]
      rw [← ha0_sq]
      field_simp [hd0_pos.ne']
    calc (1 - c0 * a0) * m0 * m0 + c0 * (a0 * (s0 + m0 ^ 2))
        = ((1 - c0 * a0) + c0 * a0) * m0 ^ 2 + c0 * a0 * s0 := by ring
      _ = 1 * m0 ^ 2 + c0 * a0 * s0 := by rw [sub_add_cancel]
      _ = m0 ^ 2 + (τDp * net.snrDp * s0 ^ 2 / d0) := by rw [one_mul, hc_prod]
  rw [Complex.conj_ofReal]
  exact_mod_cast halg

/-- Downlink MMSE orthogonality principle: `𝔼[d̃_{kk} d̂_{kk}^*] = 0`. -/
theorem integral_effChannelErr_mul_conj_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, net.effChannelErr k ω * starRingEnd ℂ (net.effChannelEst k ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.effChannelErr k) (net.effChannelEst k) = 0
  have h1 : net.effChannelErr k = fun ω ↦ net.effChannel k k ω - net.effChannelEst k ω :=
    funext (net.effChannelErr_def k)
  rw [h1, cfInner_sub_left (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannelEst k)
      (net.isPoly2Mode_effChannelEst k),
    cfInner_def (net.effChannel k k),
    net.integral_effChannel_self_mul_conj_effChannelEst hphi hpsi hdisj k,
    cfInner_self_eq_integral_normSq,
    net.integral_normSq_effChannelEst hphi hpsi hdisj k, sub_self]

/-- Equation `(45)` /  of `arXiv:2209.02777v1`: variance / second moment
of the downlink channel estimation error `d̃_{kk}`:
`𝔼[|d̃_{kk}|^2] = ς_{kk} - κ_k`. -/
theorem integral_normSq_effChannelErr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp) (k : Fin K) :
    ∫ ω, Complex.normSq (net.effChannelErr k ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k - net.dlGainEstVar k := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq]
  have h1 : net.effChannelErr k = fun ω ↦ net.effChannel k k ω - net.effChannelEst k ω :=
    funext (net.effChannelErr_def k)
  have horth : cfInner (net.effChannelEst k) (net.effChannelErr k) = 0 := by
    rw [cfInner_conj_symm, cfInner_def,
      net.integral_effChannelErr_mul_conj_effChannelEst hphi hpsi hdisj k, map_zero]
  rw [h1, cfInner_sub_left (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannelEst k)
      (isPoly2Mode_sub (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannelEst k)),
    cfInner_sub_right (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannel k k)
      (net.isPoly2Mode_effChannelEst k),
    ← h1, horth, sub_zero, cfInner_self_eq_integral_normSq, net.integral_normSq_effChannel_self k,
    cfInner_def (net.effChannel k k),
    net.integral_effChannel_self_mul_conj_effChannelEst hphi hpsi hdisj k]
  push_cast
  ring

/-- Channel-aging effective innovations are uncorrelated with the downlink channel estimate
`d̂_{kk}`:
`𝔼[z_{k₁k₁'}[n] d̂_{kk}^*] = 0`. -/
theorem integral_agingInnovEff_mul_conj_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k₁ k₁' k : Fin K) (n : ℕ) :
    ∫ ω, net.agingInnovEff k₁ k₁' n ω * starRingEnd ℂ (net.effChannelEst k ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.agingInnovEff k₁ k₁' n) (net.effChannelEst k) = 0
  have hz_const : ∀ c : ℂ, cfInner (net.agingInnovEff k₁ k₁' n) (fun _ ↦ c) = 0 := fun c ↦ by
    rw [cfInner_def]
    simp_rw [integral_mul_const, net.integral_agingInnovEff, zero_mul]
  have hz_yp : cfInner (net.agingInnovEff k₁ k₁' n) (net.dlPilotProcessed k) = 0 := by
    rw [net.cfInner_right_dlPilotProcessed (net.isPoly2Mode_agingInnovEff k₁ k₁' n) k]
    have hs0 : (∑ k' : Fin K, starRingEnd ℂ (pilotInner (net.pilotDp k') (net.pilotDp k)) *
        cfInner (net.agingInnovEff k₁ k₁' n) (net.effChannel k k')) = 0 := by
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [cfInner_def, net.integral_agingInnovEff_mul_conj_effChannel, mul_zero]
    have hn0 : (∑ t : Fin τDp, starRingEnd ℂ (net.pilotDp k t) *
        cfInner (net.agingInnovEff k₁ k₁' n) (fun ω ↦ net.dlNoiseVec k ω t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [cfInner_def, net.integral_agingInnovEff_mul_conj_dlNoiseVec, mul_zero]
    rw [hs0, hn0, mul_zero, add_zero]
  rw [net.effChannelEst_eq_affine k,
    cfInner_add_right (net.isPoly2Mode_agingInnovEff k₁ k₁' n) (IsPoly2Mode.const _)
      (isPoly2Mode_const_mul _ (isPoly2Mode_sub (net.isPoly2Mode_dlPilotProcessed k)
        (IsPoly2Mode.const _))),
    hz_const, cfInner_const_mul_right,
    cfInner_sub_right (net.isPoly2Mode_agingInnovEff k₁ k₁' n)
      (net.isPoly2Mode_dlPilotProcessed k) (IsPoly2Mode.const _),
    hz_yp, hz_const, sub_zero, mul_zero, add_zero]

/-- Channel-aging effective innovations are uncorrelated with the downlink estimation error
`d̃_{kk}`:
`𝔼[z_{k₁k₁'}[n] d̃_{kk}^*] = 0`. -/
theorem integral_agingInnovEff_mul_conj_effChannelErr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k₁ k₁' k : Fin K) (n : ℕ) :
    ∫ ω, net.agingInnovEff k₁ k₁' n ω * starRingEnd ℂ (net.effChannelErr k ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  change cfInner (net.agingInnovEff k₁ k₁' n) (net.effChannelErr k) = 0
  have h1 : net.effChannelErr k = fun ω ↦ net.effChannel k k ω - net.effChannelEst k ω :=
    funext (net.effChannelErr_def k)
  rw [h1, cfInner_sub_right (net.isPoly2Mode_agingInnovEff k₁ k₁' n)
      (net.isPoly2Mode_effChannel k k) (net.isPoly2Mode_effChannelEst k),
    cfInner_def (net.agingInnovEff k₁ k₁' n) (net.effChannel k k),
    net.integral_agingInnovEff_mul_conj_effChannel,
    cfInner_def (net.agingInnovEff k₁ k₁' n) (net.effChannelEst k),
    net.integral_agingInnovEff_mul_conj_effChannelEst, sub_zero]

/-! ### 3. Time-Varying Effective Downlink Channel Second Moments -/

/-- Equation `(43)` /  of `arXiv:2209.02777v1`: closed-form second moment
of the time-varying effective downlink channel `d_{kk'}[n]` for `n < τUp + τDp + τDd`:
`𝔼[|d_{kk'}[n]|^2] = ς_{kk'} +`
`ρ_k^2[n] (∑_m L √(η_{mk'}) γ_{mk'} (β_{mk} / β_{mk'}))^2 |φ_{k'}ᴴ φ_k|^2`. -/
theorem integral_normSq_effChannelAt_eq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (net.effChannelAt k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k' +
        (net.jakesCorr k n) ^ 2 *
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
          Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k)) := by
  rw [net.integral_normSq_effChannelAt k k' hn, net.integral_effChannel k k',
    Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
  ring

/-- Second moment of the desired time-varying channel `d_{kk}[n]`:
`𝔼[|d_{kk}[n]|^2] = ς_{kk} + ρ_k^2[n] (∑_m L √(η_{mk}) γ_{mk})^2`. -/
@[simp]
theorem integral_normSq_effChannelAt_self {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (net.effChannelAt k k n ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k +
        (net.jakesCorr k n) ^ 2 *
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 := by
  rw [net.integral_normSq_effChannelAt k k hn, net.integral_effChannel_self k,
    Complex.normSq_ofReal, ← sq]
  ring

end CellFreeNetwork

end Papers.arxiv_2209_02777
