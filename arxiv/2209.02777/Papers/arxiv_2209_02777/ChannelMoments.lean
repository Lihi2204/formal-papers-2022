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

public import Papers.arxiv_2209_02777.WickGaussian

/-!
# Channel, Uplink Estimation, Pilot Power, and Effective Channel Moments

This module derives the exact first- and second-order moments of initial channels, Jakes
channel-aging innovations, uplink MMSE channel estimates, downlink pilot transmit energy, and
time-varying effective downlink channels on `cellFreeMeasure`.

## Main declarations

- **Uplink estimation & downlink pilot energy**: `integral_channelVecZero_mul_conj`,
  `integral_innovVec_mul_conj`, `integral_channelVec_mul_conj`, `integral_channelEstUp_mul_conj`,
  `integral_channelEstUp_mul_conj_self`, `integral_channelErrUp_mul_conj_channelEstUp`,
  `integral_channelErrUp_mul_conj`, `integral_dlPilotTx_antenna_normSq`.
- **Effective downlink channel moments**: `effChannelVar`, `effChannelVar_def`,
  `effChannelVar_nonneg`, `integral_effChannel`, `integral_effChannel_self`,
  `integral_agingInnovEff`, `integral_effChannelAt`, `integral_effChannelAt_self`,
  `integral_normSq_agingInnovEff`, `integral_effChannel_mul_conj`, `integral_normSq_effChannel`,
  `integral_normSq_effChannel_self`, `integral_normSq_effChannelAt`.

## Source correspondence

- `main.tex`:
  - Section II (, ,
    , Equations `(15)`–`(16)`):
    uplink MMSE channel estimation error variance, downlink pilot transmit energy, and effective
    downlink channel mean and variance.
  - Appendix A (, Equations `(43)`–`(46)`): second moments of
    effective downlink channels `d_{kk'}[n]` and channel-aging innovations `z_{kk'}[n]`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Nat Real

namespace Papers.arxiv_2209_02777

namespace CellFreeNetwork

lemma isLinearMode_channelVecZero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (l : Fin L) :
    ∃ c, IsLinearMode (fun ω ↦ net.channelVecZero m k ω l) c := by
  refine ⟨_, isLinearMode_const_mul _ (isLinearMode_stdMode (CellFreeNoiseIdx.initChannel m k l))⟩

lemma isLinearMode_innovVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ) (l : Fin L) :
    ∃ c, IsLinearMode (fun ω ↦ net.innovVec m k n ω l) c := by
  by_cases hn : n < τUp + τDp + τDd
  · have heq : (fun ω ↦ net.innovVec m k n ω l) =
        fun ω ↦ ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω := by
      ext ω; simp [innovVec_apply, hn]
    rw [heq]
    exact ⟨_, isLinearMode_const_mul _
      (isLinearMode_stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩))⟩
  · have heq : (fun ω ↦ net.innovVec m k n ω l) = fun _ ↦ 0 := by
      ext ω; simp [innovVec_apply, hn]
    rw [heq]
    exact ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

lemma isLinearMode_ulNoiseMatrix {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (l : Fin L) (t : Fin τUp) :
    ∃ c, IsLinearMode (fun ω ↦ _net.ulNoiseMatrix m ω l t) c :=
  ⟨_, isLinearMode_stdMode (CellFreeNoiseIdx.ulNoise m l t)⟩

lemma isLinearMode_dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (t : Fin τDp) :
    ∃ c, IsLinearMode (fun ω ↦ _net.dlNoiseVec k ω t) c :=
  ⟨_, isLinearMode_stdMode (CellFreeNoiseIdx.dlNoise k t)⟩

private lemma channelEstUp_eq_sum {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (l : Fin L) :
    (fun ω ↦ net.channelEstUp m k ω l) =
      fun ω ↦ (net.mmseCoeffUp m k : ℂ) *
        (((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ j : Fin K, pilotInner (net.pilotUp j) (net.pilotUp k) *
            net.channelVecZero m j ω l) +
          ∑ t : Fin τUp, net.pilotUp k t * net.ulNoiseMatrix m ω l t) := by
  ext ω
  rw [channelEstUp_apply, ulPilotProcessed_apply,
    congrFun (net.ulReceivePilot_mulVec_pilotUp m k ω) l]
  congr 1
  congr 1
  · have hmul : ∀ a b c : ℂ, a * b + a * c = a * (b + c) := fun a b c ↦ (mul_add a b c).symm
    rw [hmul, ← mul_one (net.channelVecZero m k ω l)]
    conv_lhs => rhs; lhs; rw [← net.pilotUp_norm_sq k]
    rw [Finset.add_sum_erase Finset.univ
      (fun j ↦ net.channelVecZero m j ω l * pilotInner (net.pilotUp j) (net.pilotUp k))
      (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

lemma isLinearMode_channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (l : Fin L) :
    ∃ c, IsLinearMode (fun ω ↦ net.channelEstUp m k ω l) c := by
  rw [net.channelEstUp_eq_sum]
  refine ⟨_, isLinearMode_const_mul _ (isLinearMode_add
    (isLinearMode_const_mul _ (isLinearMode_sum Finset.univ fun j _ ↦
      isLinearMode_const_mul _ (net.isLinearMode_channelVecZero m j l).choose_spec))
    (isLinearMode_sum Finset.univ fun t _ ↦
      isLinearMode_const_mul _ (net.isLinearMode_ulNoiseMatrix m l t).choose_spec))⟩

/-- Covariance of initial channels:
`𝔼[g_{mk}[0]_l g_{m'k'}[0]_{l'}^*] = β_{mk}` if `(m, k, l) = (m', k', l')` and `0` otherwise. -/
theorem integral_channelVecZero_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelVecZero m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ k = k' ∧ l = l' then (net.largeScaleFading m k : ℂ) else 0 := by
  have h1 : (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelVecZero m' k' ω l')) =
      fun ω ↦ (((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
        ((Real.sqrt (net.largeScaleFading m' k') : ℝ) : ℂ)) *
        (stdMode (CellFreeNoiseIdx.initChannel m k l) ω *
          starRingEnd ℂ (stdMode (CellFreeNoiseIdx.initChannel m' k' l') ω)) := by
    ext ω
    simp only [channelVecZero_apply, smallScaleChannel_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [h1, integral_const_mul, integral_stdMode_mul_conj]
  by_cases h : m = m' ∧ k = k' ∧ l = l'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have hidx : (CellFreeNoiseIdx.initChannel m k l : CellFreeNoiseIdx M L K τUp τDp τDd) =
        CellFreeNoiseIdx.initChannel m k l := rfl
    have hself : m = m ∧ k = k ∧ l = l := ⟨rfl, rfl, rfl⟩
    rw [ite_eq_left hself, ite_eq_left hidx, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (net.largeScaleFading_pos m k).le]
  · have hidx : (CellFreeNoiseIdx.initChannel m k l : CellFreeNoiseIdx M L K τUp τDp τDd) ≠
        CellFreeNoiseIdx.initChannel m' k' l' := by
      intro heq
      obtain ⟨rfl, rfl, rfl⟩ := CellFreeNoiseIdx.initChannel.inj heq
      exact h ⟨rfl, rfl, rfl⟩
    rw [ite_eq_right h, ite_eq_right hidx, mul_zero]

/-- Covariance of channel-aging innovations for `n, n' < τUp + τDp + τDd`. -/
theorem integral_innovVec_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) {n n' : ℕ}
    (hn : n < τUp + τDp + τDd) (hn' : n' < τUp + τDp + τDd) (l l' : Fin L) :
    ∫ ω, net.innovVec m k n ω l * starRingEnd ℂ (net.innovVec m' k' n' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ k = k' ∧ n = n' ∧ l = l' then (net.largeScaleFading m k : ℂ) else 0 := by
  have h1 : (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.innovVec m' k' n' ω l')) =
      fun ω ↦ (((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
        ((Real.sqrt (net.largeScaleFading m' k') : ℝ) : ℂ)) *
        (stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω *
          starRingEnd ℂ (stdMode (CellFreeNoiseIdx.agingInnov m' k' l' ⟨n', hn'⟩) ω)) := by
    ext ω
    simp only [innovVec_apply, hn, hn', dite_eq_left, map_mul, Complex.conj_ofReal]
    ring
  rw [h1, integral_const_mul, integral_stdMode_mul_conj]
  by_cases h : m = m' ∧ k = k' ∧ n = n' ∧ l = l'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hidx : (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩ :
        CellFreeNoiseIdx M L K τUp τDp τDd) =
        CellFreeNoiseIdx.agingInnov m k l ⟨n, hn'⟩ := rfl
    have hself : m = m ∧ k = k ∧ n = n ∧ l = l := ⟨rfl, rfl, rfl, rfl⟩
    rw [ite_eq_left hself, ite_eq_left hidx, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (net.largeScaleFading_pos m k).le]
  · have hidx : (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩ :
        CellFreeNoiseIdx M L K τUp τDp τDd) ≠
        CellFreeNoiseIdx.agingInnov m' k' l' ⟨n', hn'⟩ := by
      intro heq
      obtain ⟨rfl, rfl, rfl, hfin⟩ := CellFreeNoiseIdx.agingInnov.inj heq
      have : n = n' := congrArg Fin.val hfin
      exact h ⟨rfl, rfl, this, rfl⟩
    rw [ite_eq_right h, ite_eq_right hidx, mul_zero]

/-- Initial channels and channel-aging innovations are uncorrelated:
`𝔼[g_{mk}[0]_l z_{m'k'}[n]_{l'}^*] = 0`. -/
theorem integral_channelVecZero_mul_conj_innovVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) (n : ℕ) (l l' : Fin L) :
    ∫ ω, net.channelVecZero m k ω l * starRingEnd ℂ (net.innovVec m' k' n ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  by_cases hn : n < τUp + τDp + τDd
  · have h1 : (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.innovVec m' k' n ω l')) =
        fun ω ↦ (((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          ((Real.sqrt (net.largeScaleFading m' k') : ℝ) : ℂ)) *
          (stdMode (CellFreeNoiseIdx.initChannel m k l) ω *
            starRingEnd ℂ (stdMode (CellFreeNoiseIdx.agingInnov m' k' l' ⟨n, hn⟩) ω)) := by
      ext ω
      simp only [channelVecZero_apply, smallScaleChannel_apply, innovVec_apply, hn,
        dite_eq_left, map_mul, Complex.conj_ofReal]
      ring
    rw [h1, integral_const_mul, integral_stdMode_mul_conj]
    simp
  · simp [innovVec_apply, hn]

/-- Covariance of time-varying propagation channels at symbol index `n < τUp + τDp + τDd`:
`𝔼[g_{mk}[n]_l g_{m'k'}[n]_{l'}^*] = β_{mk}` if `(m, k, l) = (m', k', l')` and `0` otherwise. -/
theorem integral_channelVec_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) (l l' : Fin L) :
    ∫ ω, net.channelVec m k n ω l * starRingEnd ℂ (net.channelVec m' k' n ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ k = k' ∧ l = l' then (net.largeScaleFading m k : ℂ) else 0 := by
  have h00 := (net.isLinearMode_channelVecZero m k l).choose_spec
  have h01 := (net.isLinearMode_channelVecZero m' k' l').choose_spec
  have hi0 := (net.isLinearMode_innovVec m k n l).choose_spec
  have hi1 := (net.isLinearMode_innovVec m' k' n l').choose_spec
  have h1 : (fun ω ↦ net.channelVec m k n ω l * starRingEnd ℂ (net.channelVec m' k' n ω l')) =
      fun ω ↦
        ((net.jakesCorr k n : ℂ) * (net.jakesCorr k' n : ℂ)) *
          (net.channelVecZero m k ω l * starRingEnd ℂ (net.channelVecZero m' k' ω l')) +
        ((net.jakesCorr k n : ℂ) * (net.jakesInnov k' n : ℂ)) *
          (net.channelVecZero m k ω l * starRingEnd ℂ (net.innovVec m' k' n ω l')) +
        ((net.jakesInnov k n : ℂ) * (net.jakesCorr k' n : ℂ)) *
          (net.innovVec m k n ω l * starRingEnd ℂ (net.channelVecZero m' k' ω l')) +
        ((net.jakesInnov k n : ℂ) * (net.jakesInnov k' n : ℂ)) *
          (net.innovVec m k n ω l * starRingEnd ℂ (net.innovVec m' k' n ω l')) := by
    ext ω
    simp only [channelVec_apply, map_add, map_mul, Complex.conj_ofReal]
    ring
  rw [h1]
  erw [integral_add
      ((((h00.integrable_mul_conj h01).const_mul _).add
        ((h00.integrable_mul_conj hi1).const_mul _)).add
        ((hi0.integrable_mul_conj h01).const_mul _))
      ((hi0.integrable_mul_conj hi1).const_mul _),
    integral_add
      (((h00.integrable_mul_conj h01).const_mul _).add
        ((h00.integrable_mul_conj hi1).const_mul _))
      ((hi0.integrable_mul_conj h01).const_mul _),
    integral_add
      ((h00.integrable_mul_conj h01).const_mul _)
      ((h00.integrable_mul_conj hi1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    net.integral_channelVecZero_mul_conj, net.integral_channelVecZero_mul_conj_innovVec,
    net.integral_innovVec_mul_conj m m' k k' hn hn l l']
  have hcross : ∫ ω, net.innovVec m k n ω l * starRingEnd ℂ (net.channelVecZero m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
    change cfInner (fun ω ↦ net.innovVec m k n ω l) (fun ω ↦ net.channelVecZero m' k' ω l') = 0
    rw [cfInner_conj_symm, cfInner_def, net.integral_channelVecZero_mul_conj_innovVec, map_zero]
  rw [hcross, mul_zero, mul_zero, add_zero, add_zero]
  by_cases h : m = m' ∧ k = k' ∧ l = l'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have hself3 : m = m ∧ k = k ∧ l = l := ⟨rfl, rfl, rfl⟩
    have hself4 : m = m ∧ k = k ∧ n = n ∧ l = l := ⟨rfl, rfl, rfl, rfl⟩
    rw [ite_eq_left hself3, ite_eq_left hself4]
    have hsq := congrArg (fun x : ℝ ↦ (x : ℂ)) (net.jakesCorr_sq_add_jakesInnov_sq k n)
    push_cast at hsq ⊢
    calc ((net.jakesCorr k n : ℂ) * (net.jakesCorr k n : ℂ)) * (net.largeScaleFading m k : ℂ) +
          ((net.jakesInnov k n : ℂ) * (net.jakesInnov k n : ℂ)) * (net.largeScaleFading m k : ℂ)
        = ((net.jakesCorr k n : ℂ) ^ 2 + (net.jakesInnov k n : ℂ) ^ 2) *
            (net.largeScaleFading m k : ℂ) := by ring
      _ = 1 * (net.largeScaleFading m k : ℂ) := by rw [hsq]
      _ = (net.largeScaleFading m k : ℂ) := one_mul _
  · have h4 : ¬ (m = m' ∧ k = k' ∧ n = n ∧ l = l') := fun ⟨a, b, _, c⟩ ↦ h ⟨a, b, c⟩
    rw [ite_eq_right h, ite_eq_right h4, mul_zero, mul_zero, add_zero]

/-- Cross-covariance between initial channel `g_{mk}[0]_l` and uplink MMSE estimate
`ĝ_{m'k'}_{l'}`: `√(τ_up E_up) c_{m'k'} β_{mk} (φ_kᴴ φ_{k'})` if `(m, l) = (m', l')`
and `0` otherwise. -/
theorem integral_channelVecZero_mul_conj_channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ l = l' then
        ((Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' *
          net.largeScaleFading m k : ℝ) : ℂ) * pilotInner (net.pilotUp k') (net.pilotUp k)
      else 0 := by
  change cfInner (fun ω ↦ net.channelVecZero m k ω l) (fun ω ↦ net.channelEstUp m' k' ω l') = _
  have hcz := IsPoly2Mode.linear (net.isLinearMode_channelVecZero m k l).choose_spec
  have hcj : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      IsPoly2Mode (fun ω ↦ pilotInner (net.pilotUp j) (net.pilotUp k') *
        net.channelVecZero m' j ω l') := fun j _ ↦
    isPoly2Mode_const_mul _ (IsPoly2Mode.linear
      (net.isLinearMode_channelVecZero m' j l').choose_spec)
  have hct : ∀ t ∈ (Finset.univ : Finset (Fin τUp)),
      IsPoly2Mode (fun ω ↦ net.pilotUp k' t * net.ulNoiseMatrix m' ω l' t) := fun t _ ↦
    isPoly2Mode_const_mul _ (IsPoly2Mode.linear
      (net.isLinearMode_ulNoiseMatrix m' l' t).choose_spec)
  rw [net.channelEstUp_eq_sum m' k' l', cfInner_const_mul_right, Complex.conj_ofReal,
    cfInner_add_right hcz (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ hcj))
      (isPoly2Mode_sum Finset.univ hct),
    cfInner_const_mul_right, Complex.conj_ofReal, cfInner_sum_right Finset.univ hcz hcj,
    cfInner_sum_right Finset.univ hcz hct]
  have hnoise : (∑ t : Fin τUp, cfInner (fun ω ↦ net.channelVecZero m k ω l)
      (fun ω ↦ net.pilotUp k' t * net.ulNoiseMatrix m' ω l' t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [cfInner_const_mul_right, cfInner_def]
    have hz : (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.ulNoiseMatrix m' ω l' t)) =
        fun ω ↦ ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          (stdMode (CellFreeNoiseIdx.initChannel m k l) ω *
            starRingEnd ℂ (stdMode (CellFreeNoiseIdx.ulNoise m' l' t) ω)) := by
      ext ω; simp [channelVecZero_apply, smallScaleChannel_apply, ulNoiseMatrix_apply, mul_assoc]
    rw [hz, integral_const_mul, integral_stdMode_mul_conj]
    simp
  rw [hnoise, add_zero]
  simp_rw [cfInner_const_mul_right, ← pilotInner_conj_symm,
    cfInner_def (fun ω ↦ net.channelVecZero m k ω l),
    net.integral_channelVecZero_mul_conj]
  by_cases hml : m = m' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hml
    rw [ite_eq_left ⟨rfl, rfl⟩]
    have hj_term : ∀ j : Fin K,
        pilotInner (net.pilotUp k') (net.pilotUp j) *
          (if m = m ∧ k = j ∧ l = l then (net.largeScaleFading m k : ℂ) else 0) =
          if j = k then
            pilotInner (net.pilotUp k') (net.pilotUp k) * (net.largeScaleFading m k : ℂ)
          else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : ¬ (m = m ∧ k = j ∧ l = l) := fun ⟨_, hk, _⟩ ↦ hjk hk.symm
        rw [ite_eq_right hne, mul_zero, ite_eq_right hjk]
    rw [Finset.sum_congr rfl fun j _ ↦ hj_term j, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    push_cast
    ring
  · rw [ite_eq_right hml]
    have hzero : (∑ j : Fin K, pilotInner (net.pilotUp k') (net.pilotUp j) *
        (if m = m' ∧ k = j ∧ l = l' then (net.largeScaleFading m k : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬ (m = m' ∧ k = j ∧ l = l') := fun ⟨hm, _, hl⟩ ↦ hml ⟨hm, hl⟩
      rw [ite_eq_right hne, mul_zero]
    rw [hzero, mul_zero, mul_zero]

/-- General covariance between uplink MMSE channel estimates `ĝ_{mk}_l` and `ĝ_{m'k'}_{l'}`. -/
theorem integral_channelEstUp_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ l = l' then
        (net.mmseCoeffUp m k : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
          (((τUp * net.snrUp : ℝ) : ℂ) *
            (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
              pilotInner (net.pilotUp j) (net.pilotUp k) *
              pilotInner (net.pilotUp k') (net.pilotUp j)) +
            pilotInner (net.pilotUp k') (net.pilotUp k))
      else 0 := by
  change cfInner (fun ω ↦ net.channelEstUp m k ω l) (fun ω ↦ net.channelEstUp m' k' ω l') = _
  have hcA : ∀ (a : Fin M) (b : Fin K) (c : Fin L),
      IsPoly2Mode (fun ω ↦
        ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ j : Fin K, pilotInner (net.pilotUp j) (net.pilotUp b) *
            net.channelVecZero a j ω c) +
          ∑ t : Fin τUp, net.pilotUp b t * net.ulNoiseMatrix a ω c t) := fun a b c ↦
    IsPoly2Mode.add
      (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun j _ ↦
        isPoly2Mode_const_mul _ (IsPoly2Mode.linear
          (net.isLinearMode_channelVecZero a j c).choose_spec)))
      (isPoly2Mode_sum Finset.univ fun t _ ↦
        isPoly2Mode_const_mul _ (IsPoly2Mode.linear
          (net.isLinearMode_ulNoiseMatrix a c t).choose_spec))
  have hS1 : IsPoly2Mode (fun ω ↦ ∑ j : Fin K,
      pilotInner (net.pilotUp j) (net.pilotUp k) * net.channelVecZero m j ω l) :=
    isPoly2Mode_sum Finset.univ fun j _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_channelVecZero m j l).choose_spec)
  have hS2 : IsPoly2Mode (fun ω ↦ ∑ j' : Fin K,
      pilotInner (net.pilotUp j') (net.pilotUp k') * net.channelVecZero m' j' ω l') :=
    isPoly2Mode_sum Finset.univ fun j' _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_channelVecZero m' j' l').choose_spec)
  have hN1 : IsPoly2Mode (fun ω ↦ ∑ t : Fin τUp,
      net.pilotUp k t * net.ulNoiseMatrix m ω l t) :=
    isPoly2Mode_sum Finset.univ fun t _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_ulNoiseMatrix m l t).choose_spec)
  have hN2 : IsPoly2Mode (fun ω ↦ ∑ t' : Fin τUp,
      net.pilotUp k' t' * net.ulNoiseMatrix m' ω l' t') :=
    isPoly2Mode_sum Finset.univ fun t' _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_ulNoiseMatrix m' l' t').choose_spec)
  rw [net.channelEstUp_eq_sum m k l, net.channelEstUp_eq_sum m' k' l',
    cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal,
    cfInner_add_left (isPoly2Mode_const_mul _ hS1) hN1 (hcA m' k' l'),
    cfInner_add_right (isPoly2Mode_const_mul _ hS1) (isPoly2Mode_const_mul _ hS2) hN2,
    cfInner_add_right hN1 (isPoly2Mode_const_mul _ hS2) hN2]
  have hcross1 : cfInner
      (fun ω ↦ ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
        ∑ j : Fin K, pilotInner (net.pilotUp j) (net.pilotUp k) * net.channelVecZero m j ω l)
      (fun ω ↦ ∑ t' : Fin τUp, net.pilotUp k' t' * net.ulNoiseMatrix m' ω l' t') = 0 := by
    rw [cfInner_const_mul_left, cfInner_sum_left Finset.univ (fun j _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_channelVecZero m j l).choose_spec)) hN2]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [cfInner_const_mul_left, cfInner_sum_right Finset.univ (IsPoly2Mode.linear
      (net.isLinearMode_channelVecZero m j l).choose_spec) fun t' _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_ulNoiseMatrix m' l' t').choose_spec)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t' _ ↦ ?_)
    rw [cfInner_const_mul_right, cfInner_def]
    have hz : (fun ω ↦ net.channelVecZero m j ω l * starRingEnd ℂ (net.ulNoiseMatrix m' ω l' t')) =
        fun ω ↦ ((Real.sqrt (net.largeScaleFading m j) : ℝ) : ℂ) *
          (stdMode (CellFreeNoiseIdx.initChannel m j l) ω *
            starRingEnd ℂ (stdMode (CellFreeNoiseIdx.ulNoise m' l' t') ω)) := by
      ext ω; simp [channelVecZero_apply, smallScaleChannel_apply, ulNoiseMatrix_apply, mul_assoc]
    rw [hz, integral_const_mul, integral_stdMode_mul_conj]
    simp
  have hcross2 : cfInner
      (fun ω ↦ ∑ t : Fin τUp, net.pilotUp k t * net.ulNoiseMatrix m ω l t)
      (fun ω ↦ ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
        ∑ j' : Fin K, pilotInner (net.pilotUp j') (net.pilotUp k') *
          net.channelVecZero m' j' ω l') = 0 := by
    rw [cfInner_const_mul_right, cfInner_sum_left Finset.univ (fun t _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_ulNoiseMatrix m l t).choose_spec)) hS2]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ ?_)
    rw [cfInner_const_mul_left, cfInner_sum_right Finset.univ (IsPoly2Mode.linear
      (net.isLinearMode_ulNoiseMatrix m l t).choose_spec) fun j' _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_channelVecZero m' j' l').choose_spec)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j' _ ↦ ?_)
    rw [cfInner_const_mul_right, cfInner_def]
    have hz : (fun ω ↦ net.ulNoiseMatrix m ω l t * starRingEnd ℂ (net.channelVecZero m' j' ω l')) =
        fun ω ↦ ((Real.sqrt (net.largeScaleFading m' j') : ℝ) : ℂ) *
          (stdMode (CellFreeNoiseIdx.ulNoise m l t) ω *
            starRingEnd ℂ (stdMode (CellFreeNoiseIdx.initChannel m' j' l') ω)) := by
      ext ω
      simp only [channelVecZero_apply, smallScaleChannel_apply, ulNoiseMatrix_apply,
        map_mul, Complex.conj_ofReal]
      ring
    rw [hz, integral_const_mul, integral_stdMode_mul_conj]
    simp
  rw [hcross1, hcross2, add_zero, zero_add, cfInner_const_mul_left, cfInner_const_mul_right,
    Complex.conj_ofReal]
  have hsq_up : ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
      ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) = ((τUp * net.snrUp : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg τUp) net.snrUp_pos.le)]
  have hsig : cfInner
      (fun ω ↦ ∑ j : Fin K, pilotInner (net.pilotUp j) (net.pilotUp k) * net.channelVecZero m j ω l)
      (fun ω ↦ ∑ j' : Fin K,
        pilotInner (net.pilotUp j') (net.pilotUp k') * net.channelVecZero m' j' ω l') =
      if m = m' ∧ l = l' then
        ∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
          pilotInner (net.pilotUp j) (net.pilotUp k) *
          pilotInner (net.pilotUp k') (net.pilotUp j)
      else 0 := by
    rw [cfInner_sum_left Finset.univ (fun j _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_channelVecZero m j l).choose_spec)) hS2]
    simp_rw [cfInner_sum_right Finset.univ (isPoly2Mode_const_mul _ (IsPoly2Mode.linear
      (net.isLinearMode_channelVecZero m _ l).choose_spec))
      (fun j' _ ↦ isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_channelVecZero m' j' l').choose_spec)),
      cfInner_const_mul_left, cfInner_const_mul_right, ← pilotInner_conj_symm,
      cfInner_def (fun ω ↦ net.channelVecZero m _ ω l), net.integral_channelVecZero_mul_conj]
    by_cases hml : m = m' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := hml
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj' : ∀ j' : Fin K,
          pilotInner (net.pilotUp j) (net.pilotUp k) *
            (pilotInner (net.pilotUp k') (net.pilotUp j') *
              if m = m ∧ j = j' ∧ l = l then (net.largeScaleFading m j : ℂ) else 0) =
            if j' = j then
              (net.largeScaleFading m j : ℂ) *
                pilotInner (net.pilotUp j) (net.pilotUp k) *
                pilotInner (net.pilotUp k') (net.pilotUp j)
            else 0 := fun j' ↦ by
        by_cases hj_eq : j' = j
        · subst hj_eq; simp only [ite_true, and_self]; ring
        · have hne : ¬ (m = m ∧ j = j' ∧ l = l) := fun ⟨_, h, _⟩ ↦ hj_eq h.symm
          rw [ite_eq_right hne, ite_eq_right hj_eq, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun j' _ ↦ hj' j', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    · rw [ite_eq_right hml]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : ¬ (m = m' ∧ j = j' ∧ l = l') := fun ⟨hm, _, hl⟩ ↦ hml ⟨hm, hl⟩
      simp [hne]
  have hnoi : cfInner
      (fun ω ↦ ∑ t : Fin τUp, net.pilotUp k t * net.ulNoiseMatrix m ω l t)
      (fun ω ↦ ∑ t' : Fin τUp, net.pilotUp k' t' * net.ulNoiseMatrix m' ω l' t') =
      if m = m' ∧ l = l' then pilotInner (net.pilotUp k') (net.pilotUp k) else 0 := by
    rw [cfInner_sum_left Finset.univ (fun t _ ↦ isPoly2Mode_const_mul _
      (IsPoly2Mode.linear (net.isLinearMode_ulNoiseMatrix m l t).choose_spec)) hN2]
    simp_rw [cfInner_sum_right Finset.univ (isPoly2Mode_const_mul _ (IsPoly2Mode.linear
      (net.isLinearMode_ulNoiseMatrix m l _).choose_spec))
      (fun t' _ ↦ isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_ulNoiseMatrix m' l' t').choose_spec)),
      cfInner_const_mul_left, cfInner_const_mul_right, cfInner_def,
      ulNoiseMatrix_apply, integral_stdMode_mul_conj]
    by_cases hml : m = m' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := hml
      rw [ite_eq_left ⟨rfl, rfl⟩, pilotInner_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht' : ∀ t' : Fin τUp,
          starRingEnd ℂ (net.pilotUp k' t') *
            (if (CellFreeNoiseIdx.ulNoise m l t : CellFreeNoiseIdx M L K τUp τDp τDd) =
              CellFreeNoiseIdx.ulNoise m l t' then (1 : ℂ) else 0) =
            if t' = t then starRingEnd ℂ (net.pilotUp k' t) else 0 := fun t' ↦ by
        by_cases ht_eq : t' = t
        · subst ht_eq; simp
        · have hne : (CellFreeNoiseIdx.ulNoise m l t : CellFreeNoiseIdx M L K τUp τDp τDd) ≠
              CellFreeNoiseIdx.ulNoise m l t' := by
            intro eq
            obtain ⟨_, _, ht⟩ := CellFreeNoiseIdx.ulNoise.inj eq
            exact ht_eq ht.symm
          simp [ht_eq, hne]
      calc ∑ x : Fin τUp,
            net.pilotUp k t * (starRingEnd ℂ (net.pilotUp k' x) *
              if (CellFreeNoiseIdx.ulNoise m l t :
                CellFreeNoiseIdx M L K τUp τDp τDd) =
                CellFreeNoiseIdx.ulNoise m l x then (1 : ℂ) else 0)
          = net.pilotUp k t * ∑ x : Fin τUp,
              (starRingEnd ℂ (net.pilotUp k' x) *
                if (CellFreeNoiseIdx.ulNoise m l t :
                  CellFreeNoiseIdx M L K τUp τDp τDd) =
                  CellFreeNoiseIdx.ulNoise m l x then (1 : ℂ) else 0) := by
            rw [← Finset.mul_sum]
        _ = net.pilotUp k t * ∑ x : Fin τUp,
              (if x = t then starRingEnd ℂ (net.pilotUp k' t) else 0) := by
            congr 1; exact Finset.sum_congr rfl fun x _ ↦ ht' x
        _ = net.pilotUp k t * starRingEnd ℂ (net.pilotUp k' t) := by simp
        _ = starRingEnd ℂ (net.pilotUp k' t) * net.pilotUp k t := mul_comm _ _
    · rw [ite_eq_right hml]
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
      have hne : (CellFreeNoiseIdx.ulNoise m l t : CellFreeNoiseIdx M L K τUp τDp τDd) ≠
          CellFreeNoiseIdx.ulNoise m' l' t' := by
        intro eq
        obtain ⟨rfl, rfl, _⟩ := CellFreeNoiseIdx.ulNoise.inj eq
        exact hml ⟨rfl, rfl⟩
      simp [hne]
  rw [hsig, hnoi]
  by_cases hml : m = m' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hml
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    calc (net.mmseCoeffUp m k : ℂ) * ((net.mmseCoeffUp m k' : ℂ) *
          (((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
            (((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
              ∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
                pilotInner (net.pilotUp j) (net.pilotUp k) *
                pilotInner (net.pilotUp k') (net.pilotUp j)) +
            pilotInner (net.pilotUp k') (net.pilotUp k)))
        = (net.mmseCoeffUp m k : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
            ((((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
              ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ)) *
              (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
                pilotInner (net.pilotUp j) (net.pilotUp k) *
                pilotInner (net.pilotUp k') (net.pilotUp j)) +
              pilotInner (net.pilotUp k') (net.pilotUp k)) := by ring
      _ = (net.mmseCoeffUp m k : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
            (((τUp * net.snrUp : ℝ) : ℂ) *
              (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
                pilotInner (net.pilotUp j) (net.pilotUp k) *
                pilotInner (net.pilotUp k') (net.pilotUp j)) +
              pilotInner (net.pilotUp k') (net.pilotUp k)) := by rw [hsq_up]
  · rw [ite_eq_right hml, ite_eq_right hml, ite_eq_right hml]
    simp

/-- Equation `(4)` /  of `arXiv:2209.02777v1`: second moment of the uplink
MMSE channel estimate `ĝ_{mk}_l`: `𝔼[|ĝ_{mk}_l|^2] = γ_{mk}` (and `0` for distinct AP or antenna
indices). -/
theorem integral_channelEstUp_mul_conj_self {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ l = l' then (net.estVarUp m k : ℂ) else 0 := by
  rw [net.integral_channelEstUp_mul_conj]
  by_cases hml : m = m' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hml
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    have hsum_norm :
        (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
          pilotInner (net.pilotUp j) (net.pilotUp k) *
          pilotInner (net.pilotUp k) (net.pilotUp j)) =
          ((∑ j : Fin K, net.largeScaleFading m j *
            Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, pilotInner_conj_symm (net.pilotUp j) (net.pilotUp k), Complex.mul_conj]
    rw [hsum_norm]
    have hden_pos : (0 : ℝ) <
        τUp * net.snrUp * ∑ j : Fin K,
          net.largeScaleFading m j *
            Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k)) + 1 := by
      have hsum : 0 ≤ ∑ j : Fin K, net.largeScaleFading m j *
          Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k)) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (net.largeScaleFading_pos m j).le (Complex.normSq_nonneg _)
      have hprod : 0 ≤ (τUp : ℝ) * net.snrUp *
          ∑ j : Fin K, net.largeScaleFading m j *
            Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) net.snrUp_pos.le) hsum
      linarith
    have hreal :
        net.mmseCoeffUp m k * net.mmseCoeffUp m k *
          (τUp * net.snrUp * ∑ j : Fin K,
            net.largeScaleFading m j *
              Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k)) + 1) =
          net.estVarUp m k := by
      rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def, ulMmseCoeff_def]
      field_simp [hden_pos.ne']
    rw [net.pilotUp_norm_sq k]
    exact_mod_cast hreal
  · rw [ite_eq_right hml, ite_eq_right hml]

/-- Under orthogonal uplink pilots, estimates for UEs with orthogonal pilots are uncorrelated:
if `pilotInner (φ_{k'}) (φ_k) = 0`, then `𝔼[ĝ_{mk}_l ĝ_{m'k'}_{l'}^*] = 0`. -/
theorem integral_channelEstUp_mul_conj_of_pilotInner_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (m m' : Fin M) {k k' : Fin K} (hk : pilotInner (net.pilotUp k') (net.pilotUp k) = 0)
    (l l' : Fin L) :
    ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  rw [net.integral_channelEstUp_mul_conj]
  split_ifs with hml
  · have hsum : ∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
        pilotInner (net.pilotUp j) (net.pilotUp k) *
        pilotInner (net.pilotUp k') (net.pilotUp j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hphi.2 k j with hj | hj
      · rw [hj, hk, mul_zero]
      · rw [hj, mul_zero, zero_mul]
    rw [hsum, hk, mul_zero, add_zero, mul_zero]
  · rfl

/-- Uplink MMSE orthogonality principle: `𝔼[g̃_{mk}_l ĝ_{m'k}_{l'}^*] = 0`. -/
theorem integral_channelErrUp_mul_conj_channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelErrUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have h1 : (fun ω ↦ net.channelErrUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l')) =
      fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l') -
        net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l') := by
    ext ω; simp [channelErrUp_apply, sub_mul]
  rw [h1, integral_sub
    ((net.isLinearMode_channelVecZero m k l).choose_spec.integrable_mul_conj
      (net.isLinearMode_channelEstUp m' k l').choose_spec)
    ((net.isLinearMode_channelEstUp m k l).choose_spec.integrable_mul_conj
      (net.isLinearMode_channelEstUp m' k l').choose_spec),
    net.integral_channelVecZero_mul_conj_channelEstUp,
    net.integral_channelEstUp_mul_conj_self]
  by_cases hml : m = m' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hml
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, net.pilotUp_norm_sq k, mul_one]
    have heq : (Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k *
        net.largeScaleFading m k : ℝ) = net.estVarUp m k := by
      rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def]
    rw [heq, sub_self]
  · rw [ite_eq_right hml, ite_eq_right hml, sub_self]

/-- Uplink MMSE estimation error variance:
`𝔼[g̃_{mk}_l g̃_{m'k}_{l'}^*] = β_{mk} - γ_{mk}` if `(m, l) = (m', l')` and `0` otherwise. -/
theorem integral_channelErrUp_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k : Fin K) (l l' : Fin L) :
    ∫ ω, net.channelErrUp m k ω l * starRingEnd ℂ (net.channelErrUp m' k ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      if m = m' ∧ l = l' then (net.largeScaleFading m k - net.estVarUp m k : ℂ) else 0 := by
  have hc0 := (net.isLinearMode_channelVecZero m k l).choose_spec
  have hc1 := (net.isLinearMode_channelVecZero m' k l').choose_spec
  have he0 := (net.isLinearMode_channelEstUp m k l).choose_spec
  have he1 := (net.isLinearMode_channelEstUp m' k l').choose_spec
  have h1 : (fun ω ↦ net.channelErrUp m k ω l * starRingEnd ℂ (net.channelErrUp m' k ω l')) =
      ((fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelVecZero m' k ω l')) -
        (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m' k ω l'))) -
      (fun ω ↦
        starRingEnd ℂ (net.channelErrUp m' k ω l' * starRingEnd ℂ (net.channelEstUp m k ω l))) := by
    ext ω
    simp only [Pi.sub_apply, channelErrUp_apply, map_mul, map_sub, starRingEnd_self_apply]
    ring
  have hcross : ∫ ω, starRingEnd ℂ
      (net.channelErrUp m' k ω l' * starRingEnd ℂ (net.channelEstUp m k ω l))
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
    rw [integral_conj, net.integral_channelErrUp_mul_conj_channelEstUp, map_zero]
  have hi2 : Integrable
      (fun ω ↦ starRingEnd ℂ
        (net.channelErrUp m' k ω l' * starRingEnd ℂ (net.channelEstUp m k ω l)))
      (cellFreeMeasure M L K τUp τDp τDd) := by
    convert (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
      ((isLinearMode_sub hc1 he1).integrable_mul_conj he0) using 2
    simp [channelErrUp_apply]
  rw [h1]
  erw [integral_sub ((hc0.integrable_mul_conj hc1).sub (hc0.integrable_mul_conj he1)) hi2,
    integral_sub (hc0.integrable_mul_conj hc1) (hc0.integrable_mul_conj he1),
    net.integral_channelVecZero_mul_conj,
    net.integral_channelVecZero_mul_conj_channelEstUp,
    hcross, sub_zero]
  by_cases hml : m = m' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hml
    have hself : m = m ∧ l = l := ⟨rfl, rfl⟩
    have hself3 : m = m ∧ k = k ∧ l = l := ⟨rfl, rfl, rfl⟩
    rw [ite_eq_left hself, ite_eq_left hself3, ite_eq_left hself,
      net.pilotUp_norm_sq k, mul_one]
    have heq : (Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k *
        net.largeScaleFading m k : ℝ) = net.estVarUp m k := by
      rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def]
    rw [heq]
  · have h3 : ¬ (m = m' ∧ k = k ∧ l = l') := fun ⟨hm, _, hl⟩ ↦ hml ⟨hm, hl⟩
    rw [ite_eq_right hml, ite_eq_right h3, ite_eq_right hml, sub_self]

/-- Equation `(5)` /  of `arXiv:2209.02777v1`: general expected
downlink pilot transmit energy per antenna (in `ℂ`), before specializing to orthogonal pilot pairs:
`E[|X_{dp, m_l}|^2] = τ_dp E_dp (∑_k η_{mk} γ_{mk} +
∑_k ∑_{k' ≠ k} √(η_{mk} η_{mk'}) (ψ_{k'}^H ψ_k) E[ĝ_{mk,l} ĝ_{mk',l}^*])`. -/
theorem integral_dlPilotTx_antenna_normSq_eq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (l : Fin L) :
    ((∫ ω, ∑ t : Fin τDp, Complex.normSq (net.dlPilotMatrix m ω l t)
        ∂(cellFreeMeasure M L K τUp τDp τDd) : ℝ) : ℂ) =
      ((τDp * net.snrDp : ℝ) : ℂ) *
        ((∑ k : Fin K, ((net.powerControl m k * net.estVarUp m k : ℝ) : ℂ)) +
          ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k,
            ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
              pilotInner (net.pilotDp k') (net.pilotDp k) *
              ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
                ∂(cellFreeMeasure M L K τUp τDp τDd)) := by
  have hconj_lin : ∀ t : Fin τDp,
      ∃ c, IsLinearMode (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t)) c := fun t ↦ by
    have hrew : (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t)) =
        fun ω ↦ ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          ∑ k : Fin K, (((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) * net.pilotDp k t) *
            net.channelEstUp m k ω l := by
      ext ω
      simp only [dlPilotMatrix_apply, map_mul, map_sum, Complex.conj_ofReal,
        starRingEnd_self_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hrew]
    exact ⟨_, isLinearMode_const_mul _ (isLinearMode_sum Finset.univ fun k _ ↦
      isLinearMode_const_mul _ (net.isLinearMode_channelEstUp m k l).choose_spec)⟩
  have hterm_int : ∀ t ∈ (Finset.univ : Finset (Fin τDp)),
      Integrable (fun ω ↦ Complex.normSq (net.dlPilotMatrix m ω l t))
        (cellFreeMeasure M L K τUp τDp τDd) := fun t _ ↦ by
    obtain ⟨c, hc⟩ := hconj_lin t
    have hns : (fun ω ↦ Complex.normSq (net.dlPilotMatrix m ω l t)) =
        fun ω ↦ (starRingEnd ℂ (net.dlPilotMatrix m ω l t) *
          starRingEnd ℂ (starRingEnd ℂ (net.dlPilotMatrix m ω l t))).re := by
      ext ω
      rw [← Complex.normSq_conj, Complex.mul_conj, Complex.ofReal_re]
    rw [hns]
    exact (hc.integrable_mul_conj hc).re
  rw [integral_finsetSum Finset.univ hterm_int]
  push_cast
  have hnorm : ∀ t : Fin τDp,
      ((∫ ω, Complex.normSq (net.dlPilotMatrix m ω l t)
        ∂(cellFreeMeasure M L K τUp τDp τDd) : ℝ) : ℂ) =
        cfInner (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t))
          (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t)) := fun t ↦ by
    rw [cfInner_self_eq_integral_normSq]
    simp_rw [Complex.normSq_conj]
  simp_rw [hnorm]
  have hexp : ∀ t : Fin τDp,
      cfInner (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t))
         (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t)) =
        ((τDp * net.snrDp : ℝ) : ℂ) *
          ∑ k : Fin K, ∑ k' : Fin K,
            ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
              (starRingEnd ℂ (net.pilotDp k' t) * net.pilotDp k t) *
              ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
                ∂(cellFreeMeasure M L K τUp τDp τDd) := fun t ↦ by
    have hrew : (fun ω ↦ starRingEnd ℂ (net.dlPilotMatrix m ω l t)) =
        fun ω ↦ ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          ∑ k : Fin K, (((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) * net.pilotDp k t) *
            net.channelEstUp m k ω l := by
      ext ω
      simp only [dlPilotMatrix_apply, map_mul, map_sum, Complex.conj_ofReal,
        starRingEnd_self_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hterm_poly : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        IsPoly2Mode (fun ω ↦
          (((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) * net.pilotDp k t) *
            net.channelEstUp m k ω l) := fun k _ ↦
      isPoly2Mode_const_mul _
        (IsPoly2Mode.linear (net.isLinearMode_channelEstUp m k l).choose_spec)
    rw [hrew, cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal,
      cfInner_sum_left Finset.univ hterm_poly (isPoly2Mode_sum Finset.univ hterm_poly)]
    simp_rw [cfInner_sum_right Finset.univ (hterm_poly _ (Finset.mem_univ _)) hterm_poly,
      cfInner_const_mul_left, cfInner_const_mul_right, map_mul, Complex.conj_ofReal,
      cfInner_def (fun ω ↦ net.channelEstUp m _ ω l)]
    have hsq_dp : ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) = ((τDp * net.snrDp : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt
        (mul_nonneg (Nat.cast_nonneg τDp) net.snrDp_pos.le)]
    rw [← mul_assoc, hsq_dp]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    push_cast
    ring
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  congr 1
  · push_cast; rfl
  rw [Finset.sum_comm]
  have hswap2 : (∑ x : Fin K, ∑ t : Fin τDp, ∑ k' : Fin K,
      ((Real.sqrt (net.powerControl m x) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        (starRingEnd ℂ (net.pilotDp k' t) * net.pilotDp x t) *
        ∫ ω, net.channelEstUp m x ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
          ∂(cellFreeMeasure M L K τUp τDp τDd)) =
      ∑ k : Fin K, ∑ k' : Fin K,
        ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
           pilotInner (net.pilotDp k') (net.pilotDp k) *
          ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
            ∂(cellFreeMeasure M L K τUp τDp τDd) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hpull : (∑ t : Fin τDp,
        ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          (starRingEnd ℂ (net.pilotDp k' t) * net.pilotDp k t) *
          ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
            ∂(cellFreeMeasure M L K τUp τDp τDd)) =
        ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          (∑ t : Fin τDp, starRingEnd ℂ (net.pilotDp k' t) * net.pilotDp k t) *
          ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
            ∂(cellFreeMeasure M L K τUp τDp τDd) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simpa [pilotInner_def] using hpull
  rw [hswap2]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  rw [net.pilotDp_norm_sq k, mul_one,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (net.powerControl_nonneg m k),
    net.integral_channelEstUp_mul_conj_self]
  simp only [and_self, ite_true]

/-- Equations `(5)`–`(6)` of
`arXiv:2209.02777v1`: under orthogonal uplink pilots and disjoint pilot pairs, the expected downlink
pilot transmit energy per antenna of AP `m` equals `τ_dp E_dp ∑_k η_{mk} γ_{mk}`. -/
theorem integral_dlPilotTx_antenna_normSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    (m : Fin M) (l : Fin L) :
    ∫ ω, ∑ t : Fin τDp, Complex.normSq (net.dlPilotMatrix m ω l t)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      τDp * net.snrDp * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k := by
  apply Complex.ofReal_injective
  rw [net.integral_dlPilotTx_antenna_normSq_eq m l]
  have hoff : (∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k,
      ((Real.sqrt (net.powerControl m k) * Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        pilotInner (net.pilotDp k') (net.pilotDp k) *
        ∫ ω, net.channelEstUp m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
          ∂(cellFreeMeasure M L K τUp τDp τDd)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hkk' : k' ≠ k := (Finset.mem_erase.mp hk').1
    rcases hphi.2 k k' with hup | hup
    · rw [hdisj k k' hkk'.symm hup, mul_zero, zero_mul]
    · rw [net.integral_channelEstUp_mul_conj_of_pilotInner_zero hphi m m hup l l, mul_zero]
  rw [hoff, add_zero]
  push_cast
  rfl

/-! ### 3. Effective Downlink Channel Means and Second-Order Moments -/

/-- Effective downlink channel variance `ς_{kk'} = ∑_m L η_{mk'} γ_{mk'} β_{mk}` (Eq. `(16)`). -/
def effChannelVar {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) : ℝ :=
  ∑ m : Fin M, (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k

theorem effChannelVar_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    net.effChannelVar k k' =
      ∑ m : Fin M, (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k :=
  rfl

theorem effChannelVar_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    0 ≤ net.effChannelVar k k' := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (net.powerControl_nonneg m k'))
    (net.estVarUp_nonneg m k')) (net.largeScaleFading_pos m k).le

lemma isPoly2Mode_effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    IsPoly2Mode (net.effChannel k k') := by
  have h1 : net.effChannel k k' =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.effChannel_def k k')
  rw [h1]
  refine isPoly2Mode_sum Finset.univ fun m _ ↦ isPoly2Mode_const_mul _
    (isPoly2Mode_sum Finset.univ fun l _ ↦ ?_)
  exact IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
    (net.isLinearMode_channelEstUp m k' l).choose_spec

lemma isPoly2Mode_agingInnovEff {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    IsPoly2Mode (net.agingInnovEff k k' n) := by
  have h1 : net.agingInnovEff k k' n =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.agingInnovEff_def k k' n)
  rw [h1]
  refine isPoly2Mode_sum Finset.univ fun m _ ↦ isPoly2Mode_const_mul _
    (isPoly2Mode_sum Finset.univ fun l _ ↦ ?_)
  exact IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
    (net.isLinearMode_channelEstUp m k' l).choose_spec

lemma isPoly2Mode_effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    IsPoly2Mode (net.effChannelAt k k' n) := by
  have h1 : net.effChannelAt k k' n =
      fun ω ↦ (net.jakesCorr k n : ℂ) * net.effChannel k k' ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k' n ω :=
    funext (net.effChannelAt_eq_decomp k k' n)
  rw [h1]
  exact IsPoly2Mode.add (isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k'))
    (isPoly2Mode_const_mul _ (net.isPoly2Mode_agingInnovEff k k' n))

lemma integral_innovVec_mul_conj_channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (m m' : Fin M) (k k' : Fin K) (n : ℕ) (l l' : Fin L) :
    ∫ ω, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m' k' ω l')
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  by_cases hn : n < τUp + τDp + τDd
  · change cfInner (fun ω ↦ net.innovVec m k n ω l) (fun ω ↦ net.channelEstUp m' k' ω l') = 0
    have hcz := IsPoly2Mode.linear (net.isLinearMode_innovVec m k n l).choose_spec
    have hcj : ∀ j ∈ (Finset.univ : Finset (Fin K)),
        IsPoly2Mode (fun ω ↦ pilotInner (net.pilotUp j) (net.pilotUp k') *
          net.channelVecZero m' j ω l') := fun j _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_channelVecZero m' j l').choose_spec)
    have hct : ∀ t ∈ (Finset.univ : Finset (Fin τUp)),
        IsPoly2Mode (fun ω ↦ net.pilotUp k' t * net.ulNoiseMatrix m' ω l' t) := fun t _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.linear
        (net.isLinearMode_ulNoiseMatrix m' l' t).choose_spec)
    rw [net.channelEstUp_eq_sum m' k' l', cfInner_const_mul_right,
      cfInner_add_right hcz (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ hcj))
        (isPoly2Mode_sum Finset.univ hct),
      cfInner_const_mul_right, cfInner_sum_right Finset.univ hcz hcj,
      cfInner_sum_right Finset.univ hcz hct]
    have h1 : (∑ j : Fin K, cfInner (fun ω ↦ net.innovVec m k n ω l)
        (fun ω ↦ pilotInner (net.pilotUp j) (net.pilotUp k') *
          net.channelVecZero m' j ω l')) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [cfInner_const_mul_right, cfInner_conj_symm, cfInner_def,
        net.integral_channelVecZero_mul_conj_innovVec, map_zero, mul_zero]
    have h2 : (∑ t : Fin τUp, cfInner (fun ω ↦ net.innovVec m k n ω l)
        (fun ω ↦ net.pilotUp k' t * net.ulNoiseMatrix m' ω l' t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [cfInner_const_mul_right, cfInner_def]
      have hz : (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.ulNoiseMatrix m' ω l' t)) =
          fun ω ↦ ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
            (stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω *
              starRingEnd ℂ (stdMode (CellFreeNoiseIdx.ulNoise m' l' t) ω)) := by
        ext ω; simp [innovVec_apply, hn, ulNoiseMatrix_apply, mul_assoc]
      rw [hz, integral_const_mul, integral_stdMode_mul_conj]
      simp
    rw [h1, h2, mul_zero, add_zero, mul_zero]
  · simp [innovVec_apply, hn]

/-- Mean of the effective downlink channel `d_{kk'}` (Equation `(15)` at `n = 0`):
`𝔼[d_{kk'}] = (∑_m L √(η_{mk'}) γ_{mk'} (β_{mk} / β_{mk'})) (φ_{k'}ᴴ φ_k)`. -/
theorem integral_effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    ∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
        (net.largeScaleFading m k / net.largeScaleFading m k') : ℝ) : ℂ) *
        pilotInner (net.pilotUp k') (net.pilotUp k) := by
  have h1 : net.effChannel k k' =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.effChannel_def k k')
  rw [h1, integral_finsetSum Finset.univ fun m _ ↦ (isPoly2Mode_const_mul _
    (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
        (net.isLinearMode_channelEstUp m k' l).choose_spec)).integrable]
  simp_rw [integral_const_mul]
  have hm_int : ∀ m : Fin M,
      (∫ ω, ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)
        ∂(cellFreeMeasure M L K τUp τDp τDd)) =
        ((L : ℝ) * Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' *
          net.largeScaleFading m k : ℂ) * pilotInner (net.pilotUp k') (net.pilotUp k) := fun m ↦ by
    rw [integral_finsetSum Finset.univ fun l _ ↦
      ((net.isLinearMode_channelVecZero m k l).choose_spec.integrable_mul_conj
        (net.isLinearMode_channelEstUp m k' l).choose_spec)]
    simp only [net.integral_channelVecZero_mul_conj_channelEstUp, and_self, ite_true,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp_rw [hm_int]
  push_cast
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hβ_ne : net.largeScaleFading m k' ≠ 0 := (net.largeScaleFading_pos m k').ne'
  have hγ : Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' =
      net.estVarUp m k' / net.largeScaleFading m k' := by
    rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def]
    field_simp [hβ_ne]
  exact_mod_cast (show Real.sqrt (net.powerControl m k') * (L : ℝ) *
      Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' * net.largeScaleFading m k =
      (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
        (net.largeScaleFading m k / net.largeScaleFading m k') by
    rw [mul_assoc (Real.sqrt (net.powerControl m k') * (L : ℝ)), hγ]
    ring)

/-- Mean of the desired effective downlink channel `d_{kk}`:
`𝔼[d_{kk}] = ∑_m L √(η_{mk}) γ_{mk}`. -/
@[simp]
theorem integral_effChannel_self {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    ∫ ω, net.effChannel k k ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
  rw [net.integral_effChannel k k, net.pilotUp_norm_sq k, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_self (net.largeScaleFading_pos m k).ne', mul_one]

/-- Zero mean of the effective channel-aging innovation `z_{kk'}[n]`: `𝔼[z_{kk'}[n]] = 0`. -/
@[simp]
theorem integral_agingInnovEff {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    ∫ ω, net.agingInnovEff k k' n ω ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have h1 : net.agingInnovEff k k' n =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.agingInnovEff_def k k' n)
  rw [h1, integral_finsetSum Finset.univ fun m _ ↦ (isPoly2Mode_const_mul _
    (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
        (net.isLinearMode_channelEstUp m k' l).choose_spec)).integrable]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦
     ((net.isLinearMode_innovVec m k n l).choose_spec.integrable_mul_conj
      (net.isLinearMode_channelEstUp m k' l).choose_spec)]
  simp [net.integral_innovVec_mul_conj_channelEstUp]

/-- Mean of the time-varying effective downlink channel `d_{kk'}[n]` (Equation `(15)`):
`𝔼[d_{kk'}[n]] = ρ_k[n] 𝔼[d_{kk'}]`. -/
theorem integral_effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    ∫ ω, net.effChannelAt k k' n ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (net.jakesCorr k n : ℂ) *
        ∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : net.effChannelAt k k' n =
      fun ω ↦ (net.jakesCorr k n : ℂ) * net.effChannel k k' ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k' n ω :=
    funext (net.effChannelAt_eq_decomp k k' n)
  rw [h1, integral_add
    (isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannel k k')).integrable
    (isPoly2Mode_const_mul _ (net.isPoly2Mode_agingInnovEff k k' n)).integrable,
    integral_const_mul, integral_const_mul, net.integral_agingInnovEff, mul_zero, add_zero]

/-- Mean of the desired time-varying effective channel `d_{kk}[n]`:
`𝔼[d_{kk}[n]] = ρ_k[n] ∑_m L √(η_{mk}) γ_{mk}`. -/
@[simp]
theorem integral_effChannelAt_self {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    ∫ ω, net.effChannelAt k k n ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (net.jakesCorr k n : ℂ) *
        ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
  rw [net.integral_effChannelAt k k n, net.integral_effChannel_self]

/-- Equation `(46)` / : second moment of `z_{kk'}[n]` (`n < T_frame`):
`𝔼[|z_{kk'}[n]|^2] = ς_{kk'} = ∑_m L η_{mk'} γ_{mk'} β_{mk}`. -/
theorem integral_normSq_agingInnovEff {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (net.agingInnovEff k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k' := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq]
  have h1 : net.agingInnovEff k k' n =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
    funext (net.agingInnovEff_def k k' n)
  have hm_poly : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
        (net.isLinearMode_channelEstUp m k' l).choose_spec)
  rw [h1, cfInner_sum_left Finset.univ hm_poly (isPoly2Mode_sum Finset.univ hm_poly)]
  simp_rw [cfInner_sum_right Finset.univ (hm_poly _ (Finset.mem_univ _)) hm_poly,
    cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
  have hl_poly : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec
  have hinner : ∀ m₁ m₂ : Fin M,
      cfInner
        (fun ω ↦ ∑ l₁ : Fin L,
          net.innovVec m₁ k n ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁))
        (fun ω ↦ ∑ l₂ : Fin L,
          net.innovVec m₂ k n ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂)) =
        if m₂ = m₁ then
          ((L : ℝ) * net.estVarUp m₁ k' * net.largeScaleFading m₁ k : ℂ)
        else 0 := fun m₁ m₂ ↦ by
    rw [cfInner_sum_left Finset.univ (hl_poly m₁) (isPoly2Mode_sum Finset.univ (hl_poly m₂))]
    simp_rw [cfInner_sum_right Finset.univ (hl_poly m₁ _ (Finset.mem_univ _)) (hl_poly m₂)]
    have hq : ∀ l₁ l₂ : Fin L,
        cfInner
          (fun ω ↦ net.innovVec m₁ k n ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁))
          (fun ω ↦ net.innovVec m₂ k n ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂)) =
          if m₂ = m₁ ∧ l₂ = l₁ then
            ((net.estVarUp m₁ k' * net.largeScaleFading m₁ k : ℝ) : ℂ)
          else 0 := fun l₁ l₂ ↦ by
      rw [(net.isLinearMode_innovVec m₁ k n l₁).choose_spec.cfInner_quad_quad
        (net.isLinearMode_channelEstUp m₁ k' l₁).choose_spec
        (net.isLinearMode_innovVec m₂ k n l₂).choose_spec
        (net.isLinearMode_channelEstUp m₂ k' l₂).choose_spec]
      rw [cfInner_def, net.integral_innovVec_mul_conj_channelEstUp, zero_mul, zero_add,
        cfInner_def, net.integral_innovVec_mul_conj m₁ m₂ k k hn hn l₁ l₂,
        cfInner_def, net.integral_channelEstUp_mul_conj_self]
      by_cases h1 : m₁ = m₂ ∧ k = k ∧ n = n ∧ l₁ = l₂ <;> by_cases h2 : m₂ = m₁ ∧ l₂ = l₁
      · obtain ⟨rfl, _, _, rfl⟩ := h1
        simp [mul_comm]
      · obtain ⟨rfl, _, _, rfl⟩ := h1
        exact absurd ⟨rfl, rfl⟩ h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd ⟨rfl, rfl, rfl, rfl⟩ h1
      · have h1' : ¬ (m₁ = m₂ ∧ l₁ = l₂) := fun ⟨hm, hl⟩ ↦ h2 ⟨hm.symm, hl.symm⟩
        simp [h1', h2]
    simp_rw [hq]
    by_cases hm : m₂ = m₁
    · subst hm
      simp only [ite_true, true_and]
      have hl' : ∀ l₁ : Fin L,
          (∑ l₂ : Fin L, if l₂ = l₁ then
            ((net.estVarUp m₂ k' * net.largeScaleFading m₂ k : ℝ) : ℂ) else 0) =
            ((net.estVarUp m₂ k' * net.largeScaleFading m₂ k : ℝ) : ℂ) := fun l₁ ↦ by
        simp [Finset.sum_ite_eq']
      simp_rw [hl', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
      have hfalse : ¬ (m₂ = m₁ ∧ l₂ = l₁) := fun ⟨h, _⟩ ↦ hm h
      simp [hfalse]
  simp_rw [hinner]
  rw [effChannelVar_def]
  push_cast
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsq : ((Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ) *
      ((Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ) =
      ((net.powerControl m₁ k' : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (net.powerControl_nonneg m₁ k')]
  have hprod : ((Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ) *
      (((Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ) *
        (((L : ℝ) : ℂ) * (net.estVarUp m₁ k' : ℂ) * (net.largeScaleFading m₁ k : ℂ))) =
      ((L : ℝ) : ℂ) * (net.powerControl m₁ k' : ℂ) * (net.estVarUp m₁ k' : ℂ) *
        (net.largeScaleFading m₁ k : ℂ) := by
    rw [← mul_assoc ((Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ), hsq]
    ring
  exact hprod

/-- Cross-covariance of effective downlink channels `𝔼[d_{kk'₁} d_{kk'₂}^*]`. -/
theorem integral_effChannel_mul_conj {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k'₁ k'₂ : Fin K) :
    ∫ ω, net.effChannel k k'₁ ω * starRingEnd ℂ (net.effChannel k k'₂ ω)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (∫ ω, net.effChannel k k'₁ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) *
        starRingEnd ℂ (∫ ω, net.effChannel k k'₂ ω ∂(cellFreeMeasure M L K τUp τDp τDd)) +
      ∑ m : Fin M, ((L : ℝ) * Real.sqrt (net.powerControl m k'₁) *
        Real.sqrt (net.powerControl m k'₂) * net.largeScaleFading m k : ℂ) *
        starRingEnd ℂ (net.mmseCoeffUp m k'₁ * net.mmseCoeffUp m k'₂ *
          (((τUp * net.snrUp : ℝ) : ℂ) *
            (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
              pilotInner (net.pilotUp j) (net.pilotUp k'₁) *
              pilotInner (net.pilotUp k'₂) (net.pilotUp j)) +
            pilotInner (net.pilotUp k'₂) (net.pilotUp k'₁))) := by
  change cfInner (net.effChannel k k'₁) (net.effChannel k k'₂) = _
  have hm_poly : ∀ (b : Fin K), ∀ m ∈ (Finset.univ : Finset (Fin M)),
      IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m b) : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m b ω l)) :=
    fun b m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
      IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
        (net.isLinearMode_channelEstUp m b l).choose_spec)
  have hl_poly : ∀ (b : Fin K) (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m b ω l)) :=
    fun b m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
      (net.isLinearMode_channelEstUp m b l).choose_spec
  have h1 : ∀ b : Fin K, net.effChannel k b =
      fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m b) : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m b ω l) :=
    fun b ↦ funext (net.effChannel_def k b)
  rw [h1 k'₁, h1 k'₂,
    cfInner_sum_left Finset.univ (hm_poly k'₁) (isPoly2Mode_sum Finset.univ (hm_poly k'₂))]
  simp_rw [cfInner_sum_right Finset.univ (hm_poly k'₁ _ (Finset.mem_univ _)) (hm_poly k'₂),
    cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
  have hquad : ∀ m₁ m₂ : Fin M,
      cfInner
        (fun ω ↦ ∑ l₁ : Fin L, net.channelVecZero m₁ k ω l₁ *
          starRingEnd ℂ (net.channelEstUp m₁ k'₁ ω l₁))
        (fun ω ↦ ∑ l₂ : Fin L, net.channelVecZero m₂ k ω l₂ *
          starRingEnd ℂ (net.channelEstUp m₂ k'₂ ω l₂)) =
        (∫ ω, ∑ l₁ : Fin L, net.channelVecZero m₁ k ω l₁ *
            starRingEnd ℂ (net.channelEstUp m₁ k'₁ ω l₁) ∂(cellFreeMeasure M L K τUp τDp τDd)) *
          starRingEnd ℂ (∫ ω, ∑ l₂ : Fin L, net.channelVecZero m₂ k ω l₂ *
            starRingEnd ℂ (net.channelEstUp m₂ k'₂ ω l₂) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        if m₂ = m₁ then
          ((L : ℝ) * net.largeScaleFading m₁ k : ℂ) *
            starRingEnd ℂ (net.mmseCoeffUp m₁ k'₁ * net.mmseCoeffUp m₁ k'₂ *
              (((τUp * net.snrUp : ℝ) : ℂ) *
                (∑ j : Fin K, (net.largeScaleFading m₁ j : ℂ) *
                  pilotInner (net.pilotUp j) (net.pilotUp k'₁) *
                  pilotInner (net.pilotUp k'₂) (net.pilotUp j)) +
                pilotInner (net.pilotUp k'₂) (net.pilotUp k'₁)))
        else 0 := fun m₁ m₂ ↦ by
    rw [cfInner_sum_left Finset.univ (hl_poly k'₁ m₁)
      (isPoly2Mode_sum Finset.univ (hl_poly k'₂ m₂))]
    simp_rw [cfInner_sum_right Finset.univ (hl_poly k'₁ m₁ _ (Finset.mem_univ _)) (hl_poly k'₂ m₂)]
    have hq : ∀ l₁ l₂ : Fin L,
        cfInner
          (fun ω ↦ net.channelVecZero m₁ k ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k'₁ ω l₁))
          (fun ω ↦ net.channelVecZero m₂ k ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k'₂ ω l₂)) =
          (∫ ω, net.channelVecZero m₁ k ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k'₁ ω l₁)
              ∂(cellFreeMeasure M L K τUp τDp τDd)) *
            starRingEnd ℂ (∫ ω, net.channelVecZero m₂ k ω l₂ *
              starRingEnd ℂ (net.channelEstUp m₂ k'₂ ω l₂) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
          if m₂ = m₁ ∧ l₂ = l₁ then
            (net.largeScaleFading m₁ k : ℂ) *
              starRingEnd ℂ (net.mmseCoeffUp m₁ k'₁ * net.mmseCoeffUp m₁ k'₂ *
                (((τUp * net.snrUp : ℝ) : ℂ) *
                  (∑ j : Fin K, (net.largeScaleFading m₁ j : ℂ) *
                    pilotInner (net.pilotUp j) (net.pilotUp k'₁) *
                    pilotInner (net.pilotUp k'₂) (net.pilotUp j)) +
                  pilotInner (net.pilotUp k'₂) (net.pilotUp k'₁)))
          else 0 := fun l₁ l₂ ↦ by
      rw [(net.isLinearMode_channelVecZero m₁ k l₁).choose_spec.cfInner_quad_quad
        (net.isLinearMode_channelEstUp m₁ k'₁ l₁).choose_spec
        (net.isLinearMode_channelVecZero m₂ k l₂).choose_spec
        (net.isLinearMode_channelEstUp m₂ k'₂ l₂).choose_spec]
      simp_rw [cfInner_def]
      congr 1
      rw [net.integral_channelVecZero_mul_conj, net.integral_channelEstUp_mul_conj]
      by_cases h1 : m₁ = m₂ ∧ k = k ∧ l₁ = l₂ <;> by_cases h2 : m₂ = m₁ ∧ l₂ = l₁
      · obtain ⟨rfl, _, rfl⟩ := h1
        simp
      · obtain ⟨rfl, _, rfl⟩ := h1
        exact absurd ⟨rfl, rfl⟩ h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd ⟨rfl, rfl, rfl⟩ h1
      · have h1' : ¬ (m₁ = m₂ ∧ l₁ = l₂) := fun ⟨hm, hl⟩ ↦ h2 ⟨hm.symm, hl.symm⟩
        simp [h1', h2]
    simp_rw [hq, Finset.sum_add_distrib]
    congr 1
    · rw [integral_finsetSum Finset.univ fun l₁ _ ↦
        ((net.isLinearMode_channelVecZero m₁ k l₁).choose_spec.integrable_mul_conj
          (net.isLinearMode_channelEstUp m₁ k'₁ l₁).choose_spec),
        integral_finsetSum Finset.univ fun l₂ _ ↦
        ((net.isLinearMode_channelVecZero m₂ k l₂).choose_spec.integrable_mul_conj
          (net.isLinearMode_channelEstUp m₂ k'₂ l₂).choose_spec)]
      simp only [map_sum]
      rw [Finset.sum_mul_sum]
    · by_cases hm : m₂ = m₁
      · subst hm
        simp only [ite_true, true_and]
        have hl' : ∀ l₁ : Fin L,
            (∑ l₂ : Fin L, if l₂ = l₁ then
              (net.largeScaleFading m₂ k : ℂ) *
                starRingEnd ℂ (net.mmseCoeffUp m₂ k'₁ * net.mmseCoeffUp m₂ k'₂ *
                  (((τUp * net.snrUp : ℝ) : ℂ) *
                    (∑ j : Fin K, (net.largeScaleFading m₂ j : ℂ) *
                      pilotInner (net.pilotUp j) (net.pilotUp k'₁) *
                      pilotInner (net.pilotUp k'₂) (net.pilotUp j)) +
                    pilotInner (net.pilotUp k'₂) (net.pilotUp k'₁)))
            else 0) =
              (net.largeScaleFading m₂ k : ℂ) *
                starRingEnd ℂ (net.mmseCoeffUp m₂ k'₁ * net.mmseCoeffUp m₂ k'₂ *
                  (((τUp * net.snrUp : ℝ) : ℂ) *
                    (∑ j : Fin K, (net.largeScaleFading m₂ j : ℂ) *
                      pilotInner (net.pilotUp j) (net.pilotUp k'₁) *
                      pilotInner (net.pilotUp k'₂) (net.pilotUp j)) +
                    pilotInner (net.pilotUp k'₂) (net.pilotUp k'₁))) := fun l₁ ↦ by
          simp [Finset.sum_ite_eq']
        simp_rw [hl', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
        have hfalse : ¬ (m₂ = m₁ ∧ l₂ = l₁) := fun ⟨h, _⟩ ↦ hm h
        simp [hfalse]
  simp_rw [hquad, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [integral_finsetSum Finset.univ fun m₁ _ ↦ (isPoly2Mode_const_mul _
        (isPoly2Mode_sum Finset.univ (hl_poly k'₁ m₁))).integrable,
      integral_finsetSum Finset.univ fun m₂ _ ↦ (isPoly2Mode_const_mul _
        (isPoly2Mode_sum Finset.univ (hl_poly k'₂ m₂))).integrable]
    simp_rw [integral_const_mul]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- Second moment of the effective downlink channel `d_{kk'}`:
`𝔼[|d_{kk'}|^2] = ς_{kk'} + |𝔼[d_{kk'}]|^2`. -/
theorem integral_normSq_effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    ∫ ω, Complex.normSq (net.effChannel k k' ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k' +
        Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq, cfInner_def, net.integral_effChannel_mul_conj k k' k',
    add_comm]
  push_cast
  rw [Complex.mul_conj]
  congr 1
  rw [effChannelVar_def]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsq : ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
      ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) = ((net.powerControl m k' : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (net.powerControl_nonneg m k')]
  have hsum_norm :
      (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
        pilotInner (net.pilotUp j) (net.pilotUp k') *
        pilotInner (net.pilotUp k') (net.pilotUp j)) =
        ((∑ j : Fin K, net.largeScaleFading m j *
          Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, pilotInner_conj_symm (net.pilotUp j) (net.pilotUp k'), Complex.mul_conj]
  have hnorm_self : pilotInner (net.pilotUp k') (net.pilotUp k') = 1 :=
    net.pilotUp_norm_sq k'
  rw [hsum_norm, hnorm_self]
  have hden_pos : (0 : ℝ) <
      τUp * net.snrUp * ∑ j : Fin K,
        net.largeScaleFading m j *
          Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) + 1 := by
    have hsum : 0 ≤ ∑ j : Fin K, net.largeScaleFading m j *
        Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (net.largeScaleFading_pos m j).le (Complex.normSq_nonneg _)
    have hprod : 0 ≤ (τUp : ℝ) * net.snrUp *
        ∑ j : Fin K, net.largeScaleFading m j *
          Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) net.snrUp_pos.le) hsum
    linarith
  have hreal :
      net.mmseCoeffUp m k' * net.mmseCoeffUp m k' *
        (τUp * net.snrUp * ∑ j : Fin K,
          net.largeScaleFading m j *
            Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) + 1) =
        net.estVarUp m k' := by
    rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def, ulMmseCoeff_def]
    field_simp [hden_pos.ne']
  have hstar :
      starRingEnd ℂ ((net.mmseCoeffUp m k' : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
        ((τUp : ℂ) * (net.snrUp : ℂ) *
          (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
            (Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) : ℂ)) + 1)) =
        (net.estVarUp m k' : ℂ) := by
    have hcast :
        ((net.mmseCoeffUp m k' : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
          ((τUp : ℂ) * (net.snrUp : ℂ) *
            (∑ j : Fin K, (net.largeScaleFading m j : ℂ) *
              (Complex.normSq (pilotInner (net.pilotUp j) (net.pilotUp k')) : ℂ)) + 1)) =
          (net.estVarUp m k' : ℂ) := by
      exact_mod_cast hreal
    rw [hcast, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum] at hstar
  rw [← Complex.ofReal_mul (net.mmseCoeffUp m k') (net.mmseCoeffUp m k'), hstar]
  calc ((L : ℝ) * Real.sqrt (net.powerControl m k') *
        Real.sqrt (net.powerControl m k') * net.largeScaleFading m k : ℂ) * (net.estVarUp m k' : ℂ)
      = ((L : ℝ) * net.largeScaleFading m k : ℂ) *
          (((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
            ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ)) * (net.estVarUp m k' : ℂ) := by ring
    _ = ((L : ℝ) * net.largeScaleFading m k : ℂ) *
          ((net.powerControl m k' : ℝ) : ℂ) * (net.estVarUp m k' : ℂ) := by rw [hsq]
    _ = ((L : ℝ) * net.powerControl m k' * net.estVarUp m k' *
          net.largeScaleFading m k : ℂ) := by ring

/-- Equation `(44)` of `arXiv:2209.02777v1`:
`𝔼[|d_{kk}|^2] = ς_{kk} + (∑_m L √(η_{mk}) γ_{mk})^2`. -/
theorem integral_normSq_effChannel_self {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    ∫ ω, Complex.normSq (net.effChannel k k ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.effChannelVar k k +
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 := by
  rw [net.integral_normSq_effChannel k k, net.integral_effChannel_self, Complex.normSq_ofReal, sq]

/-- Equations `(16)` & `(43)`: second moment of the time-varying
effective channel `d_{kk'}[n]` for `n < τUp + τDp + τDd`:
`𝔼[|d_{kk'}[n]|^2] = ρ_k[n]^2 |𝔼[d_{kk'}]|^2 + ς_{kk'}`. -/
theorem integral_normSq_effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (net.effChannelAt k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (net.jakesCorr k n) ^ 2 *
        Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        net.effChannelVar k k' := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq]
  have h1 : net.effChannelAt k k' n =
      fun ω ↦ (net.jakesCorr k n : ℂ) * net.effChannel k k' ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k' n ω :=
    funext (net.effChannelAt_eq_decomp k k' n)
  have hce := isPoly2Mode_const_mul ((net.jakesCorr k n : ℝ) : ℂ) (net.isPoly2Mode_effChannel k k')
  have hci := isPoly2Mode_const_mul ((net.jakesInnov k n : ℝ) : ℂ)
    (net.isPoly2Mode_agingInnovEff k k' n)
  rw [h1, cfInner_add_left hce hci (IsPoly2Mode.add hce hci),
    cfInner_add_right hce hce hci, cfInner_add_right hci hce hci]
  simp only [cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
  have horth : cfInner (net.agingInnovEff k k' n) (net.effChannel k k') = 0 := by
    have ha : net.agingInnovEff k k' n =
        fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
      funext (net.agingInnovEff_def k k' n)
    have he : net.effChannel k k' =
        fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
      funext (net.effChannel_def k k')
    have hma : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
      fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
        IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
          (net.isLinearMode_channelEstUp m k' l).choose_spec)
    have hme : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
          ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
      fun m _ ↦ isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun l _ ↦
        IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
          (net.isLinearMode_channelEstUp m k' l).choose_spec)
    have hla : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
        IsPoly2Mode (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
      fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
        (net.isLinearMode_channelEstUp m k' l).choose_spec
    have hle : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
        IsPoly2Mode (fun ω ↦ net.channelVecZero m k ω l *
          starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
      fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
        (net.isLinearMode_channelEstUp m k' l).choose_spec
    rw [ha, he, cfInner_sum_left Finset.univ hma (isPoly2Mode_sum Finset.univ hme)]
    refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
    rw [cfInner_sum_right Finset.univ (hma m₁ (Finset.mem_univ m₁)) hme]
    refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
    rw [cfInner_const_mul_left, cfInner_const_mul_right]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    rw [cfInner_sum_left Finset.univ (hla m₁) (isPoly2Mode_sum Finset.univ (hle m₂))]
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    rw [cfInner_sum_right Finset.univ (hla m₁ l₁ (Finset.mem_univ l₁)) (hle m₂)]
    refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
    rw [(net.isLinearMode_innovVec m₁ k n l₁).choose_spec.cfInner_quad_quad
      (net.isLinearMode_channelEstUp m₁ k' l₁).choose_spec
      (net.isLinearMode_channelVecZero m₂ k l₂).choose_spec
      (net.isLinearMode_channelEstUp m₂ k' l₂).choose_spec]
    have h0 : cfInner (fun ω ↦ net.innovVec m₁ k n ω l₁)
        (fun ω ↦ net.channelVecZero m₂ k ω l₂) = 0 := by
      rw [cfInner_conj_symm, cfInner_def, net.integral_channelVecZero_mul_conj_innovVec, map_zero]
    rw [h0, zero_mul, add_zero, cfInner_def, net.integral_innovVec_mul_conj_channelEstUp,
      zero_mul]
  have horth' : cfInner (net.effChannel k k') (net.agingInnovEff k k' n) = 0 := by
    rw [cfInner_conj_symm, horth, map_zero]
  rw [horth, horth',
    cfInner_self_eq_integral_normSq, cfInner_self_eq_integral_normSq,
    net.integral_normSq_effChannel, net.integral_normSq_agingInnovEff k k' hn]
  simp only [mul_zero, add_zero, zero_add]
  have hsq := congrArg (fun x : ℝ ↦ (x : ℂ)) (net.jakesCorr_sq_add_jakesInnov_sq k n)
  push_cast at hsq ⊢
  calc (net.jakesCorr k n : ℂ) * ((net.jakesCorr k n : ℂ) * ((net.effChannelVar k k' : ℂ) +
          (Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) : ℂ))) +
        (net.jakesInnov k n : ℂ) * ((net.jakesInnov k n : ℂ) * (net.effChannelVar k k' : ℂ))
      = ((net.jakesCorr k n : ℂ) ^ 2 *
          (Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) : ℂ)) +
          ((net.jakesCorr k n : ℂ) ^ 2 + (net.jakesInnov k n : ℂ) ^ 2) *
            (net.effChannelVar k k' : ℂ) := by ring
    _ = ((net.jakesCorr k n : ℂ) ^ 2 *
          (Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) : ℂ)) +
          1 * (net.effChannelVar k k' : ℂ) := by rw [hsq]
    _ = (net.jakesCorr k n : ℂ) ^ 2 *
          (Complex.normSq (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) : ℂ) +
          (net.effChannelVar k k' : ℂ) := by rw [one_mul]

end CellFreeNetwork

end Papers.arxiv_2209_02777

end
