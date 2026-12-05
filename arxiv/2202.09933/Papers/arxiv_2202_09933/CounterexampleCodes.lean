module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2202_09933.CounterexampleChannel
public import Papers.arxiv_2202_09933.CounterexampleVLC
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample Capacity Bound and Achievability (`arXiv:2202.09933v1`)

Proves the general output-alphabet capacity upper bound `isAchievableRate_le_log_card` and
`BddAbove` for `feedbackCapacity` on `delayChannel` (`bddAbove_achievableRate_delayChannel`),
and derives the operational achievability lower bounds from `exists_good_delay_vlc`:
`delayChannel_achievable_rate`, `delayChannel_le_feedbackCapacity`,
`delayChannel_achievable_errorExponent_pointwise`, and `delayChannel_achievable_errorExponent_fn`.

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Capacity upper bound (`R ≤ log |Y|`) and `BddAbove` -/

section CapacityUpperBound

private lemma vlc_stopped_process_entropy_le {X Y S : Type*} [Fintype X] [Fintype Y]
    [Fintype S] [Nonempty Y] {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    let _ : MeasurableSpace Y := ⊤
    let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
    let P := vlcJointPMF Q stateKernel vlc
    let y0 : Y := Classical.arbitrary Y
    let yTilde : Fin M × (Fin N → X × S × Y) → (Fin N → Y) := fun ω r ↦
      if r.1 < vlc.stopTime (fun i ↦ (ω.2 i).2.2) then (ω.2 r).2.2 else y0
    shannonEntropyRVReal yTilde P.toMeasure ≤
      vlc.expectedStopTime Q stateKernel * Real.log (Fintype.card Y : ℝ) := by
  classical
  intro _ _ _ _ P y0 yTilde
  let ySeq : Fin M × (Fin N → X × S × Y) → (Fin N → Y) := fun ω i ↦ (ω.2 i).2.2
  rw [shannonEntropyRVReal_pi_fin (P := P.toMeasure) (U := fun (r : Fin N) ω ↦ yTilde ω r)
    (fun r ↦ (show Measurable fun ω ↦ yTilde ω r from fun _ _ ↦ trivial).aemeasurable)]
  have hstep : ∀ r : Fin N,
      condEntropyRVReal (fun ω ↦ yTilde ω r)
          (fun ω (j : Fin r.1) ↦ yTilde ω ⟨j.1, j.2.trans r.2⟩) P.toMeasure ≤
        (∑ ω : Fin M × (Fin N → X × S × Y),
          if r.1 < vlc.stopTime (ySeq ω) then (P ω).toReal else 0) *
          Real.log (Fintype.card Y : ℝ) := fun r ↦ by
    let U : Fin M × (Fin N → X × S × Y) → Y := fun ω ↦ yTilde ω r
    let V : Fin M × (Fin N → X × S × Y) → (Fin r.1 → Y) :=
      fun ω j ↦ yTilde ω ⟨j.1, j.2.trans r.2⟩
    let q : PMF (Y × (Fin r.1 → Y)) := P.map fun ω ↦ (U ω, V ω)
    have hmU : Measurable U := fun _ _ ↦ trivial
    have hmV : Measurable V := fun _ _ ↦ trivial
    have hmUV : Measurable (fun ω ↦ (U ω, V ω)) := fun _ _ ↦ trivial
    have hprod := shannonEntropyRVReal_prod_eq_right hmU.aemeasurable hmV.aemeasurable
      (P := P.toMeasure)
    have hgroup := pmfShannonEntropyReal_grouping q Prod.snd
    have hp_snd : q.map Prod.snd = P.map V := by rw [PMF.map_comp]; rfl
    have hce : condEntropyRVReal U V P.toMeasure =
        ∑ v : Fin r.1 → Y, if hv : q.map Prod.snd v ≠ 0 then
          (q.map Prod.snd v).toReal * pmfShannonEntropyReal (q.fiberCond Prod.snd v hv)
        else 0 := by
      rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hmUV, shannonEntropyReal_toMeasure,
        shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hmV, shannonEntropyReal_toMeasure,
        ← hp_snd] at hprod
      linarith [hgroup, hprod]
    have hcausal : ∀ ω ω', V ω = V ω' → r.1 < vlc.stopTime (ySeq ω) →
        r.1 < vlc.stopTime (ySeq ω') := by
      intro ω ω' hV hlt; by_contra hnot; simp only [not_lt] at hnot
      let t' := vlc.stopTime (ySeq ω')
      have hagree : ∀ i : Fin t',
          ySeq ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le _)⟩ =
            ySeq ω' ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le _)⟩ := fun i ↦ by
        have hi_r : i.1 < r.1 := lt_of_lt_of_le i.2 hnot
        have hi_T : i.1 < vlc.stopTime (ySeq ω) := hi_r.trans hlt
        have hi_T' : i.1 < vlc.stopTime (ySeq ω') := i.2
        simpa [V, yTilde, ySeq, hi_T, hi_T'] using congr_fun hV ⟨i.1, hi_r⟩
      have hiff := (vlc.stopTime_causal t' (vlc.stopTime_le _) (ySeq ω) (ySeq ω') hagree).mpr rfl
      omega
    let act : (Fin r.1 → Y) → Prop :=
      fun v ↦ ∃ ω₀, V ω₀ = v ∧ r.1 < vlc.stopTime (ySeq ω₀)
    have hsum_le : condEntropyRVReal U V P.toMeasure ≤
        ∑ v : Fin r.1 → Y, (if act v then (P.map V v).toReal else 0) *
          Real.log (Fintype.card Y : ℝ) := by
      rw [hce]; refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hact : act v
      · simp only [hact, ↓reduceIte]
        split_ifs with hv
        · rw [hp_snd]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hinj : Set.InjOn Prod.fst (q.fiberCond Prod.snd v hv).support := by
            intro a ha b hb hab; rw [PMF.support_fiberCond] at ha hb
            exact Prod.ext hab (ha.1.trans hb.1.symm)
          rw [← (pmfShannonEntropyReal_map_eq_iff _ _).2 hinj]
          exact pmfShannonEntropyReal_le_log_card _
        · have hv0 : q.map Prod.snd v = 0 := not_not.mp hv
          rw [← hp_snd, hv0, ENNReal.toReal_zero, zero_mul]
      · simp only [hact, ↓reduceIte, zero_mul]
        split_ifs with hv
        · have hconst : ∀ ω, V ω = v → U ω = y0 := fun ω hV ↦ by
            have hnot : ¬ r.1 < vlc.stopTime (ySeq ω) := fun hlt ↦ hact ⟨ω, hV, hlt⟩
            simp [U, yTilde, ySeq, hnot]
          have hzero : ∀ x : Y × (Fin r.1 → Y), x ≠ (y0, v) →
              q.fiberCond Prod.snd v hv x = 0 := fun ⟨a, v'⟩ hne ↦ by
            by_contra hnz
            have hmem := (PMF.mem_support_iff _ _).mpr hnz
            rw [PMF.support_fiberCond] at hmem
            have hq_nz : q (a, v') ≠ 0 := (PMF.mem_support_iff _ _).mp hmem.2
            have hex : ∃ ω, (U ω, V ω) = (a, v') := by
              by_contra hnone; push Not at hnone
              exact hq_nz (by
                rw [PMF.map_apply, tsum_eq_zero_iff]
                intro ω; simp [Ne.symm (hnone ω)])
            obtain ⟨ω, hω⟩ := hex
            exact hne (Prod.ext ((congrArg Prod.fst hω).symm.trans
              (hconst ω ((congrArg Prod.snd hω).trans hmem.1))) hmem.1)
          have hone : q.fiberCond Prod.snd v hv (y0, v) = 1 := by
            have hts := (q.fiberCond Prod.snd v hv).tsum_coe
            rwa [tsum_eq_single (y0, v) fun x hx ↦ hzero x hx] at hts
          have hpent : pmfShannonEntropyReal (q.fiberCond Prod.snd v hv) = 0 := by
            rw [pmfShannonEntropyReal_def]; refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hx : x = (y0, v)
            · subst hx; simp [hone]
            · simp [hzero x hx]
          rw [hpent, mul_zero]
        · rfl
    refine hsum_le.trans_eq ?_
    rw [← Finset.sum_mul]; congr 1
    have hmul1 : (∑ v : Fin r.1 → Y, if act v then (P.map V v).toReal else 0) =
        ∑ v : Fin r.1 → Y, (P.map V v).toReal * if act v then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hmul1, ← sum_mul_toReal_eq_sum_map P V (fun v ↦ if act v then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hact_iff : act (V ω) ↔ r.1 < vlc.stopTime (ySeq ω) :=
      ⟨fun ⟨ω₀, hV, hlt⟩ ↦ hcausal ω₀ ω hV hlt, fun hlt ↦ ⟨ω, rfl, hlt⟩⟩
    simp [hact_iff]
  refine (Finset.sum_le_sum fun r _ ↦ hstep r).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_comm, VLC.expectedStopTime_def]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hcast : (vlc.stopTime (ySeq ω) : ℝ) =
      ∑ r : Fin N, if r.1 < vlc.stopTime (ySeq ω) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have himg : (Finset.univ.filter fun r : Fin N ↦ r.1 < vlc.stopTime (ySeq ω)).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.range (vlc.stopTime (ySeq ω)) := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hk ↦ ⟨⟨k, hk.trans_le (vlc.stopTime_le _)⟩, hk, rfl⟩⟩
    exact (congrArg Nat.cast
      (by rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, himg, Finset.card_range])).symm
  dsimp only [P]; simp only [ySeq, hcast, Finset.mul_sum, mul_ite, mul_one, mul_zero]

private lemma vlc_decode_eq_of_prefix {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N)
    (y₁ y₂ : Fin N → Y)
    (hagree : ∀ i : Fin (vlc.stopTime y₂),
      y₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₂)⟩ =
        y₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₂)⟩) :
    vlc.decode y₁ = vlc.decode y₂ := by
  have hstop : vlc.stopTime y₁ = vlc.stopTime y₂ :=
    (vlc.stopTime_causal (vlc.stopTime y₂) (vlc.stopTime_le y₂) y₁ y₂ hagree).mpr rfl
  have haux : ∀ (t₁ t₂ : ℕ) (ht : t₁ = t₂) (h1pos : 1 ≤ t₁) (h1le : t₁ ≤ N)
      (h2pos : 1 ≤ t₂) (h2le : t₂ ≤ N)
      (hf : ∀ (k : ℕ) (hk1 : k < t₁) (hk2 : k < t₂),
        y₁ ⟨k, lt_of_lt_of_le hk1 h1le⟩ = y₂ ⟨k, lt_of_lt_of_le hk2 h2le⟩),
      vlc.decoder ⟨t₁ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h1pos Nat.zero_lt_one) h1le⟩
        (fun i ↦ y₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 ((Nat.sub_add_cancel h1pos).le.trans h1le)⟩) =
      vlc.decoder ⟨t₂ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h2pos Nat.zero_lt_one) h2le⟩
        (fun i ↦ y₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 ((Nat.sub_add_cancel h2pos).le.trans h2le)⟩) := by
    intro t₁ t₂ ht h1pos h1le h2pos h2le hf
    subst ht
    congr 1
    exact funext fun i ↦ hf i.1 (lt_of_lt_of_le i.2 (Nat.sub_add_cancel h1pos).le)
      (lt_of_lt_of_le i.2 (Nat.sub_add_cancel h1pos).le)
  rw [VLC.decode_def, VLC.decode_def]
  refine haux (vlc.stopTime y₁) (vlc.stopTime y₂) hstop (vlc.stopTime_pos y₁)
    (vlc.stopTime_le y₁) (vlc.stopTime_pos y₂) (vlc.stopTime_le y₂) fun k _ hk2 ↦ ?_
  exact hagree ⟨k, hk2⟩

private lemma vlc_fano_rate_bound {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty Y] {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    (1 - vlc.errorProb Q stateKernel) *
        (Real.log (M : ℝ) / vlc.expectedStopTime Q stateKernel) ≤
      Real.binEntropy (vlc.errorProb Q stateKernel) + Real.log (Fintype.card Y : ℝ) := by
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := (vlcJointPMF Q stateKernel vlc).toMeasure
  let pe := vlc.errorProb Q stateKernel
  have hET_pos : 0 < vlc.expectedStopTime Q stateKernel :=
    lt_of_lt_of_le zero_lt_one (vlc.one_le_expectedStopTime Q stateKernel)
  have hbin_nn : 0 ≤ Real.binEntropy pe :=
    Real.binEntropy_nonneg (vlc.errorProb_nonneg Q stateKernel) (vlc.errorProb_le_one Q stateKernel)
  have hlogM : Real.log (M : ℝ) ≤ Real.binEntropy pe + pe * Real.log (M : ℝ) +
      vlc.expectedStopTime Q stateKernel * Real.log (Fintype.card Y : ℝ) := by
    rcases Nat.lt_or_ge M 2 with hM1 | hM2
    · have hM_eq : M = 1 := by have := NeZero.pos M; omega
      have hlogY : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
      have hlogM1 : Real.log (M : ℝ) = 0 := by rw [hM_eq, Nat.cast_one, Real.log_one]
      rw [hlogM1, mul_zero, add_zero]
      exact add_nonneg hbin_nn (mul_nonneg hET_pos.le hlogY)
    · let y0 : Y := Classical.arbitrary Y
      let ySeq : Fin M × (Fin N → X × S × Y) → (Fin N → Y) := fun ω i ↦ (ω.2 i).2.2
      let yTilde : Fin M × (Fin N → X × S × Y) → (Fin N → Y) := fun ω r ↦
        if r.1 < vlc.stopTime (ySeq ω) then ySeq ω r else y0
      have hdec_eq : ∀ ω, vlc.decode (yTilde ω) = vlc.decode (ySeq ω) := fun ω ↦
        vlc_decode_eq_of_prefix vlc (yTilde ω) (ySeq ω) fun i ↦ by simp [yTilde]
      have hpe_eq : P.real {ω | vlc.decode (yTilde ω) ≠ ω.1} = pe := by
        dsimp only [pe]
        simp_rw [hdec_eq]
        rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
            by_cases h : vlc.decode (ySeq ω) ≠ ω.1 <;>
              simp [h, (vlcJointPMF Q stateKernel vlc).apply_ne_top ω]),
          VLC.errorProb_def]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases h : vlc.decode (ySeq ω) ≠ ω.1 <;> simp [h, ySeq]
      have hmW : Measurable (Prod.fst : Fin M × (Fin N → X × S × Y) → Fin M) :=
        fun _ _ ↦ trivial
      have hmyT : Measurable yTilde := Measurable.of_eval fun r ↦
        (show Measurable fun ω ↦ yTilde ω r from fun _ _ ↦ trivial)
      have hdec_meas : Measurable (vlc.decode : (Fin N → Y) → Fin M) := Measurable.of_discrete
      have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (U := Prod.fst) (V := yTilde)
        (P := P) (by simpa [Fintype.card_fin] using hM2) hmW.aemeasurable hmyT.aemeasurable
        hdec_meas
      rw [hpe_eq, Fintype.card_fin] at hfano
      have hlogM_le : Real.log ((M : ℝ) - 1) ≤ Real.log (M : ℝ) := Real.log_le_log
        (by have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM2; linarith) (by linarith)
      have hfano' : condEntropyRVReal Prod.fst yTilde P ≤
          Real.binEntropy pe + pe * Real.log (M : ℝ) :=
        hfano.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hlogM_le (vlc.errorProb_nonneg Q stateKernel)))
      have hunif : ∀ w : Fin M,
          (P.map Prod.fst) {w} = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := fun w ↦ by
        rw [PMF.toMeasure_map _ _ hmW, map_fst_vlcJointPMF,
          PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w), PMF.uniformFintype_apply]
      have hW_ent : shannonEntropyRVReal Prod.fst P = Real.log (M : ℝ) := by
        rw [shannonEntropyRVReal_def,
          (shannonEntropyReal_eq_log_card_iff (P.map Prod.fst)).2 hunif, Fintype.card_fin]
      have hmi1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmW.aemeasurable hmyT.aemeasurable
        (P := P)
      have hmi2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmyT.aemeasurable hmW.aemeasurable
        (P := P)
      rw [mutualInfoRV_comm hmyT.aemeasurable hmW.aemeasurable] at hmi2
      linarith [vlc_stopped_process_entropy_le Q stateKernel vlc,
        condEntropyRVReal_nonneg yTilde Prod.fst P]
  have h1 : (1 - pe) * (Real.log (M : ℝ) / vlc.expectedStopTime Q stateKernel) =
      ((1 - pe) * Real.log (M : ℝ)) / vlc.expectedStopTime Q stateKernel := by ring
  rw [h1, div_le_iff₀ hET_pos]
  have hle_bin : Real.binEntropy pe ≤ Real.binEntropy pe * vlc.expectedStopTime Q stateKernel :=
    le_mul_of_one_le_right hbin_nn (vlc.one_le_expectedStopTime Q stateKernel)
  nlinarith

/-- Any achievable VLC rate for a channel with finite alphabets satisfies `R ≤ Real.log |Y|`. -/
theorem isAchievableRate_le_log_card {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty Y] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) {R : ℝ}
    (hR : IsAchievableRate Q stateKernel R) : R ≤ Real.log (Fintype.card Y : ℝ) := by
  rw [isAchievableRate_iff] at hR
  by_contra hlt; push Not at hlt
  obtain ⟨_, M, N, hM, m, vlc, _, hpe, hrate⟩ := hR
  let ε := (R - Real.log (Fintype.card Y : ℝ)) / 2
  have hlim : Filter.Tendsto (fun n ↦ (1 - (vlc n).errorProb Q stateKernel) * (R - ε) -
      Real.binEntropy ((vlc n).errorProb Q stateKernel)) Filter.atTop
      (nhds ((1 - 0) * (R - ε) - Real.binEntropy 0)) :=
    ((tendsto_const_nhds.sub hpe).mul tendsto_const_nhds).sub
      (Real.binEntropy_continuous.tendsto 0 |>.comp hpe)
  rw [sub_zero, one_mul, Real.binEntropy_zero, sub_zero] at hlim
  have hev := hlim.eventually
    (lt_mem_nhds (a := Real.log (Fintype.card Y : ℝ)) (by dsimp only [ε]; linarith))
  obtain ⟨n, h1, h2⟩ := ((hrate ε (by dsimp only [ε]; linarith)).and_eventually hev).exists
  have hbound := vlc_fano_rate_bound Q stateKernel (vlc n)
  have hmul : (1 - (vlc n).errorProb Q stateKernel) * (R - ε) ≤
      (1 - (vlc n).errorProb Q stateKernel) *
        (Real.log (M n : ℝ) / (vlc n).expectedStopTime Q stateKernel) :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ((vlc n).errorProb_le_one Q stateKernel))
  linarith

/-- The set `closure (convexHull ℝ {R | IsAchievableRate delayChannel delayStateKernel R})` is
bounded above by `Real.log 2`. -/
theorem bddAbove_achievableRate_delayChannel :
    BddAbove (closure (convexHull ℝ
      {R : ℝ | IsAchievableRate delayChannel delayStateKernel R})) := by
  refine ⟨Real.log 2, fun R hR ↦ ?_⟩
  have hsub : {R : ℝ | IsAchievableRate delayChannel delayStateKernel R} ⊆ Set.Iic (Real.log 2) :=
    fun r hr ↦ by
      simpa [Fintype.card_bool] using isAchievableRate_le_log_card delayChannel delayStateKernel hr
  exact closure_minimal (convexHull_min hsub (convex_Iic (Real.log 2))) isClosed_Iic hR

end CapacityUpperBound

/-! ### Achievability headlines for `delayChannel` -/

section Achievability

private def goodDelayVLC (n : ℕ) : VLC Bool Bool (2 ^ (3 * n + 1)) (4 * n + 1) :=
  (exists_good_delay_vlc n).choose

private lemma goodDelayVLC_spec (n : ℕ) :
    0 < (goodDelayVLC n).errorProb delayChannel delayStateKernel ∧
    (goodDelayVLC n).errorProb delayChannel delayStateKernel ≤ 2 * (3 / 5 : ℝ) ^ n ∧
    (goodDelayVLC n).expectedStopTime delayChannel delayStateKernel = (4 * n + 1 : ℝ) :=
  (exists_good_delay_vlc n).choose_spec

private lemma delayVLC_N_le_pow_four (n : ℕ) (hn : 2 ≤ n) : 4 * n + 1 ≤ n ^ 4 := by
  have h8n : 8 ≤ n ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hn 3)
  nlinarith [show n ^ 4 = n * n ^ 3 by ring]

private lemma delayVLC_rate_frequently (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in Filter.atTop, (3 / 4 : ℝ) * Real.log 2 - ε ≤
      Real.log ((2 ^ (3 * n + 1) : ℕ) : ℝ) /
        (goodDelayVLC n).expectedStopTime delayChannel delayStateKernel := by
  refine Filter.Frequently.of_forall fun n ↦ ?_
  rw [(goodDelayVLC_spec n).2.2]
  have hlogM : Real.log ((2 ^ (3 * n + 1) : ℕ) : ℝ) = ((3 * n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlogM, mul_div_right_comm]
  have h4n : (0 : ℝ) < 4 * n + 1 := by positivity
  have hfrac : (3 / 4 : ℝ) ≤ ((3 * n + 1 : ℕ) : ℝ) / (4 * n + 1 : ℝ) := by
    rw [le_div_iff₀ h4n]; push_cast; linarith
  linarith [mul_le_mul_of_nonneg_right hfrac (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

/-- Rate `(3 / 4) * Real.log 2` is achievable on `delayChannel` via `exists_good_delay_vlc`. -/
theorem delayChannel_achievable_rate :
    IsAchievableRate delayChannel delayStateKernel ((3 / 4 : ℝ) * Real.log 2) := by
  rw [isAchievableRate_iff]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
    fun n ↦ 2 ^ (3 * n + 1), fun n ↦ 4 * n + 1, fun n ↦ ⟨by positivity⟩, 4, goodDelayVLC,
    delayVLC_N_le_pow_four, ?_, delayVLC_rate_frequently⟩
  refine squeeze_zero (fun n ↦ (goodDelayVLC_spec n).1.le)
    (fun n ↦ (goodDelayVLC_spec n).2.1) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (3 / 5 : ℝ) < 1)).const_mul 2

/-- Feedback capacity of `delayChannel` is at least `(3 / 4) * Real.log 2`
(strictly greater than `(1 / 2) * Real.log 2`). -/
theorem delayChannel_le_feedbackCapacity :
    (3 / 4 : ℝ) * Real.log 2 ≤ feedbackCapacity delayChannel delayStateKernel := by
  rw [feedbackCapacity_def]
  exact le_csSup bddAbove_achievableRate_delayChannel
    (subset_closure (subset_convexHull _ _ delayChannel_achievable_rate))

/-- Error exponent `(1 / 4) * Real.log (5 / 3)` is achievable at rate `(3 / 4) * Real.log 2` on
`delayChannel`. -/
theorem delayChannel_achievable_errorExponent_pointwise :
    IsAchievableErrorExponent delayChannel delayStateKernel
      ((3 / 4 : ℝ) * Real.log 2) ((1 / 4 : ℝ) * Real.log (5 / 3)) := by
  rw [isAchievableErrorExponent_iff]
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun n ↦ 2 ^ (3 * n + 1), fun n ↦ 4 * n + 1, fun n ↦ ⟨by positivity⟩, 4, goodDelayVLC,
    delayVLC_N_le_pow_four, fun K ↦ (Filter.eventually_atTop.2 ⟨K, fun n hn ↦
      (Nat.lt_two_pow_self (n := K)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))⟩).frequently,
    delayVLC_rate_frequently, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.log (5 / 3) + 4 * Real.log 2) / (4 * ε))
  refine Filter.eventually_atTop.2 ⟨N₀, fun n hn ↦ Or.inr ?_⟩
  rw [(goodDelayVLC_spec n).2.2]
  have hlog_le : Real.log ((goodDelayVLC n).errorProb delayChannel delayStateKernel) ≤
      Real.log 2 - (n : ℝ) * Real.log (5 / 3) := by
    calc Real.log ((goodDelayVLC n).errorProb delayChannel delayStateKernel)
        ≤ Real.log (2 * (3 / 5 : ℝ) ^ n) :=
          Real.log_le_log (goodDelayVLC_spec n).1 (goodDelayVLC_spec n).2.1
      _ = Real.log 2 + (n : ℝ) * Real.log (3 / 5) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ = Real.log 2 - (n : ℝ) * Real.log (5 / 3) := by
          rw [show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have h4n : (0 : ℝ) < 4 * n + 1 := by positivity
  have hnum_le : ((n : ℝ) * Real.log (5 / 3) - Real.log 2) ≤
      -Real.log ((goodDelayVLC n).errorProb delayChannel delayStateKernel) := by linarith
  have hdiff_le : (1 / 4 : ℝ) * Real.log (5 / 3) -
      ((n : ℝ) * Real.log (5 / 3) - Real.log 2) / (4 * n + 1 : ℝ) ≤ ε := by
    have hEq : (1 / 4 : ℝ) * Real.log (5 / 3) -
        ((n : ℝ) * Real.log (5 / 3) - Real.log 2) / (4 * n + 1 : ℝ) =
        (Real.log (5 / 3) + 4 * Real.log 2) / (4 * (4 * n + 1 : ℝ)) := by
      field_simp [h4n.ne']; ring
    rw [hEq, div_le_iff₀ (by positivity)]
    have hN₀' : (Real.log (5 / 3) + 4 * Real.log 2) ≤ 4 * ε * (N₀ : ℝ) := by
      have := mul_lt_mul_of_pos_right hN₀ (by positivity : 0 < 4 * ε)
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  linarith [div_le_div_of_nonneg_right hnum_le h4n.le]

/-- There exists an achievable error exponent function `E : ℝ → ℝ` for `delayChannel` satisfying
`E ((3 / 4) * Real.log 2) = (1 / 4) * Real.log (5 / 3)`. -/
theorem delayChannel_achievable_errorExponent_fn :
    ∃ E : ℝ → ℝ,
      (∀ R > 0, IsAchievableErrorExponent delayChannel delayStateKernel R (E R)) ∧
      E ((3 / 4 : ℝ) * Real.log 2) = (1 / 4 : ℝ) * Real.log (5 / 3) := by
  let R₀ : ℝ := (3 / 4 : ℝ) * Real.log 2
  let E₀ : ℝ := (1 / 4 : ℝ) * Real.log (5 / 3)
  refine ⟨fun R ↦ if R ≤ R₀ then E₀ else 0, fun R hR ↦ ?_, by simp [R₀, E₀]⟩
  by_cases hle : R ≤ R₀
  · simp only [hle, ↓reduceIte]
    rw [isAchievableErrorExponent_iff]
    obtain ⟨_, M, N, hM, m, vlc, hN, hM_inf, hrate, hexp⟩ :=
      (isAchievableErrorExponent_iff _ _ _ _).mp delayChannel_achievable_errorExponent_pointwise
    exact ⟨hR, M, N, hM, m, vlc, hN, hM_inf,
      fun ε hε ↦ (hrate ε hε).mono fun n hn ↦ by dsimp only [R₀] at hle; linarith, hexp⟩
  · simp only [hle, ↓reduceIte]
    rw [isAchievableErrorExponent_iff]
    let M : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
    let vlc : ∀ n, VLC Bool Bool (M n) 1 := fun n ↦
      { encoder := fun _ _ _ ↦ false
        decoder := fun _ _ ↦ 0
        stopTime := fun _ ↦ 1
        stopTime_pos := fun _ ↦ le_rfl
        stopTime_le := fun _ ↦ le_rfl
        stopTime_causal := fun _ _ _ _ _ ↦ Iff.rfl }
    have hET : ∀ n, (vlc n).expectedStopTime delayChannel delayStateKernel = 1 := fun n ↦ by
      rw [VLC.expectedStopTime_def]
      have hs : ∀ ω : Fin (M n) × (Fin 1 → Bool × Bool × Bool),
          ((vlc n).stopTime (fun i ↦ (ω.2 i).2.2) : ℝ) = 1 := fun _ ↦ by
        dsimp [vlc]; norm_num
      simp_rw [hs, mul_one, (vlcJointPMF delayChannel delayStateKernel (vlc n)).sum_toReal_eq_one]
    refine ⟨hR, M, fun _ ↦ 1, fun n ↦ ⟨by positivity⟩, 1, vlc,
      fun n hn ↦ by dsimp only; rw [pow_one]; omega,
      fun K ↦ (Filter.eventually_atTop.2 ⟨K, fun n hn ↦ (Nat.lt_two_pow_self (n := K)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))⟩).frequently,
      fun ε hε ↦ ?_, fun ε hε ↦ Filter.eventually_atTop.2 ⟨0, fun n _ ↦ Or.inr ?_⟩⟩
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R / Real.log 2)
      refine (Filter.eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩).frequently
      rw [hET n, div_one]; dsimp only [M]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : R < (N₀ : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hN₀
      have h2 : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hn
      nlinarith
    · rw [hET n, div_one]
      have hpe_pos : 0 < (vlc n).errorProb delayChannel delayStateKernel :=
        vlc_errorProb_pos_of_two_le
          (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) _
      have hlog_le : Real.log ((vlc n).errorProb delayChannel delayStateKernel) ≤ 0 :=
        Real.log_nonpos hpe_pos.le ((vlc n).errorProb_le_one delayChannel delayStateKernel)
      linarith

end Achievability

end Papers.arxiv_2202_09933

end
