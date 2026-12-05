module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_02553.ApproximateAgreement
public import Papers.arxiv_2203_02553.CrusaderPulseSync
public import Papers.arxiv_2203_02553.LowerBoundGeneral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2203.02553`)

This module establishes unconditional, non-degenerate joint-hypothesis witnesses on concrete
intended-domain instances for every headline structure and theorem in the formalization:

- `witness_cb_apa_n5`: concrete `n = 5, f = 2` execution of Algorithm `CB`, Algorithm `APA`,
  `thm_apa`, and `cor_apa` with positive initial spread `4` and two corrupted nodes.
- `witness_tcb_cps_n3`: concrete `n = 3, f = 1, ϑ = 11/10, d = 1, u = 1/10` execution of
  `TCBExecution` and `CPSExecution` invoking `cor_sync` with optimal `(S, T)`.
- `witness_lb_three_tight`: concrete `n = 3, f = 1` protocol attaining the exact lower bound
  `S = 2 * uTilde / 3`, witnessing `lemma_lbinduction2`, `thm_lb_three_det`, and
  `thm_lb_three_rand`.
- `witness_lb_general_n6` & `witness_counterexample_n6_u0`: concrete `n = 6, f = 2` witnesses for
  `thm_lb_general_det` (under `(1 - 1 / ϑ) * d ≤ u`) and `counterexample_thm_lb_n6_u0` (at
  `u = 0` with non-identity clocks and active Byzantine message injection).
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Witness 1: `CB`, `APA`, `thm_apa`, and `cor_apa` on `n = 5, f = 2` -/

/-- Unconditional non-degenerate witness for Algorithm `CB`, Algorithm `APA`, `thm_apa`, and
`cor_apa` on `n = 5` nodes with `f = 2 = halfFaultBound 5` corrupted nodes (`{3, 4}`), honest set
`H = {0, 1, 2}`, initial honest inputs `(0, 1, 4)` of spread `4`, and target precision `ε = 1/4`. -/
theorem witness_cb_apa_n5 :
    let H : Finset (Fin 5) := {0, 1, 2}
    let hH : H.Nonempty := ⟨0, by decide⟩
    let sig := idealSignatureScheme (Fin 5) ℝ
    let r : Fin 5 → ℝ := fun v ↦
      match v.val with
      | 0 => 0
      | 1 => 1
      | 2 => 4
      | 3 => 100
      | _ => -50
    let adv : Fin 5 → CBRushingAdversary (Fin 5) ℝ (Fin 5 × ℝ) := fun w ↦
      if w ∈ H then ⟨fun _ ↦ none, fun _ _ ↦ none⟩
      else ⟨fun u ↦ if u = 0 then some (r w, sig.sign (sig.sk w) (r w)) else none,
        fun _ _ ↦ none⟩
    spread H hH r = 4 ∧
    (∀ w : Fin 5, IsCrusaderBroadcastOutput H w (r w) (fun v ↦ cbOutput sig H w (r w) (adv w) v)) ∧
    spread H hH (fun v ↦ apaMidpoint (halfFaultBound 5)
      (fun w ↦ cbOutput sig H w (r w) (adv w) v)) ≤ 2 ∧
    (∀ v ∈ H, apaMidpoint (halfFaultBound 5)
      (fun w ↦ cbOutput sig H w (r w) (adv w) v) ∈ Set.Icc (0 : ℝ) 4) ∧
    spread H hH (iteratedApaOutput sig H (fun _ ↦ adv) r (Nat.ceil (Real.logb 2 (4 / (1 / 4))))) ≤
      1 / 4 := by
  intro H hH sig r adv
  have hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card (Fin 5)) := by
    rw [Fintype.card_fin, halfFaultBound_five]
    decide
  have hmin : honestMin H hH r = 0 := by
    apply le_antisymm
    · exact honestMin_le H hH r (by decide : (0 : Fin 5) ∈ H)
    · refine le_honestMin fun v hv ↦ ?_
      fin_cases v <;> simp_all [H, r]
  have hmax : honestMax H hH r = 4 := by
    apply le_antisymm
    · refine honestMax_le fun v hv ↦ ?_
      fin_cases v <;> simp_all [H, r]
    · exact le_honestMax H hH r (by decide : (2 : Fin 5) ∈ H)
  have hsp : spread H hH r = 4 := by
    rw [spread_eq, hmax, hmin]; norm_num
  have hunf : ∀ (x : Fin 5 → ℝ) (w : Fin 5), (adv w).Unforgeable sig H w (x w) := by
    intro x w
    refine CBRushingAdversary.unforgeable_mk (fun hw u b σ h1 _ ↦ ?_) (fun hw _ u b σ h2 _ ↦ ?_)
    · simp only [adv, hw, ↓reduceIte] at h1; cases h1
    · simp only [adv, hw, ↓reduceIte] at h2; cases h2
  have hcb : ∀ w : Fin 5,
      IsCrusaderBroadcastOutput H w (r w) (fun v ↦ cbOutput sig H w (r w) (adv w) v) :=
    fun w ↦ cbOutput_isCrusaderBroadcast sig H w (r w) (adv w) (hunf r w)
  have hapa := thm_apa (hH := hH) sig hF r adv (hunf r) 4
  have hcor := cor_apa (hH := hH) sig hF r (fun _ ↦ adv) (fun i w ↦ hunf _ w)
    (ℓ := 4) (ε := 1 / 4) (by norm_num)
  refine ⟨hsp, hcb, ?_, ?_, hcor.consistency (le_of_eq hsp)⟩
  · have h2 := hapa.consistency (le_of_eq hsp)
    simpa only [Fintype.card_fin] using (show spread H hH _ ≤ 4 / 2 from h2).trans (by norm_num)
  · intro v hv
    have hval := hapa.validity (le_of_eq hsp) v hv
    rw [hmin, hmax] at hval
    simpa only [Fintype.card_fin] using hval

/-! ### Witness 2: `TCBExecution`, `CPSExecution`, and `cor_sync` on `n = 3, f = 1` -/

/-- Unconditional non-degenerate witness for `TCBExecution`, `CPSExecution`, and `cor_sync` on
`n = 3` nodes (`f = 1 = halfFaultBound 3`, `H = {0, 1}`), `ϑ = 11 / 10`, `d = 1`, `u = 1 / 10`,
with `S = cpsOptSkew (11 / 10) 1 (1 / 10)` and `T = cpsOptPeriod (11 / 10) 1 (1 / 10)`. -/
theorem witness_tcb_cps_n3 :
    let ϑ : ℝ := 11 / 10
    let d : ℝ := 1
    let u : ℝ := 1 / 10
    let S := cpsOptSkew ϑ d u
    let T := cpsOptPeriod ϑ d u
    let Pmin := (T + (ϑ - 1) * (d - u) - S) / ϑ
    let Pmax := T + ϑ * S + u
    let H : Finset (Fin 3) := {0, 1}
    let hH : H.Nonempty := ⟨0, by decide⟩
    let clocks : Fin 3 → HardwareClock ϑ := fun v ↦
      if v = 2 then HardwareClock.linear 0 ϑ (le_refl 0) (by norm_num) (le_refl ϑ)
      else HardwareClock.identity (by norm_num)
    let sig := idealSignatureScheme (Fin 3) ℕ
    ∃ ex : CPSExecution d u ϑ S T H clocks sig,
      IsPulseSyncSchedule H hH S Pmin Pmax ex.pulseTime ∧
      (d ≤ T ∧ T ≤ 32 * d) ∧
      (2 * (u + (ϑ - 1) * d) ≤ S ∧ S ≤ 14 * (u + (ϑ - 1) * d)) ∧
      (d ≤ Pmin ∧ Pmin ≤ 32 * d) ∧
      (Pmin + 2 * S ≤ Pmax ∧ Pmax ≤ Pmin + 3 * S) := by
  intro ϑ d u S T Pmin Pmax H hH clocks sig
  have hϑ1 : (1 : ℝ) < ϑ := by norm_num [ϑ]
  have hϑ11 : ϑ ≤ 111 / 100 := by norm_num [ϑ]
  have hd : (0 : ℝ) < d := by norm_num [d]
  have hu : (0 : ℝ) ≤ u := by norm_num [u]
  have h2u : 2 * u ≤ d := by norm_num [u, d]
  have hcor := cor_sync (P := Fin 3) (PK := Fin 3) (SK := Fin 3) (Sig := Fin 3 × ℕ)
    hϑ1 hϑ11 hd hu h2u
  obtain ⟨hT_b, hS_b, hPmin_b, hPmax_b, hsync_fn⟩ := hcor
  have hS0 : 0 ≤ S := by linarith [hS_b.1]
  have hT0 : 0 ≤ T := by linarith [hT_b.1]
  have hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin, halfFaultBound_three]
    decide
  have hclk_hon : ∀ v ∈ H, ∀ t : ℝ, clocks v t = t := by
    intro v hv t
    have hne : v ≠ 2 := by fin_cases v <;> simp_all [H]
    simp only [clocks, hne, ↓reduceIte, HardwareClock.identity_apply]
  let c : ℝ := (ϑ - 1) * S + u
  have hc0 : 0 ≤ c := by dsimp only [c]; nlinarith
  let step : ℝ := c + T
  have hstep0 : 0 ≤ step := by dsimp only [step]; linarith
  let pFun : Fin 3 → ℕ → ℝ := fun _ r ↦ S + (r : ℝ) * step
  have hp0 : ∀ r : ℕ, 0 ≤ S + (r : ℝ) * step := fun r ↦ by positivity
  let mkTcb : (r : ℕ) → (w : Fin 3) →
      TCBExecution d u ϑ S H clocks sig w r (fun v ↦ pFun v r) := fun r w ↦
    if hw : w ∈ H then
      let pr : ℝ := S + (r : ℝ) * step
      let tw : ℝ := pr + ϑ * S
      let tv : ℝ := tw + d
      let pay := sig.sign (sig.sk w) r
      { messages :=
          {e | (e.src = w ∧ e.dst ∈ H ∧ e.payload = pay ∧ e.sendTime = tw ∧ e.recvTime = tv) ∨
               (e.src ∈ H ∧ e.src ≠ w ∧ e.dst ∈ H ∧ e.payload = pay ∧ e.sendTime = tv ∧
                 e.recvTime = tv + d)}
        dealerSendTime := tw
        firstDirect := fun v ↦ if v ∈ H then some tv else none
        pulse_nonneg := fun _ _ ↦ hp0 r
        msg_valid := by
          intro e he
          rcases he with ⟨_, _, hpay, hs, hr⟩ | ⟨_, _, _, hpay, hs, hr⟩
          · refine ⟨hpay ▸ sig.correct w r, by nlinarith [hp0 r], ?_, ?_⟩
            · rw [hs, hr]; linarith
            · rw [hs, hr]; linarith
          · refine ⟨hpay ▸ sig.correct w r, by nlinarith [hp0 r], ?_, ?_⟩
            · rw [hs, hr]; linarith
            · rw [hs, hr]; linarith
        honest_dealer_time := fun _ ↦ by
          refine ⟨by nlinarith [hp0 r], ?_⟩
          rw [hclk_hon w hw, hclk_hon w hw]
        honest_dealer_sends := fun _ v hv ↦
          ⟨⟨w, v, pay, tw, tv⟩, Or.inl ⟨rfl, hv, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        honest_dealer_unique := fun _ e he hsrc ↦ by
          rcases he with ⟨_, _, _, hs, _⟩ | ⟨_, hne, _, _, _, _⟩
          · exact hs
          · exact absurd hsrc hne
        unforgeable := fun _ e he hne ↦ by
          rcases he with ⟨hsrc, _, _, _, _⟩ | ⟨_, _, _, _, hs, _⟩
          · exact absurd hsrc hne
          · rw [hs]; dsimp only [tv]; linarith
        firstDirect_some := fun v hv t ht ↦ by
          simp only [hv, ↓reduceIte, Option.some.injEq] at ht
          subst ht
          refine ⟨⟨⟨w, v, pay, tw, tv⟩, Or.inl ⟨rfl, hv, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · rw [hclk_hon v hv, hclk_hon v hv]; dsimp only [tv, tw, pr, pFun]; nlinarith
          · rw [hclk_hon v hv, hclk_hon v hv]; dsimp only [tv, tw, pr, pFun]; nlinarith
          · intro e he hsrc _ _ _
            rcases he with ⟨_, _, _, _, hr⟩ | ⟨_, hne, _, _, _, _⟩
            · exact le_of_eq hr.symm
            · exact absurd hsrc hne
        firstDirect_none := fun v hv hnone ↦ by simp only [hv, ↓reduceIte] at hnone; cases hnone
        honest_echo := fun v hv hne t ht z hz ↦ by
          simp only [hv, ↓reduceIte, Option.some.injEq] at ht
          subst ht
          exact ⟨⟨v, z, pay, tv, tv + d⟩, Or.inr ⟨hv, hne, hz, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ }
    else
      { messages := ∅
        dealerSendTime := 0
        firstDirect := fun _ ↦ none
        pulse_nonneg := fun _ _ ↦ hp0 r
        msg_valid := fun _ h ↦ False.elim h
        honest_dealer_time := fun h ↦ absurd h hw
        honest_dealer_sends := fun h ↦ absurd h hw
        honest_dealer_unique := fun h ↦ absurd h hw
        unforgeable := fun h ↦ absurd h hw
        firstDirect_some := fun _ _ _ ht ↦ by cases ht
        firstDirect_none := fun _ _ _ _ h ↦ False.elim h
        honest_echo := fun _ _ _ _ ht ↦ by cases ht }
  have hdelta_hon : ∀ r : ℕ, ∀ w ∈ H, ∀ v ∈ H, (mkTcb r w).deltaEst v = some c := by
    intro r w hw v hv
    rw [TCBExecution.deltaEst_eq_map_outputRecvTime]
    have hsp0 : spread H hH (fun x ↦ pFun x r) ≤ S := by
      rw [spread_le_iff]
      intro a _ b _
      simp only [pFun]; linarith
    obtain ⟨t_v, hout, _, _, _, _⟩ :=
      (mkTcb r w).lem_correctscb1 (hH := hH) hϑ1 hu h2u hS0 hsp0 hw hv
    have hfd_tv := (mkTcb r w).firstDirect_eq_some_of_outputRecvTime hout
    have hfd_val : (mkTcb r w).firstDirect v = some (S + (r : ℝ) * step + ϑ * S + d) := by
      simp only [mkTcb, hw, ↓reduceDIte, hv, ↓reduceIte]
    have htv_eq : t_v = S + (r : ℝ) * step + ϑ * S + d :=
      Option.some.inj (hfd_tv.symm.trans hfd_val)
    rw [hout, htv_eq, Option.map_some, hclk_hon v hv, hclk_hon v hv]
    congr 1
    dsimp only [pFun, c]
    ring
  have hdelta_fault : ∀ r : ℕ, ∀ v ∈ H, (mkTcb r 2).deltaEst v = none := by
    intro r v _
    rw [TCBExecution.deltaEst_eq_map_outputRecvTime]
    have h2 : (2 : Fin 3) ∉ H := by decide
    have hfd : (mkTcb r 2).firstDirect v = none := by
      simp only [mkTcb, h2, ↓reduceDIte]
    rw [(mkTcb r 2).outputRecvTime_eq_none_of_firstDirect_none hfd]
    rfl
  have hmid_eq : ∀ r : ℕ, ∀ v ∈ H,
      apaMidpoint (halfFaultBound (Fintype.card (Fin 3))) (fun w ↦ (mkTcb r w).deltaEst v) = c := by
    intro r v hv
    have hbot : apaBotCount (fun w ↦ (mkTcb r w).deltaEst v) ≤
        halfFaultBound (Fintype.card (Fin 3)) :=
      apaBotCount_le_of_honest hF fun w hw ↦ by rw [hdelta_hon r w hw v hv]; rfl
    have heq_c : ∀ w : Fin 3, ∀ y : ℝ, (mkTcb r w).deltaEst v = some y → y = c := by
      intro w y hy
      by_cases hw : w ∈ H
      · rw [hdelta_hon r w hw v hv, Option.some.injEq] at hy
        exact hy.symm
      · have hw2 : w = 2 := by fin_cases w <;> simp_all [H]
        rw [hw2, hdelta_fault r v hv] at hy
        cases hy
    obtain ⟨w₁, w₂, t₁, t₂, h1, h2, hmid, _⟩ :=
      exists_apaMidpoint_map_monoOn
        (two_mul_halfFaultBound_lt (by decide : 0 < Fintype.card (Fin 3)))
        hbot (fun w y hy ↦ by rw [heq_c w y hy]; exact hc0) (f := id) monotoneOn_id
    rw [hmid, heq_c w₁ t₁ h1, heq_c w₂ t₂ h2]
    ring
  let ex : CPSExecution d u ϑ S T H clocks sig :=
    { pulseTime := pFun
      tcb := mkTcb
      init_sync := fun v hv ↦ by
        rw [hclk_hon v hv 0]
        exact ⟨le_refl 0, hS0⟩
      pulse_zero := fun v hv ↦ by
        refine ⟨by simp only [pFun, Nat.cast_zero, zero_mul, add_zero]; exact hS0, ?_⟩
        rw [hclk_hon v hv]
        simp only [pFun, Nat.cast_zero, zero_mul, add_zero]
      pulse_succ := fun r v hv ↦ by
        refine ⟨hp0 (r + 1), ?_⟩
        rw [hclk_hon v hv, hclk_hon v hv, hmid_eq r v hv]
        dsimp only [pFun, step]
        push_cast; ring }
  exact ⟨ex, hsync_fn H hH hF clocks sig ex, hT_b, hS_b, hPmin_b, hPmax_b⟩

/-! ### Witness 3: tight `n = 3` lower-bound protocol & `n = 6` general/counterexample witnesses -/

/-- Silent periodic deterministic pulse protocol emitting its `(r + 1)`-th pulse at local time
`10 * (r + 1)` and sending no messages (used for tight non-vacuity witnesses of `thm:lb`). -/
def silentPeriodicProto (P : Type*) : DetPulseProtocol P Unit where
  sends _ _ := ∅
  pulseLocalTime _ _ r := 10 * ((r : ℝ) + 1)
  sends_nonneg _ _ _ h := False.elim h
  pulse_nonneg _ _ _ := by positivity
  sends_causal _ _ _ _ _ _ _ := Iff.rfl
  sends_causal_lt _ _ _ _ _ _ _ := Iff.rfl
  sends_finite _ _ _ _ := Set.finite_empty.subset fun _ h ↦ h.1

/-- Tight unconditional witness for `lemma_lbinduction2`, `thm_lb_three_det`, and
`thm_lb_three_rand` on `n = 3`, `ϑ = 11 / 10`, `d = 1`, `uTilde = 3 / 5`, where
`silentPeriodicProto (Fin 3)` attains exact skew `S = 2 * uTilde / 3 = 2 / 5` and period
`Pmin = 48 / 5 > 0`, `Pmax = 52 / 5`. -/
theorem witness_lb_three_tight :
    let ϑ : ℝ := 11 / 10
    let d : ℝ := 1
    let uTilde : ℝ := 3 / 5
    let hϑ : 1 < ϑ := by norm_num
    let hu0 : 0 ≤ uTilde := by norm_num
    let proto := silentPeriodicProto (Fin 3)
    let S : ℝ := 2 * uTilde / 3
    let Pmin : ℝ := 10 - S
    let Pmax : ℝ := 10 + S
    (∀ i : Fin 3, IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i) S Pmin Pmax
      (lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i))) ∧
    2 * uTilde / 3 ≤ S ∧
    (2 * uTilde / 3 ≤ ∑ _ω ∈ (Finset.univ : Finset (Fin 2)),
      ((1 / 2 : ℝ)) * ((1 / 3 : ℝ) * ∑ _i : Fin 3, S)) := by
  intro ϑ d uTilde hϑ hu0 proto S Pmin Pmax
  have hd : 0 < d := by norm_num [d]
  have hud : uTilde ≤ d := by norm_num [uTilde, d]
  have hPmin : 0 < Pmin := by norm_num [Pmin, S, uTilde]
  have hsync : ∀ i : Fin 3, IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i) S Pmin Pmax
      (lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i)) := by
    intro i
    have hinv_b : ∀ v : Fin 3, ∀ r : ℕ,
        10 * ((r : ℝ) + 1) - S ≤
          lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v r ∧
        lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v r ≤
          10 * ((r : ℝ) + 1) := by
      intro v r
      rw [lbPulseRealTime_eq]
      exact lbClock_inv_bounds ϑ uTilde hϑ hu0 i v (by positivity)
    refine ⟨fun v _ r ↦ by rw [lbPulseRealTime_eq]; exact HardwareClock.inv_nonneg _ _, ?_, hPmin,
      ?_, ?_⟩
    · intro r
      rw [spread_le_iff]
      intro v _ w _
      linarith [(hinv_b v r).2, (hinv_b w r).1]
    · intro r
      have hmin : 10 * (((r + 1 : ℕ) : ℝ) + 1) - S ≤
          honestMin (lbHonest i) (lbHonest_nonempty i)
            (fun v ↦ lbPulseRealTime proto ϑ d uTilde hϑ hu0 i
              (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v (r + 1)) :=
        le_honestMin fun v _ ↦ (hinv_b v (r + 1)).1
      have hmax : honestMax (lbHonest i) (lbHonest_nonempty i)
            (fun v ↦ lbPulseRealTime proto ϑ d uTilde hϑ hu0 i
              (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v r) ≤ 10 * ((r : ℝ) + 1) :=
        honestMax_le fun v _ ↦ (hinv_b v r).2
      push_cast at hmin; linarith
    · intro r
      have hmax : honestMax (lbHonest i) (lbHonest_nonempty i)
            (fun v ↦ lbPulseRealTime proto ϑ d uTilde hϑ hu0 i
              (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v (r + 1)) ≤
            10 * (((r + 1 : ℕ) : ℝ) + 1) :=
        honestMax_le fun v _ ↦ (hinv_b v (r + 1)).2
      have hmin : 10 * ((r : ℝ) + 1) - S ≤
          honestMin (lbHonest i) (lbHonest_nonempty i)
            (fun v ↦ lbPulseRealTime proto ϑ d uTilde hϑ hu0 i
              (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v r) :=
        le_honestMin fun v _ ↦ (hinv_b v r).1
      push_cast at hmax; linarith
  have hdet := thm_lb_three_det proto ϑ d uTilde hϑ hu0 hd hud hPmin hsync
  have hrand := (thm_lb_three_rand (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ by norm_num) (by rw [Fin.sum_univ_two]; norm_num) (fun _ ↦ proto)
    hϑ hd hu0 hud (S := fun _ _ ↦ S) (Pmin := fun _ ↦ Pmin) (Pmax := fun _ ↦ Pmax)
    (fun _ _ ↦ hPmin) (fun _ _ i ↦ hsync i)).1
  exact ⟨hsync, hdet, hrand⟩

/-- Unconditional non-degenerate witness for `thm_lb_general_det` on `n = 6` nodes (`ϑ = 11/10`,
`d = 1`, `u = 1/10`, `uTilde = 3/5`, satisfying `(1 - 1 / ϑ) * d = 1/11 ≤ 1/10 = u`). -/
theorem witness_lb_general_n6 :
    let ϑ : ℝ := 11 / 10
    let d : ℝ := 1
    let u : ℝ := 1 / 10
    let uTilde : ℝ := 3 / 5
    let hϑ : 1 < ϑ := by norm_num
    let hd : 0 < d := by norm_num
    let hu0 : 0 ≤ uTilde := by norm_num
    let proto6 := silentPeriodicProto (Fin 6)
    let S : ℝ := 2 * uTilde / 3
    let Pmin : ℝ := 10 - S
    let Pmax : ℝ := 10 + S
    (∀ (i : Fin 3) (delay : Fin 6 → Fin 6 → ℝ → ℝ) (δ_min : ℝ),
      0 < δ_min →
      (∀ a b h_s, δ_min ≤ delay a b h_s) →
      (∀ a b h_s, d - u ≤ delay a b h_s ∧ delay a b h_s ≤ d) →
      let H := Finset.univ \ blockSet 6 i
      let adv3 := lbLimitAdv (blockSimProto (by omega : 3 ≤ 6) d hd proto6) ϑ d uTilde hϑ hu0 i
      IsPulseSyncSchedule H (blockHonest_nonempty (by omega : 3 ≤ 6) i) S Pmin Pmax
        (genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
          delay H (simAdv i adv3) δ_min)) ∧
    2 * uTilde / 3 ≤ S := by
  intro ϑ d u uTilde hϑ hd hu0 proto6 S Pmin Pmax
  have hud : uTilde ≤ d := by norm_num [uTilde, d]
  have h_sim : (1 - 1 / ϑ) * d ≤ u := by norm_num [ϑ, d, u]
  have hPmin : 0 < Pmin := by norm_num [Pmin, S, uTilde]
  have hsync : ∀ (i : Fin 3) (delay : Fin 6 → Fin 6 → ℝ → ℝ) (δ_min : ℝ),
      0 < δ_min →
      (∀ a b h_s, δ_min ≤ delay a b h_s) →
      (∀ a b h_s, d - u ≤ delay a b h_s ∧ delay a b h_s ≤ d) →
      let H := Finset.univ \ blockSet 6 i
      let adv3 := lbLimitAdv (blockSimProto (by omega : 3 ≤ 6) d hd proto6) ϑ d uTilde hϑ hu0 i
      IsPulseSyncSchedule H (blockHonest_nonempty (by omega : 3 ≤ 6) i) S Pmin Pmax
        (genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
          delay H (simAdv i adv3) δ_min) := by
    intro i delay δ_min _ _ _ H adv3
    have hinv_b : ∀ v : Fin 6, ∀ r : ℕ,
        10 * ((r : ℝ) + 1) - S ≤
          genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
            delay H (simAdv i adv3) δ_min v r ∧
        genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
            delay H (simAdv i adv3) δ_min v r ≤
          10 * ((r : ℝ) + 1) := by
      intro v r
      rw [genPulseRealTime_eq, simClocks_eq]
      exact lbClock_inv_bounds ϑ uTilde hϑ hu0 i (blockOf 6 v) (h := 10 * ((r : ℝ) + 1))
        (by positivity)
    refine ⟨fun v _ r ↦ by rw [genPulseRealTime_eq]; exact HardwareClock.inv_nonneg _ _, ?_,
      hPmin, ?_, ?_⟩
    · intro r
      rw [spread_le_iff]
      intro v _ w _
      linarith [(hinv_b v r).2, (hinv_b w r).1]
    · intro r
      have hmin : 10 * (((r + 1 : ℕ) : ℝ) + 1) - S ≤
          honestMin H (blockHonest_nonempty (by omega : 3 ≤ 6) i)
            (fun v ↦ genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
              delay H (simAdv i adv3) δ_min v (r + 1)) :=
        le_honestMin fun v _ ↦ (hinv_b v (r + 1)).1
      have hmax : honestMax H (blockHonest_nonempty (by omega : 3 ≤ 6) i)
            (fun v ↦ genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
              delay H (simAdv i adv3) δ_min v r) ≤
            10 * ((r : ℝ) + 1) :=
        honestMax_le fun v _ ↦ (hinv_b v r).2
      push_cast at hmin; linarith
    · intro r
      have hmax : honestMax H (blockHonest_nonempty (by omega : 3 ≤ 6) i)
            (fun v ↦ genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
              delay H (simAdv i adv3) δ_min v (r + 1)) ≤
            10 * (((r + 1 : ℕ) : ℝ) + 1) :=
        honestMax_le fun v _ ↦ (hinv_b v (r + 1)).2
      have hmin : 10 * ((r : ℝ) + 1) - S ≤
          honestMin H (blockHonest_nonempty (by omega : 3 ≤ 6) i)
            (fun v ↦ genPulseRealTime proto6 (simClocks 6 ϑ uTilde hϑ hu0 i)
              delay H (simAdv i adv3) δ_min v r) :=
        le_honestMin fun v _ ↦ (hinv_b v r).1
      push_cast at hmax; linarith
  exact ⟨hsync, thm_lb_general_det (by omega : 3 ≤ 6) proto6 hϑ hd hu0 hud h_sim hPmin hsync⟩

/-- Unconditional concrete instantiation of `counterexample_thm_lb_n6_u0` at `ϑ = 11 / 10`,
`d = 1`, `uTilde = 1`, `F = {0, 1}` (`card = 2 = thirdFaultBound 6`), mixed clock rates `1` and
`11 / 10`, and active Byzantine injection from node `0` at local time `1 / 2`. -/
theorem witness_counterexample_n6_u0 :
    let ϑ : ℝ := 11 / 10
    let d : ℝ := 1
    let uTilde : ℝ := 1
    let F : Finset (Fin 6) := {0, 1}
    let clocks : Fin 6 → HardwareClock ϑ := fun v ↦
      if v.val % 2 = 0 then HardwareClock.identity (by norm_num)
      else HardwareClock.linear 0 ϑ (le_refl 0) (by norm_num) (le_refl ϑ)
    let adv : Fin 6 → Set (RecvEvent (Fin 6) (Bool × ℕ)) :=
      fun _ ↦ {RecvEvent.mk (1 / 2) 0 (true, 0)}
    let H := Finset.univ \ F
    let hF : F.card ≤ thirdFaultBound 6 := by rw [thirdFaultBound_six]; decide
    let p := genPulseRealTime zeroSkewPingPong6 clocks (fun _ _ _ ↦ d) H adv d
    (∀ v ∈ H, ∀ r : ℕ, p v r = 2 * ((r : ℝ) + 1)) ∧
    IsPulseSyncSchedule H (fin6_honest_nonempty hF) 0 2 2 p ∧
    (0 : ℝ) < 2 * uTilde / 3 := by
  intro ϑ d uTilde F clocks adv H hF p
  have hzero : ∀ v : Fin 6, clocks v 0 = 0 := by
    intro v
    dsimp only [clocks]
    split_ifs
    · exact HardwareClock.identity_apply _ _
    · simp only [HardwareClock.linear_apply, mul_zero, add_zero]
  have hadv_src : ∀ v, ∀ e ∈ adv v, e.src ∈ F := by
    intro v e he
    simp only [adv, Set.mem_singleton_iff] at he
    rw [he]; decide
  have hres := counterexample_thm_lb_n6_u0 (ϑ := ϑ) (d := d) (uTilde := uTilde)
    (by norm_num) (by norm_num) (by norm_num) F hF clocks hzero adv hadv_src
  simpa only [d, mul_one] using hres

end Papers.arxiv_2203_02553

end
