/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Jeltsch, Javier Díaz, "Your
   Blockchain Needn't Care How the Message is Spread", arXiv:2208.11241,
   https://arxiv.org/abs/2208.11241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11241.BroadcastCorrectness

/-!
# Necessity of Lossy-Receive Equivalence, Sharpness, and Joint Witness

This module formalizes the motivating negative results from `arXiv:2208.11241` Section 3
(`not_weakBisim_multicast_direct` and `not_weakBisim_lossy_multicast_direct`), proves sharpness
of the nonempty target-list hypothesis `bs ≠ []` in the distributor splitting lemma
(`not_weakBisim_distributor_splitting_nil`), and constructs an unconditional joint non-vacuity
witness on `Fin 14` and `ℕ` (`broadcast_correctness_witness`).

## Main results

* `Papers.arxiv_2208_11241.not_weakBisim_multicast_direct`: `M` and `D` are not weakly
  bisimilar without loss on receive channels (`arXiv:2208.11241`, Section 3).
* `Papers.arxiv_2208_11241.not_weakBisim_lossy_multicast_direct`: making only `M` lossy on
  receive channels does not yield weak bisimilarity with `D` (`arXiv:2208.11241`, Section 3).
* `Papers.arxiv_2208_11241.not_weakBisim_distributor_splitting_nil`: distributor splitting fails
  for an empty target list `bs = []`.
* `Papers.arxiv_2208_11241.broadcast_correctness_witness`: unconditional joint non-vacuity
  witness on a 14-channel topology with `Val = ℕ`.
-/

public section

namespace Papers.arxiv_2208_11241

open Cslib.LTS
open Proc

universe u v

section NegativeAndWitness

variable {Chan : Type u} {Val : Type v}

private theorem weakBisim_follow_sTr {s₁ s₂ s₁' : Proc Chan Val} {μ : Act Chan Val}
    (h : s₁ ≈ₚ s₂) (hstr : lts.STr s₁ μ s₁') :
    ∃ s₂', lts.STr s₂ μ s₂' ∧ s₁' ≈ₚ s₂' :=
  (Bisimilarity.isBisimulation lts.saturate lts.saturate h μ).1 s₁' hstr

private theorem tr_parList_map_bridge {as : List (Chan × Chan)} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (parList (as.map fun ab => bridge ab.1 ab.2)) μ s') :
    ∃ ab ∈ as, ∃ v, μ = .recv ab.1 v := by
  induction as generalizing μ s' with
  | nil => cases h
  | cons ab as ih =>
    rw [List.map_cons, parList_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, _⟩ := tr_bridge hl
      exact ⟨ab, List.mem_cons_self, v, rfl⟩
    | parR hr =>
      obtain ⟨ab', hab', v, rfl⟩ := ih hr
      exact ⟨ab', List.mem_cons_of_mem ab hab', v, rfl⟩
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_bridge h₁
      obtain ⟨_, _, _, hμ₂⟩ := ih h₂
      rw [hμ₁, hμ₂] at hco
      cases hco

private theorem tr_parList_map_duploser {ds : List Chan} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (parList (ds.map duploser) : Proc Chan Val) μ s') :
    ∃ l ∈ ds, ∃ v, μ = .recv l v ∧
      (s' ~ₚ parList (ds.map duploser) ∨
        s' ~ₚ withPackets (parList (ds.map duploser)) [(l, v), (l, v)]) := by
  induction ds generalizing μ s' with
  | nil => cases h
  | cons d ds ih =>
    rw [List.map_cons, parList_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis | hbis⟩ := tr_duploser hl
      · exact ⟨d, List.mem_cons_self, v, rfl, Or.inl (bisim_congr_par_left _ hbis)⟩
      · refine ⟨d, List.mem_cons_self, v, rfl, Or.inr ?_⟩
        exact (bisim_congr_par_left _ hbis).trans (bisim_withPackets_par_left _ _ _).symm
    | parR hr =>
      obtain ⟨l, hl, v, rfl, hbis | hbis⟩ := ih hr
      · exact ⟨l, List.mem_cons_of_mem d hl, v, rfl, Or.inl (bisim_congr_par_right _ hbis)⟩
      · refine ⟨l, List.mem_cons_of_mem d hl, v, rfl, Or.inr ?_⟩
        exact (bisim_congr_par_right _ hbis).trans (bisim_withPackets_par_right _ _ _).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_duploser h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := ih h₂
      rw [hμ₁, hμ₂] at hco
      cases hco

private theorem tr_parList_map_distributor {rules : List (Chan × List Chan)}
    {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (parList (rules.map fun rl => distributor rl.1 rl.2) : Proc Chan Val) μ s') :
    ∃ rl ∈ rules, ∃ v, μ = .recv rl.1 v ∧
      s' ~ₚ withPackets (parList (rules.map fun rl => distributor rl.1 rl.2))
        (rl.2.map (·, v)) := by
  induction rules generalizing μ s' with
  | nil => cases h
  | cons rl rules ih =>
    rw [List.map_cons, parList_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis⟩ := tr_distributor hl
      refine ⟨rl, List.mem_cons_self, v, rfl, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans (bisim_withPackets_par_left _ _ _).symm
    | parR hr =>
      obtain ⟨rl', hmem, v, rfl, hbis⟩ := ih hr
      refine ⟨rl', List.mem_cons_of_mem rl hmem, v, rfl, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans (bisim_withPackets_par_right _ _ _).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_distributor h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := ih h₂
      rw [hμ₁, hμ₂] at hco
      cases hco

private theorem tr_directBroadcast {s r : Fin 4 → Chan} {m : Chan} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (directBroadcast s r m : Proc Chan Val) μ s') :
    ∃ i : Fin 4, ∃ v, μ = .recv (s i) v := by
  cases h with
  | res hnot hr =>
    cases hr with
    | parL hl =>
      obtain ⟨v, rfl, _⟩ := tr_duploser hl
      exact absurd rfl hnot
    | parR hr =>
      cases hr with
      | parL hl =>
        have hl' : Tr (parList ([(s 0, m), (s 1, m), (s 2, m), (s 3, m)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) μ _ := hl
        obtain ⟨ab, hab, v, rfl⟩ := tr_parList_map_bridge hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl
        · exact ⟨0, v, rfl⟩
        · exact ⟨1, v, rfl⟩
        · exact ⟨2, v, rfl⟩
        · exact ⟨3, v, rfl⟩
      | parR hr =>
        have hr' : Tr (parList ([(m, r 0), (m, r 1), (m, r 2), (m, r 3)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) μ _ := hr
        obtain ⟨ab, hab, v, rfl⟩ := tr_parList_map_bridge hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl <;> exact absurd rfl hnot
      | com hco h₁ h₂ =>
        have hl' : Tr (parList ([(s 0, m), (s 1, m), (s 2, m), (s 3, m)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) _ _ := h₁
        have hr' : Tr (parList ([(m, r 0), (m, r 1), (m, r 2), (m, r 3)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) _ _ := h₂
        obtain ⟨_, _, _, hμ₁⟩ := tr_parList_map_bridge hl'
        obtain ⟨_, _, _, hμ₂⟩ := tr_parList_map_bridge hr'
        rw [hμ₁, hμ₂] at hco
        cases hco
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_duploser h₁
      cases h₂ with
      | parL h₂l =>
        have h₂l' : Tr (parList ([(s 0, m), (s 1, m), (s 2, m), (s 3, m)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) _ _ := h₂l
        obtain ⟨_, _, _, hμ₂⟩ := tr_parList_map_bridge h₂l'
        rw [hμ₁, hμ₂] at hco
        cases hco
      | parR h₂r =>
        have h₂r' : Tr (parList ([(m, r 0), (m, r 1), (m, r 2), (m, r 3)].map
            fun ab => bridge ab.1 ab.2) : Proc Chan Val) _ _ := h₂r
        obtain ⟨_, _, _, hμ₂⟩ := tr_parList_map_bridge h₂r'
        rw [hμ₁, hμ₂] at hco
        cases hco
      | com _ _ _ => cases hco

private theorem no_tauSTr_directBroadcast {s r : Fin 4 → Chan} {m : Chan}
    {s' : Proc Chan Val} (h : lts.τSTr (directBroadcast s r m) s') :
    s' = directBroadcast s r m := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
    subst ih
    obtain ⟨_, _, hbad⟩ := tr_directBroadcast hstep
    cases hbad

private theorem no_send_sTr_directBroadcast {s r : Fin 4 → Chan} {m c : Chan} {v : Val}
    {s' : Proc Chan Val} (h : lts.STr (directBroadcast s r m) (.send c v) s') : False := by
  cases h with
  | tr h₁ htr _ =>
    rw [no_tauSTr_directBroadcast h₁] at htr
    obtain ⟨_, _, hbad⟩ := tr_directBroadcast htr
    cases hbad

private theorem directBroadcast_deliver_s0_to_r3 {s r : Fin 4 → Chan} {m : Chan} (v : Val)
    (hs0m : s 0 ≠ m) (hmr3 : m ≠ r 3) :
    ∃ D₁ D₂ : Proc Chan Val,
      lts.STr (directBroadcast s r m) (.recv (s 0) v) D₁ ∧
      lts.STr D₁ (.send (r 3) v) D₂ ∧
      D₂ ~ₚ directBroadcast s r m := by
  let bS : Proc Chan Val :=
    parList [bridge (s 0) m, bridge (s 1) m, bridge (s 2) m, bridge (s 3) m]
  let bR : Proc Chan Val :=
    parList [bridge m (r 0), bridge m (r 1), bridge m (r 2), bridge m (r 3)]
  let inner : Proc Chan Val := (duploser m).par (bS.par bR)
  obtain ⟨s0', htr_s0, hbis_s0⟩ := tr_bridge_recv (Chan := Chan) (s 0) m v
  have htr_bS : Tr bS (.recv (s 0) v)
      (s0'.par (parList [bridge (s 1) m, bridge (s 2) m, bridge (s 3) m])) := .parL htr_s0
  have hbis_bS : s0'.par (parList [bridge (s 1) m, bridge (s 2) m, bridge (s 3) m]) ~ₚ
      withPackets bS [(m, v)] :=
    (bisim_congr_par_left _ hbis_s0).trans (bisim_withPackets_par_left _ _ _).symm
  have htr_in1 : Tr inner (.recv (s 0) v)
      ((duploser m).par ((s0'.par _).par bR)) := .parR (.parL htr_bS)
  have hbis_in1 : (duploser m).par
      ((s0'.par (parList [bridge (s 1) m, bridge (s 2) m, bridge (s 3) m])).par bR) ~ₚ
      withPackets inner [(m, v)] :=
    (bisim_congr_par_right _ (bisim_congr_par_left _ hbis_bS)).trans <|
      (bisim_congr_par_right _ (bisim_withPackets_par_left bS bR [(m, v)]).symm).trans
        (bisim_withPackets_par_right (duploser m) _ _).symm
  have hnot_s0 : (Act.recv (s 0) v : Act Chan Val).NotOn m := fun heq => hs0m heq
  let D₁ : Proc Chan Val :=
    res m ((duploser m).par ((s0'.par (parList [bridge (s 1) m, bridge (s 2) m,
      bridge (s 3) m])).par bR))
  have hstr1 : lts.STr (directBroadcast s r m) (.recv (s 0) v) D₁ := .single (.res hnot_s0 htr_in1)
  obtain ⟨r3', htr_r3, hbis_r3⟩ := tr_bridge_recv (Chan := Chan) m (r 3) v
  have htr_bR : Tr bR (.recv m v)
      ((bridge m (r 0)).par ((bridge m (r 1)).par ((bridge m (r 2)).par (r3'.par .nil)))) :=
    .parR (.parR (.parR (.parL htr_r3)))
  have hbis_bR :
      (bridge m (r 0)).par ((bridge m (r 1)).par ((bridge m (r 2)).par (r3'.par .nil))) ~ₚ
        withPackets bR [(r 3, v)] := by
    have h3 : r3'.par .nil ~ₚ withPackets ((bridge m (r 3)).par .nil) [(r 3, v)] :=
      (bisim_congr_par_left .nil hbis_r3).trans (bisim_withPackets_par_left _ .nil _).symm
    exact (bisim_congr_par_right _ <| bisim_congr_par_right _ <| bisim_congr_par_right _ h3).trans
      <| (bisim_congr_par_right _ <| bisim_congr_par_right _ <|
        (bisim_withPackets_par_right _ _ _).symm).trans
      <| (bisim_congr_par_right _ (bisim_withPackets_par_right _ _ _).symm).trans
        (bisim_withPackets_par_right _ _ _).symm
  have htr_in2 : Tr inner (.recv m v)
      ((duploser m).par (bS.par
        ((bridge m (r 0)).par ((bridge m (r 1)).par ((bridge m (r 2)).par (r3'.par .nil)))))) :=
    .parR (.parR htr_bR)
  have hbis_in2 :
      ((duploser m).par (bS.par
        ((bridge m (r 0)).par ((bridge m (r 1)).par ((bridge m (r 2)).par (r3'.par .nil)))))) ~ₚ
      withPackets inner [(r 3, v)] :=
    (bisim_congr_par_right _ (bisim_congr_par_right _ hbis_bR)).trans <|
      (bisim_congr_par_right _ (bisim_withPackets_par_right bS bR _).symm).trans
        (bisim_withPackets_par_right (duploser m) _ _).symm
  obtain ⟨in_mid, hcom_mid, hbis_mid⟩ :=
    tr_withPackets_com (base := inner) (pkts := [(m, v)]) (.refl _) htr_in2
  obtain ⟨t_mid, htr_tmid, hbis_tmid⟩ :=
    (bisim_congr_res m hbis_in1).follow_snd
      (.res (show (Act.τ : Act Chan Val).NotOn m from trivial) hcom_mid)
  have hbis_tmid' : t_mid ~ₚ withPackets (directBroadcast s r m) [(r 3, v)] := by
    have hfresh : ¬ FreeIn m (Proc.send (r 3) v : Proc Chan Val) := by
      intro hf
      cases hf
      exact hmr3 rfl
    rw [withPackets_nil] at hbis_mid
    calc
      t_mid ~ₚ res m in_mid := hbis_tmid
      _ ~ₚ res m (withPackets inner [(r 3, v)]) :=
          bisim_congr_res m (hbis_mid.trans hbis_in2)
      _ = res m ((Proc.send (r 3) v).par inner) := rfl
      _ ~ₚ (Proc.send (r 3) v).par (res m inner) := bisim_res_par_fresh_left m hfresh
      _ = withPackets (directBroadcast s r m) [(r 3, v)] := rfl
  obtain ⟨D₂, htr_D₂, hbis_D₂⟩ :=
    tr_withPackets_send (base := directBroadcast s r m) (pkts := [(r 3, v)]) (.refl _)
  obtain ⟨D₂', htr_D₂', hbis_D₂'⟩ := hbis_tmid'.follow_snd htr_D₂
  refine ⟨D₁, D₂', hstr1, .tr (.single htr_tmid) htr_D₂' .refl, ?_⟩
  simpa [withPackets_nil] using hbis_D₂'.trans hbis_D₂

section MulticastCounterexample

variable (s r : Fin 4 → Chan) (l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Chan)

private def mLocalChans : List Chan := [l₀₁, l₀₂, l₁₃, l₂₃, l₃₀]
private def mRecvChans : List Chan := [r 0, r 1, r 2, r 3]

private def mSendRules : List (Chan × List Chan) :=
  [(s 0, [l₀₁, l₀₂]), (s 1, [l₁₃]), (s 2, [l₂₃]), (s 3, [l₃₀])]

private def mRelayRules : List (Chan × List Chan) :=
  [(l₀₁, [r 1, l₁₃]), (l₀₂, [r 2, l₂₃]), (l₁₃, [r 3, l₃₀]),
    (l₂₃, [r 3, l₃₀]), (l₃₀, [r 0, l₀₁, l₀₂])]

private def mPerm : Proc Chan Val :=
  (parList ((mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀).map duploser)).par
    ((parList ((mSendRules s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀).map fun rl => distributor rl.1 rl.2)).par
      (parList ((mRelayRules r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀).map fun rl => distributor rl.1 rl.2)))

private def mState (ext intl : List (Chan × Val)) : Proc Chan Val :=
  withPackets
    (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
      (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) intl))
    ext

private def mInv (ext intl : List (Chan × Val)) : Prop :=
  (∀ kv ∈ ext, kv.1 ∈ mRecvChans r) ∧
  (∀ kv ∈ intl, kv.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) ∧
  ((∃ kv ∈ intl, kv.1 = l₁₃) ∨ (∃ kv ∈ intl, kv.1 = l₂₃) ∨ (∃ kv ∈ ext, kv.1 = r 3) →
    (∃ kv ∈ ext, kv.1 = r 1) ∨ (∃ kv ∈ ext, kv.1 = r 2))

private theorem tr_mPerm {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc Chan Val) μ s') :
    (∃ l ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀, ∃ v, μ = .recv l v ∧
      (s' ~ₚ mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ∨
        s' ~ₚ withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) [(l, v), (l, v)])) ∨
    (∃ sr ∈ mSendRules s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀, ∃ v, μ = .recv sr.1 v ∧
      s' ~ₚ withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (sr.2.map (·, v))) ∨
    (∃ rl ∈ mRelayRules r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀, ∃ v, μ = .recv rl.1 v ∧
      s' ~ₚ withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (rl.2.map (·, v))) := by
  cases h with
  | parL hl =>
    obtain ⟨l, hl', v, rfl, hbis | hbis⟩ := tr_parList_map_duploser hl
    · exact Or.inl ⟨l, hl', v, rfl, Or.inl (bisim_congr_par_left _ hbis)⟩
    · refine Or.inl ⟨l, hl', v, rfl, Or.inr ?_⟩
      exact (bisim_congr_par_left _ hbis).trans (bisim_withPackets_par_left _ _ _).symm
  | parR hr =>
    cases hr with
    | parL hsend =>
      obtain ⟨sr, hsr, v, rfl, hbis⟩ := tr_parList_map_distributor hsend
      refine Or.inr (Or.inl ⟨sr, hsr, v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_left _ hbis)).trans <|
        (bisim_congr_par_right _ (bisim_withPackets_par_left _ _ _).symm).trans
          (bisim_withPackets_par_right _ _ _).symm
    | parR hrel =>
      obtain ⟨rl, hrl, v, rfl, hbis⟩ := tr_parList_map_distributor hrel
      refine Or.inr (Or.inr ⟨rl, hrl, v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
        (bisim_congr_par_right _ (bisim_withPackets_par_right _ _ _).symm).trans
          (bisim_withPackets_par_right _ _ _).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, _, _, hμ₁, _⟩ := tr_parList_map_distributor h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_parList_map_distributor h₂
      rw [hμ₁, hμ₂] at hco
      cases hco
  | com hco h₁ h₂ =>
    obtain ⟨_, _, _, hμ₁, _⟩ := tr_parList_map_duploser h₁
    cases h₂ with
    | parL hsend =>
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_parList_map_distributor hsend
      rw [hμ₁, hμ₂] at hco; cases hco
    | parR hrel =>
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_parList_map_distributor hrel
      rw [hμ₁, hμ₂] at hco; cases hco
    | com _ _ _ => cases hco

private theorem nodup_get_ne {xs : List Chan} (h : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    xs[i]'hi ≠ xs[j]'hj :=
  fun heq => hij (h.getElem_inj_iff.mp heq)

private theorem mState_empty_no_tau {s' : Proc Chan Val}
    (h : Tr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ([] : List (Chan × Val)) []) .τ s') : False := by
  dsimp only [mState] at h
  rw [withPackets_nil] at h
  obtain ⟨_, p', hp', _⟩ := tr_resList_iff.mp h
  rw [withPackets_nil] at hp'
  rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hp' with
    ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ <;> cases hbad

private theorem mState_empty_tauSTr {s' : Proc Chan Val}
    (h : lts.τSTr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ([] : List (Chan × Val)) []) s') :
    s' = mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ [] [] := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
    subst ih
    exact absurd hstep (mState_empty_no_tau s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)

private theorem mState_empty_recv_s0 {v : Val} {s' : Proc Chan Val}
    (hL_not_s0 : ∀ l ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀, l ≠ s 0)
    (hs0_ne : ∀ i : Fin 4, i ≠ 0 → s i ≠ s 0)
    (h : Tr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ([] : List (Chan × Val)) []) (.recv (s 0) v) s') :
    s' ~ₚ mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ [] [(l₀₁, v), (l₀₂, v)] := by
  dsimp only [mState] at h ⊢
  rw [withPackets_nil] at h ⊢
  obtain ⟨_, p', hp', rfl⟩ := tr_resList_iff.mp h
  rw [withPackets_nil] at hp'
  rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hp' with
    ⟨l, hl, v', hμ, _⟩ | ⟨sr, hsr, v', hμ, hbis⟩ | ⟨rl, hrl, v', hμ, _⟩
  · have hch : l = s 0 := (Act.recv.inj hμ).1.symm
    exact absurd hch (hL_not_s0 l hl)
  · obtain ⟨hch, rfl⟩ := Act.recv.inj hμ
    simp only [mSendRules, List.mem_cons, List.not_mem_nil, or_false] at hsr
    rcases hsr with rfl | rfl | rfl | rfl
    · simpa using bisim_congr_resList _ hbis
    · exact absurd hch.symm (hs0_ne 1 (by decide))
    · exact absurd hch.symm (hs0_ne 2 (by decide))
    · exact absurd hch.symm (hs0_ne 3 (by decide))
  · have hch : rl.1 = s 0 := (Act.recv.inj hμ).1.symm
    have hrlL : rl.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ := by
      simp only [mRelayRules, List.mem_cons, List.not_mem_nil, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl | rfl <;> simp [mLocalChans]
    exact absurd hch (hL_not_s0 rl.1 hrlL)

private theorem mState_tau_preserves_mInv {m : Chan}
    (hnodup : [s 0, s 1, s 2, s 3, r 0, r 1, r 2, r 3, m, l₀₁, l₀₂, l₁₃, l₂₃, l₃₀].Nodup)
    {ext intl : List (Chan × Val)} (hinv : mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext intl)
    {s' : Proc Chan Val}
    (htr : Tr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext intl) .τ s') :
    ∃ ext' intl', mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
      s' ~ₚ mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
      ∀ x ∈ ext, x ∈ ext' := by
  have hS_RL : ([s 0, s 1, s 2, s 3] ++ ([r 0, r 1, r 2, r 3] ++
      (m :: [l₀₁, l₀₂, l₁₃, l₂₃, l₃₀]))).Nodup := by
    simpa [List.append_assoc] using hnodup
  obtain ⟨_, hRL_nodup, hS_disj_RL⟩ := List.nodup_append.mp hS_RL
  obtain ⟨hR_nodup, hmL_nodup, hR_disj_mL⟩ := List.nodup_append.mp hRL_nodup
  have hL_nodup : ([l₀₁, l₀₂, l₁₃, l₂₃, l₃₀] : List Chan).Nodup :=
    (List.nodup_cons.mp hmL_nodup).2
  have hr_not_L : ∀ rc ∈ mRecvChans r, rc ∉ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ :=
    fun rc hrc hl => hR_disj_mL rc hrc rc (List.mem_cons_of_mem m hl) rfl
  have hr_not_s : ∀ rc ∈ mRecvChans r, ∀ sr ∈ mSendRules s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀,
      sr.1 ≠ rc := by
    intro rc hrc sr hsr heq
    have hsrS : sr.1 ∈ [s 0, s 1, s 2, s 3] := by
      simp only [mSendRules, List.mem_cons, List.not_mem_nil, or_false] at hsr
      rcases hsr with rfl | rfl | rfl | rfl <;> simp
    exact hS_disj_RL sr.1 hsrS rc (List.mem_append_left _ hrc) heq
  have hS_not_L : ∀ sr ∈ mSendRules s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀,
      sr.1 ∉ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ := by
    intro sr hsr hl
    have hsrS : sr.1 ∈ [s 0, s 1, s 2, s 3] := by
      simp only [mSendRules, List.mem_cons, List.not_mem_nil, or_false] at hsr
      rcases hsr with rfl | rfl | rfl | rfl <;> simp
    exact hS_disj_RL sr.1 hsrS sr.1 (List.mem_append_right _ (List.mem_cons_of_mem m hl)) rfl
  have hL_disj := List.nodup_cons.mp hL_nodup
  have hl01_ne_13 : l₀₁ ≠ l₁₃ := fun h => hL_disj.1 (by simp [h])
  have hl01_ne_23 : l₀₁ ≠ l₂₃ := fun h => hL_disj.1 (by simp [h])
  have hL_disj2 := List.nodup_cons.mp hL_disj.2
  have hl02_ne_13 : l₀₂ ≠ l₁₃ := fun h => hL_disj2.1 (by simp [h])
  have hl02_ne_23 : l₀₂ ≠ l₂₃ := fun h => hL_disj2.1 (by simp [h])
  have hr0_ne_r3 : r 0 ≠ r 3 := fun h => (List.nodup_cons.mp hR_nodup).1 (by simp [h])
  rcases hinv with ⟨hext, hintl, hcond⟩
  rcases tr_withPackets htr with ⟨_, _, _, _, hbad, _⟩ | ⟨b', hb', hs'⟩ |
      ⟨c, v, ext', b', hperm, _, hb', _⟩
  · cases hbad
  · obtain ⟨_, p', hp', rfl⟩ := tr_resList_iff.mp hb'
    rcases tr_withPackets hp' with ⟨_, _, _, _, hbad, _⟩ | ⟨b'', hb'', _⟩ |
        ⟨c₀, v₀, intl', b'', hperm, _, hb'', hp''⟩
    · cases hbad
    · rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hb'' with
        ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ <;> cases hbad
    · rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hb'' with
        ⟨l, hl, v', hμ, hbis | hbis⟩ | ⟨sr, hsr, v', hμ, _⟩ | ⟨rl, hrl, v', hμ, hbis⟩
      · cases hμ
        refine ⟨ext, intl', ⟨hext, fun kv hkv => hintl kv (hperm.symm.subset
            (List.mem_cons_of_mem _ hkv)), fun hdisj => hcond ?_⟩, ?_, fun _ hx => hx⟩
        · rcases hdisj with h | h | h
          · exact Or.inl <| let ⟨kv, hkv, hval⟩ := h;
              ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ hkv), hval⟩
          · exact Or.inr (Or.inl <| let ⟨kv, hkv, hval⟩ := h;
              ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ hkv), hval⟩)
          · exact Or.inr (Or.inr h)
        · exact hs'.trans (bisim_congr_withPackets _ (bisim_congr_resList _
            (hp''.trans (bisim_congr_withPackets _ hbis))))
      · cases hμ
        refine ⟨ext, [(c₀, v₀), (c₀, v₀)] ++ intl', ⟨hext, fun kv hkv => ?_, fun hdisj => hcond ?_⟩,
            ?_, fun _ hx => hx⟩
        · rcases List.mem_cons.mp hkv with rfl | h
          · exact hl
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hl
            · exact hintl kv (hperm.symm.subset (List.mem_cons_of_mem _ h'))
        · rcases hdisj with ⟨kv, hkv, hval⟩ | ⟨kv, hkv, hval⟩ | h
          · rcases List.mem_cons.mp hkv with rfl | h
            · exact Or.inl ⟨(c₀, v₀), hperm.symm.subset List.mem_cons_self, hval⟩
            · rcases List.mem_cons.mp h with rfl | h'
              · exact Or.inl ⟨(c₀, v₀), hperm.symm.subset List.mem_cons_self, hval⟩
              · exact Or.inl ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ h'), hval⟩
          · rcases List.mem_cons.mp hkv with rfl | h
            · exact Or.inr (Or.inl ⟨(c₀, v₀), hperm.symm.subset List.mem_cons_self, hval⟩)
            · rcases List.mem_cons.mp h with rfl | h'
              · exact Or.inr (Or.inl ⟨(c₀, v₀), hperm.symm.subset List.mem_cons_self, hval⟩)
              · exact Or.inr (Or.inl ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ h'), hval⟩)
          · exact Or.inr (Or.inr h)
        · exact hs'.trans <| bisim_congr_withPackets _ <| bisim_congr_resList _ <|
            hp''.trans <| (bisim_congr_withPackets intl' hbis).trans
              (bisim_withPackets_withPackets _ _ intl')
      · cases hμ
        have hcin : sr.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ :=
          hintl (sr.1, v₀) (hperm.symm.subset List.mem_cons_self)
        exact absurd hcin (hS_not_L sr hsr)
      · cases hμ
        have pull_one (outC : Chan) (houtC : outC ∈ mRecvChans r) (newIn : List (Chan × Val))
            (hnewIn : ∀ kv ∈ newIn, kv.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
            (hpermR : (rl.2.map (·, v₀)).Perm ((outC, v₀) :: newIn))
            (hinv' : ((∃ kv ∈ newIn ++ intl', kv.1 = l₁₃) ∨
                (∃ kv ∈ newIn ++ intl', kv.1 = l₂₃) ∨
                (∃ kv ∈ (outC, v₀) :: ext, kv.1 = r 3)) →
              (∃ kv ∈ (outC, v₀) :: ext, kv.1 = r 1) ∨
                (∃ kv ∈ (outC, v₀) :: ext, kv.1 = r 2)) :
            ∃ ext' intl', mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
              s' ~ₚ mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
              ∀ x ∈ ext, x ∈ ext' := by
          refine ⟨(outC, v₀) :: ext, newIn ++ intl', ⟨fun kv hkv => ?_, fun kv hkv => ?_, hinv'⟩,
              ?_, fun _ hx => List.mem_cons_of_mem _ hx⟩
          · rcases List.mem_cons.mp hkv with rfl | h
            · exact houtC
            · exact hext kv h
          · rcases List.mem_append.mp hkv with h | h
            · exact hnewIn kv h
            · exact hintl kv (hperm.symm.subset (List.mem_cons_of_mem _ h))
          · have hfresh : ∀ a ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀,
                ∀ kv ∈ [(outC, v₀)], kv.1 ≠ a := by
              intro a ha kv hkv heq
              simp only [List.mem_singleton] at hkv
              subst hkv
              have heq' : outC = a := heq
              exact hr_not_L outC houtC (heq' ▸ ha)
            have hp0 : (rl.2.map (·, v₀) ++ intl').Perm
                ([(outC, v₀)] ++ (newIn ++ intl')) := by
              simpa [List.append_assoc] using List.Perm.append_right intl' hpermR
            calc
              s' ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) p') ext := hs'
              _ ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                      (rl.2.map (·, v₀) ++ intl'))) ext :=
                  bisim_congr_withPackets ext <| bisim_congr_resList _ <|
                    hp''.trans <| (bisim_congr_withPackets intl' hbis).trans
                      (bisim_withPackets_withPackets _ _ intl')
              _ ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                      ([(outC, v₀)] ++ (newIn ++ intl')))) ext :=
                  bisim_congr_withPackets ext <| bisim_congr_resList _ <|
                    bisim_withPackets_perm _ hp0
              _ ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (newIn ++ intl'))
                      [(outC, v₀)])) ext :=
                  bisim_congr_withPackets ext <| bisim_congr_resList _ <|
                    bisim_withPackets_append _ [(outC, v₀)] (newIn ++ intl')
              _ ~ₚ withPackets (withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (newIn ++ intl')))
                      [(outC, v₀)]) ext :=
                  bisim_congr_withPackets ext <| bisim_resList_withPackets_fresh _ _ _ hfresh
              _ ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (newIn ++ intl')))
                      (ext ++ [(outC, v₀)]) :=
                  (bisim_withPackets_append _ ext [(outC, v₀)]).symm
              _ ~ₚ withPackets (resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
                    (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) (newIn ++ intl')))
                      ((outC, v₀) :: ext) :=
                  bisim_withPackets_perm _ List.perm_append_comm
        simp only [mRelayRules, List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl | rfl | rfl | rfl | rfl
        · exact pull_one (r 1) (by simp [mRecvChans]) [(l₁₃, v₀)]
            (fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; simp [mLocalChans])
            (.refl _) (fun _ => Or.inl ⟨(r 1, v₀), List.mem_cons_self, rfl⟩)
        · exact pull_one (r 2) (by simp [mRecvChans]) [(l₂₃, v₀)]
            (fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; simp [mLocalChans])
            (.refl _) (fun _ => Or.inr ⟨(r 2, v₀), List.mem_cons_self, rfl⟩)
        · have hold : (∃ kv ∈ ext, kv.1 = r 1) ∨ (∃ kv ∈ ext, kv.1 = r 2) :=
            hcond (Or.inl ⟨(l₁₃, v₀), hperm.symm.subset List.mem_cons_self, rfl⟩)
          refine pull_one (r 3) (by simp [mRecvChans]) [(l₃₀, v₀)]
            (fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; simp [mLocalChans])
            (.refl _) (fun _ => ?_)
          rcases hold with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩
          · exact Or.inl ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
          · exact Or.inr ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
        · have hold : (∃ kv ∈ ext, kv.1 = r 1) ∨ (∃ kv ∈ ext, kv.1 = r 2) :=
            hcond (Or.inr (Or.inl ⟨(l₂₃, v₀), hperm.symm.subset List.mem_cons_self, rfl⟩))
          refine pull_one (r 3) (by simp [mRecvChans]) [(l₃₀, v₀)]
            (fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; simp [mLocalChans])
            (.refl _) (fun _ => ?_)
          rcases hold with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩
          · exact Or.inl ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
          · exact Or.inr ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
        · refine pull_one (r 0) (by simp [mRecvChans]) [(l₀₁, v₀), (l₀₂, v₀)]
            (fun kv hkv => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl <;> simp [mLocalChans])
            (.refl _) (fun hdisj => ?_)
          have hpre : (∃ kv ∈ ext, kv.1 = r 1) ∨ (∃ kv ∈ ext, kv.1 = r 2) := by
            apply hcond
            rcases hdisj with ⟨kv, hkv, hval⟩ | ⟨kv, hkv, hval⟩ | ⟨kv, hkv, hval⟩
            · rcases List.mem_cons.mp hkv with rfl | h
              · exact absurd hval hl01_ne_13
              · rcases List.mem_cons.mp h with rfl | h'
                · exact absurd hval hl02_ne_13
                · exact Or.inl ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ h'), hval⟩
            · rcases List.mem_cons.mp hkv with rfl | h
              · exact absurd hval hl01_ne_23
              · rcases List.mem_cons.mp h with rfl | h'
                · exact absurd hval hl02_ne_23
                · exact Or.inr (Or.inl ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ h'), hval⟩)
            · rcases List.mem_cons.mp hkv with rfl | h
              · exact absurd hval hr0_ne_r3
              · exact Or.inr (Or.inr ⟨kv, h, hval⟩)
          rcases hpre with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩
          · exact Or.inl ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
          · exact Or.inr ⟨kv, List.mem_cons_of_mem _ hkv, hk⟩
  · have hcrecv : c ∈ mRecvChans r := hext (c, v) (hperm.symm.subset List.mem_cons_self)
    obtain ⟨hnot, p', hp', rfl⟩ := tr_resList_iff.mp hb'
    rcases tr_withPackets hp' with ⟨_, _, _, _, hbad, _⟩ | ⟨b'', hb'', _⟩ |
        ⟨_, _, _, _, _, hbad, _, _⟩
    · cases hbad
    · rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hb'' with
        ⟨l, hl, _, hμ, _⟩ | ⟨sr, hsr, _, hμ, _⟩ | ⟨rl, hrl, _, hμ, _⟩
      · exact absurd (Act.recv.inj hμ).1 (hnot l hl)
      · exact absurd (Act.recv.inj hμ).1.symm (hr_not_s c hcrecv sr hsr)
      · have hrlL : rl.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ := by
          simp only [mRelayRules, List.mem_cons, List.not_mem_nil, or_false] at hrl
          rcases hrl with rfl | rfl | rfl | rfl | rfl <;> simp [mLocalChans]
        exact absurd (Act.recv.inj hμ).1 (hnot rl.1 hrlL)
    · cases hbad

private theorem mState_τSTr_preserves_mInv {m : Chan}
    (hnodup : [s 0, s 1, s 2, s 3, r 0, r 1, r 2, r 3, m, l₀₁, l₀₂, l₁₃, l₂₃, l₃₀].Nodup)
    {ext intl : List (Chan × Val)} (hinv : mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext intl)
    {t : Proc Chan Val} (ht : lts.τSTr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext intl) t) :
    ∃ ext' intl', mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
      t ~ₚ mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl' ∧
      ∀ x ∈ ext, x ∈ ext' := by
  induction ht with
  | refl => exact ⟨ext, intl, hinv, strongBisim_refl _, fun _ hx => hx⟩
  | @tail b c _ hstep ih =>
    obtain ⟨ext1, intl1, hinv1, hbis1, hmono1⟩ := ih
    obtain ⟨b', htr', hb'⟩ := hbis1.follow_fst hstep
    obtain ⟨ext2, intl2, hinv2, hbis2, hmono2⟩ :=
      mState_tau_preserves_mInv s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hnodup hinv1 htr'
    exact ⟨ext2, intl2, hinv2, hb'.trans hbis2, fun x hx => hmono2 x (hmono1 x hx)⟩

private theorem mState_send_r3 {ext intl : List (Chan × Val)}
    (hintl : ∀ kv ∈ intl, kv.1 ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
    {v : Val} {s' : Proc Chan Val}
    (h : Tr (mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext intl) (.send (r 3) v) s') :
    ∃ ext', ext.Perm ((r 3, v) :: ext') ∧
      s' ~ₚ mState s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext' intl := by
  rcases tr_withPackets h with ⟨c, v', ext', hperm, hμ, hs'⟩ | ⟨b', hb', _⟩ |
      ⟨_, _, _, _, _, hbad, _, _⟩
  · cases hμ
    exact ⟨ext', hperm, hs'⟩
  · obtain ⟨hnot, p', hp', rfl⟩ := tr_resList_iff.mp hb'
    rcases tr_withPackets hp' with ⟨c, v', _, hperm, hμ, _⟩ | ⟨b'', hb'', _⟩ |
        ⟨_, _, _, _, _, hbad, _, _⟩
    · cases hμ
      exact absurd rfl (hnot (r 3) (hintl (r 3, v) (hperm.symm.subset List.mem_cons_self)))
    · rcases tr_mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hb'' with
        ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, _, _, hbad, _⟩ <;> cases hbad
    · cases hbad
  · cases hbad

end MulticastCounterexample

/-- **Lossy equivalence is necessary** (`arXiv:2208.11241`, Section 3): without receive-channel
losers around both processes, `M` and `D` are not weakly bisimilar because delivering a packet
from `s 0` to `r 3` in `M` necessarily emits an observable packet on `r 1` or `r 2`. -/
theorem not_weakBisim_multicast_direct [Nonempty Val] (s r : Fin 4 → Chan)
    (l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ m : Chan)
    (hnodup : [s 0, s 1, s 2, s 3, r 0, r 1, r 2, r 3, m, l₀₁, l₀₂, l₁₃, l₂₃, l₃₀].Nodup) :
    ¬ ((multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc Chan Val) ≈ₚ directBroadcast s r m) := by
  intro heqv
  obtain ⟨v⟩ := ‹Nonempty Val›
  let xs : List Chan :=
    [s 0, s 1, s 2, s 3, r 0, r 1, r 2, r 3, m, l₀₁, l₀₂, l₁₃, l₂₃, l₃₀]
  have hne : ∀ (i j : Fin 14), i ≠ j →
      xs[i.val]'(by simp [xs]) ≠ xs[j.val]'(by simp [xs]) :=
    fun i j hij => nodup_get_ne hnodup (by dsimp [xs]; exact i.isLt) (by dsimp [xs]; exact j.isLt)
      (Fin.val_ne_of_ne hij)
  have hs0m : s 0 ≠ m := hne 0 8 (by decide)
  have hmr3 : m ≠ r 3 := hne 8 7 (by decide)
  obtain ⟨D₁, D₂, hD01, hD12, hD2bis⟩ :=
    directBroadcast_deliver_s0_to_r3 (Val := Val) (s := s) (r := r) (m := m) v hs0m hmr3
  obtain ⟨M₁, hM01, hMD1⟩ := weakBisim_follow_sTr heqv.symm hD01
  obtain ⟨M₂, hM12, hMD2⟩ := weakBisim_follow_sTr hMD1 hD12
  have hM2_eqv_D : M₂ ≈ₚ directBroadcast s r m := hMD2.symm.trans (weakBisim_of_strong hD2bis)
  have hL_not_s0 : ∀ l ∈ mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀, l ≠ s 0 := by
    intro l hl
    simp only [mLocalChans, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact hne 9 0 (by decide)
    · exact hne 10 0 (by decide)
    · exact hne 11 0 (by decide)
    · exact hne 12 0 (by decide)
    · exact hne 13 0 (by decide)
  have hs0_ne : ∀ i : Fin 4, i ≠ 0 → s i ≠ s 0 := by
    intro i hi
    match i with
    | ⟨0, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩ => exact hne 1 0 (by decide)
    | ⟨2, _⟩ => exact hne 2 0 (by decide)
    | ⟨3, _⟩ => exact hne 3 0 (by decide)
  cases hM01 with
  | tr hm0 hm1 hm2 =>
    have hm0' : (mState (Val := Val) s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ [] [] : Proc Chan Val) =
        multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ :=
      rfl
    rw [← hm0'] at hm0
    rw [mState_empty_tauSTr s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hm0] at hm1
    have hbis_init := mState_empty_recv_s0 s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hL_not_s0 hs0_ne hm1
    have hinv_init : mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ([] : List (Chan × Val)) [(l₀₁, v), (l₀₂, v)] :=
      ⟨by simp, fun kv hkv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [mLocalChans], fun hdisj => by
        rcases hdisj with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩ | ⟨kv, hkv, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl
          · exact absurd hk (hne 9 11 (by decide))
          · exact absurd hk (hne 10 11 (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl
          · exact absurd hk (hne 9 12 (by decide))
          · exact absurd hk (hne 10 12 (by decide))
        · cases hkv⟩
    obtain ⟨sM1, hτs1, hbisM1⟩ := bisimilarity_follow_τSTr hbis_init hm2
    cases hM12 with
    | tr hm10 hm11 hm12 =>
      obtain ⟨s1a, hτ1a, hbis1a⟩ := bisimilarity_follow_τSTr hbisM1 hm10
      obtain ⟨ext1, intl1, hinv1, hbis1, _⟩ :=
        mState_τSTr_preserves_mInv s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hnodup hinv_init (hτs1.trans hτ1a)
      obtain ⟨s1a', htr1a', hb1a'⟩ := (hbis1a.trans hbis1).follow_fst hm11
      obtain ⟨ext1', hperm1', hbis1'⟩ :=
        mState_send_r3 s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hinv1.2.1 htr1a'
      have hr3_mem : (r 3, v) ∈ ext1 := hperm1'.symm.subset List.mem_cons_self
      have hr12 : (∃ kv ∈ ext1, kv.1 = r 1) ∨ (∃ kv ∈ ext1, kv.1 = r 2) :=
        hinv1.2.2 (Or.inr (Or.inr ⟨(r 3, v), hr3_mem, rfl⟩))
      have hr12' : (∃ kv ∈ ext1', kv.1 = r 1) ∨ (∃ kv ∈ ext1', kv.1 = r 2) := by
        rcases hr12 with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩
        · rcases List.mem_cons.mp (hperm1'.subset hkv) with rfl | h
          · exact absurd hk (hne 7 5 (by decide))
          · exact Or.inl ⟨kv, h, hk⟩
        · rcases List.mem_cons.mp (hperm1'.subset hkv) with rfl | h
          · exact absurd hk (hne 7 6 (by decide))
          · exact Or.inr ⟨kv, h, hk⟩
      have hinv1' : mInv r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ ext1' intl1 := by
        refine ⟨fun kv hkv => hinv1.1 kv (hperm1'.symm.subset (List.mem_cons_of_mem _ hkv)),
          hinv1.2.1, fun _ => hr12'⟩
      obtain ⟨t2, hτ2, hbis2⟩ := bisimilarity_follow_τSTr (hb1a'.trans hbis1') hm12
      obtain ⟨ext2, intl2, _, hbis2', hmono2⟩ :=
        mState_τSTr_preserves_mInv s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ hnodup hinv1' hτ2
      have hr12'' : (∃ kv ∈ ext2, kv.1 = r 1) ∨ (∃ kv ∈ ext2, kv.1 = r 2) := by
        rcases hr12' with ⟨kv, hkv, hk⟩ | ⟨kv, hkv, hk⟩
        · exact Or.inl ⟨kv, hmono2 kv hkv, hk⟩
        · exact Or.inr ⟨kv, hmono2 kv hkv, hk⟩
      have send_from_ext2 : ∀ (c₀ : Chan) (hmem : ∃ kv ∈ ext2, kv.1 = c₀), False := by
        rintro c₀ ⟨⟨c', w⟩, hkv, rfl⟩
        obtain ⟨l₁, l₂, hEq⟩ := List.mem_iff_append.mp hkv
        have hperm2 : ext2.Perm ((c', w) :: (l₁ ++ l₂)) := hEq ▸ List.perm_middle
        obtain ⟨t3, htr3, _⟩ := tr_withPackets_send
          (base := resList (mLocalChans l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
            (withPackets (mPerm s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) intl2)) hperm2
        obtain ⟨t3', htr3', _⟩ := (hbis2.trans hbis2').follow_snd htr3
        obtain ⟨D₃, hDstr, _⟩ := weakBisim_follow_sTr hM2_eqv_D (.single htr3')
        exact no_send_sTr_directBroadcast hDstr
      rcases hr12'' with h1 | h2
      · exact send_from_ext2 (r 1) h1
      · exact send_from_ext2 (r 2) h2

/-- **Unilateral loss fails** (`arXiv:2208.11241`, Section 3): adding receive-channel losers only
to `M` makes loss on `r 0` externally observable as a receive transition that `D` cannot match. -/
theorem not_weakBisim_lossy_multicast_direct [Nonempty Val] (s r : Fin 4 → Chan)
    (l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ m : Chan) (hr0_not_s : ∀ i : Fin 4, s i ≠ r 0) :
    ¬ (((losers [r 0, r 1, r 2, r 3] : Proc Chan Val).par
          (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)) ≈ₚ
        directBroadcast s r m) := by
  intro heqv
  obtain ⟨v⟩ := ‹Nonempty Val›
  obtain ⟨l', htr_l, _⟩ := tr_losers_recv (Chan := Chan) (bs := [r 0, r 1, r 2, r 3])
    (b := r 0) (by simp) v
  obtain ⟨D', hDstr, _⟩ := weakBisim_follow_sTr heqv (.single (.parL htr_l))
  cases hDstr with
  | tr h₁ htr _ =>
    rw [no_tauSTr_directBroadcast h₁] at htr
    obtain ⟨i, _, hμ⟩ := tr_directBroadcast htr
    exact absurd (Act.recv.inj hμ).1.symm (hr0_not_s i)

private theorem tr_dup_nil {a : Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr ((duplicator a).par ((losers ([] : List Chan)).par (distributor a [])) : Proc Chan Val)
      μ s') :
    ∃ v, μ = .recv a v := by
  cases h with
  | parL hl =>
    obtain ⟨v, rfl, _⟩ := tr_duplicator hl
    exact ⟨v, rfl⟩
  | parR hr =>
    cases hr with
    | parL hnil => cases hnil
    | parR hr2 =>
      obtain ⟨v, rfl, _⟩ := tr_loser hr2
      exact ⟨v, rfl⟩
    | com _ hnil _ => cases hnil
  | com hco h₁ h₂ =>
    obtain ⟨_, hμ₁, _⟩ := tr_duplicator h₁
    cases h₂ with
    | parL hnil => cases hnil
    | parR hr2 =>
      obtain ⟨_, hμ₂, _⟩ := tr_loser hr2
      rw [hμ₁, hμ₂] at hco; cases hco
    | com _ hnil _ => cases hnil

private theorem dup_bridges_tauSTr_nonempty {a : Chan} {pkts : List (Chan × Val)}
    (hnon : pkts ≠ []) {t : Proc Chan Val}
    (hτ : lts.τSTr (withPackets
      ((duplicator a).par ((losers ([] : List Chan)).par (bridges a []))) pkts) t) :
    ∃ pkts', pkts' ≠ [] ∧
      t ~ₚ withPackets
        ((duplicator a).par ((losers ([] : List Chan)).par (bridges a []))) pkts' := by
  induction hτ with
  | refl => exact ⟨pkts, hnon, strongBisim_refl _⟩
  | @tail b c _ hstep ih =>
    obtain ⟨pkts1, hnon1, hbis1⟩ := ih
    obtain ⟨b', htr', hb'⟩ := hbis1.follow_fst hstep
    rcases tr_withPackets htr' with ⟨_, _, _, _, hbad, _⟩ | ⟨_, hb'', _⟩ |
        ⟨c₀, v₀, pkts2, b'', hperm, _, hb'', hp''⟩
    · cases hbad
    · cases hb'' with
      | parL hl => obtain ⟨_, hbad, _⟩ := tr_duplicator hl; cases hbad
      | parR hr =>
        cases hr with
        | parL hnil => cases hnil
        | parR hnil => cases hnil
        | com _ hnil _ => cases hnil
      | com hco h₁ h₂ =>
        obtain ⟨_, hμ₁, _⟩ := tr_duplicator h₁
        cases h₂ with
        | parL hnil => cases hnil
        | parR hnil => cases hnil
        | com _ hnil _ => cases hnil
    · cases hb'' with
      | parL hl =>
        obtain ⟨v', hμ, hbis⟩ := tr_duplicator hl
        cases hμ
        refine ⟨[(a, v₀), (a, v₀)] ++ pkts2, by simp, ?_⟩
        exact hb'.trans <| hp''.trans <|
          (bisim_congr_withPackets pkts2
            (bisim_congr_par_left ((losers []).par (bridges a [])) hbis)).trans <|
            (bisim_congr_withPackets pkts2 (bisim_withPackets_par_left _ _ _).symm).trans
              (bisim_withPackets_withPackets _ _ pkts2)
      | parR hr =>
        cases hr with
        | parL hnil => cases hnil
        | parR hnil => cases hnil

/-- **Sharpness of `bs ≠ []`** in distributor splitting: for an empty target list `[]`,
`+ a ∥ (a ⇒ []) = + a ∥ ? a` can silently drop an incoming packet on `a`, whereas
`+ a ∥ 0` (`bridges a []`) must retain buffered duplicates observable via `send a v`. -/
theorem not_weakBisim_distributor_splitting_nil [Nonempty Val] (a : Chan) :
    ¬ (((duplicator a).par ((losers ([] : List Chan)).par (distributor a [] : Proc Chan Val))) ≈ₚ
        ((duplicator a).par ((losers ([] : List Chan)).par (bridges a [])))) := by
  intro heqv
  obtain ⟨v⟩ := ‹Nonempty Val›
  obtain ⟨sL', htrL, hbisL⟩ := tr_loser_recv (Chan := Chan) (Val := Val) a v
  have hL : lts.STr
      ((duplicator a).par ((losers ([] : List Chan)).par (distributor a [] : Proc Chan Val)))
      (.recv a v) ((duplicator a).par ((losers ([] : List Chan)).par sL')) :=
    .single (.parR (.parR htrL))
  obtain ⟨sR', hstrR, heqv'⟩ := weakBisim_follow_sTr heqv hL
  have hL_bis : ((duplicator a).par ((losers ([] : List Chan)).par sL')) ~ₚ
      ((duplicator a).par ((losers ([] : List Chan)).par (distributor a [] : Proc Chan Val))) :=
    bisim_congr_par_right _ (bisim_congr_par_right _ hbisL)
  have h_dup_only : ∀ t : Proc Chan Val,
      lts.τSTr ((duplicator a).par ((losers ([] : List Chan)).par (bridges a []))) t →
      t = ((duplicator a).par ((losers ([] : List Chan)).par (bridges a []))) := by
    intro t ht
    induction ht with
    | refl => rfl
    | @tail b c _ hstep ih =>
      subst ih
      cases hstep with
      | parL hl => obtain ⟨_, hbad, _⟩ := tr_duplicator hl; cases hbad
      | parR hr =>
        cases hr with
        | parL hnil => cases hnil
        | parR hnil => cases hnil
        | com _ hnil _ => cases hnil
      | com _ _ h₂ =>
        cases h₂ with
        | parL hnil => cases hnil
        | parR hnil => cases hnil
        | com _ hnil _ => cases hnil
  cases hstrR with
  | tr hR1 htrR hR2 =>
    rw [h_dup_only _ hR1] at htrR
    have hbisR1 : ∃ pkts', pkts' ≠ [] ∧
        sR' ~ₚ withPackets ((duplicator a).par ((losers ([] : List Chan)).par (bridges a [])))
          pkts' := by
      cases htrR with
      | parL hl =>
        obtain ⟨v', hμ, hbis⟩ := tr_duplicator hl
        cases hμ
        have hbis' : (_ : Proc Chan Val) ~ₚ
            withPackets ((duplicator a).par ((losers ([] : List Chan)).par (bridges a [])))
              [(a, v), (a, v)] :=
          (bisim_congr_par_left ((losers ([] : List Chan)).par (bridges a [])) hbis).trans
            (bisim_withPackets_par_left _ _ _).symm
        obtain ⟨tR, hτR, htR⟩ := bisimilarity_follow_τSTr hbis' hR2
        obtain ⟨pkts', hnon', hbt'⟩ := dup_bridges_tauSTr_nonempty (a := a) (by simp) hτR
        exact ⟨pkts', hnon', htR.trans hbt'⟩
      | parR hr =>
        cases hr with
        | parL hnil => cases hnil
        | parR hnil => cases hnil
    obtain ⟨pkts', hnon', hbisR'⟩ := hbisR1
    obtain ⟨⟨c₀, w₀⟩, hmem⟩ := List.exists_mem_of_ne_nil pkts' hnon'
    obtain ⟨l₁, l₂, hEq⟩ := List.mem_iff_append.mp hmem
    have hperm'' : pkts'.Perm ((c₀, w₀) :: (l₁ ++ l₂)) := hEq ▸ List.perm_middle
    obtain ⟨tSend, htrSend, _⟩ := tr_withPackets_send
      (base := (duplicator a).par ((losers ([] : List Chan)).par (bridges a []))) hperm''
    obtain ⟨tSend', htrSend', _⟩ := hbisR'.follow_snd htrSend
    obtain ⟨tL, hstrL, _⟩ := weakBisim_follow_sTr heqv'.symm (.single htrSend')
    cases hstrL with
    | tr hL1 htrL2 _ =>
      have no_tau_dup_nil : ∀ t : Proc Chan Val,
          lts.τSTr ((duplicator a).par ((losers ([] : List Chan)).par (distributor a []))) t →
          t = ((duplicator a).par ((losers ([] : List Chan)).par (distributor a []))) := by
        intro t ht
        induction ht with
        | refl => rfl
        | @tail b c _ hstep ih =>
          subst ih
          obtain ⟨_, hbad⟩ := tr_dup_nil hstep
          cases hbad
      obtain ⟨tL1', hτL1', htL1'⟩ := bisimilarity_follow_τSTr hL_bis hL1
      rw [no_tau_dup_nil _ hτL1'] at htL1'
      obtain ⟨tL2', htrL2', _⟩ := htL1'.follow_fst htrL2
      obtain ⟨_, hbad⟩ := tr_dup_nil htrL2'
      cases hbad

/-- **Unconditional joint non-vacuity witness** on `Chan := Fin 14` and `Val := ℕ`: jointly
witnesses `multicast_equiv_direct`, `multicast_step1_distributor_split`,
`not_weakBisim_multicast_direct`, `not_weakBisim_lossy_multicast_direct`, and
`not_weakBisim_distributor_splitting_nil`. -/
theorem broadcast_correctness_witness :
    ∃ (s r : Fin 4 → Fin 14) (l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ m : Fin 14),
      WeakBisimUpToLoss [r 0, r 1, r 2, r 3]
        (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc (Fin 14) ℕ)
        (directBroadcast s r m) ∧
      WeakBisimUpToLoss [r 0, r 1, r 2, r 3]
        (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc (Fin 14) ℕ)
        (multicastAfterSplit s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) ∧
      ¬ ((multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc (Fin 14) ℕ) ≈ₚ
        directBroadcast s r m) ∧
      ¬ (((losers [r 0, r 1, r 2, r 3] : Proc (Fin 14) ℕ).par
          (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)) ≈ₚ
        directBroadcast s r m) ∧
      ¬ (((duplicator (0 : Fin 14)).par ((losers []).par (distributor 0 [] : Proc (Fin 14) ℕ))) ≈ₚ
        ((duplicator 0).par ((losers []).par (bridges 0 [])))) := by
  let s : Fin 4 → Fin 14 := fun i => ⟨i.val, by omega⟩
  let r : Fin 4 → Fin 14 := fun i => ⟨i.val + 4, by omega⟩
  refine ⟨s, r, 9, 10, 11, 12, 13, 8, ?_⟩
  have hnodup :
      [s 0, s 1, s 2, s 3, r 0, r 1, r 2, r 3, (8 : Fin 14), 9, 10, 11, 12, 13].Nodup := by
    decide
  refine ⟨multicast_equiv_direct s r 9 10 11 12 13 8
    (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact multicast_step1_distributor_split s r 9 10 11 12 13 (by decide)
  · exact not_weakBisim_multicast_direct s r 9 10 11 12 13 8 hnodup
  · exact not_weakBisim_lossy_multicast_direct s r 9 10 11 12 13 8 (by decide)
  · exact not_weakBisim_distributor_splitting_nil (Chan := Fin 14) (Val := ℕ) 0

end NegativeAndWitness

end Papers.arxiv_2208_11241
