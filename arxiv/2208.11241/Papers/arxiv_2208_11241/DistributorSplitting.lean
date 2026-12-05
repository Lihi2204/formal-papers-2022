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

public import Papers.arxiv_2208_11241.CommunicationNet

import Mathlib.Data.List.Perm.Basic

/-!
# Distributor Splitting Lemma and First Rewriting Step

This module proves the **distributor splitting lemma** (`arXiv:2208.11241`, Section 4 and
Figure 4) and applies it algebraically via weak-bisimilarity congruence to prove Step 1 of
the broadcast correctness proof (`arXiv:2208.11241`, Figure 3). It also proves supporting
inversion lemmas for packet-bag processes (`withPackets`) and communication-net components.

## Main definitions

* `Papers.arxiv_2208_11241.Proc.τReachMod`: reflexive-transitive silent reachability
  between packet-bag configurations modulo strong bisimilarity.
* `Papers.arxiv_2208_11241.Proc.sTrReachMod`: saturated-transition reachability
  between packet-bag configurations modulo strong bisimilarity.

## Main results

* `Papers.arxiv_2208_11241.Proc.tr_withPackets`: complete transition inversion for a
  process in parallel with an asynchronous packet bag.
* `Papers.arxiv_2208_11241.distributor_splitting`: for any nonempty target list `bs ≠ []`,
  `+ a ∥ ? b₁ ∥ ... ∥ ? bₙ ∥ (a ⇒ [b₁, ..., bₙ])` is weakly bisimilar to
  `+ a ∥ ? b₁ ∥ ... ∥ ? bₙ ∥ (a → b₁) ∥ ... ∥ (a → bₙ)`
  (`arXiv:2208.11241`, Figure 4).
* `Papers.arxiv_2208_11241.multicast_step1_distributor_split`: equivalence of the
  multicast network `M` and the split-distributor network `M_after_split` up to loss on
  `[r 0, r 1, r 2, r 3]` (`arXiv:2208.11241`, Figure 3).
-/

public section

namespace Papers.arxiv_2208_11241

open Cslib.LTS

universe u v

namespace Proc

section PacketBagTransitions

variable {Chan : Type u} {Val : Type v}

/-- Transition inversion for `withPackets base pkts`. -/
theorem tr_withPackets {base s' : Proc Chan Val} {pkts : List (Chan × Val)}
    {μ : Act Chan Val} (h : Tr (withPackets base pkts) μ s') :
    (∃ c v pkts', pkts.Perm ((c, v) :: pkts') ∧ μ = .send c v ∧
      s' ~ₚ withPackets base pkts') ∨
    (∃ b', Tr base μ b' ∧ s' ~ₚ withPackets b' pkts) ∨
    (∃ c v pkts' b', pkts.Perm ((c, v) :: pkts') ∧ μ = .τ ∧
      Tr base (.recv c v) b' ∧ s' ~ₚ withPackets b' pkts') := by
  induction pkts generalizing μ s' with
  | nil => exact Or.inr (Or.inl ⟨s', h, strongBisim_refl s'⟩)
  | cons kv pkts ih =>
    rw [withPackets_cons] at h
    cases h with
    | parL hl =>
      cases hl with
      | send =>
        exact Or.inl ⟨kv.1, kv.2, pkts, .refl _, rfl, bisim_nil_par _⟩
    | parR hr =>
      rcases ih hr with ⟨c, v, pkts', hperm, rfl, hs'⟩ | ⟨b', hb', hs'⟩ |
        ⟨c, v, pkts', b', hperm, rfl, hb', hs'⟩
      · refine Or.inl ⟨c, v, kv :: pkts', (hperm.cons kv).trans (.swap _ _ _), rfl, ?_⟩
        exact bisim_congr_par_right _ hs'
      · exact Or.inr (Or.inl ⟨b', hb', bisim_congr_par_right _ hs'⟩)
      · refine Or.inr (Or.inr ⟨c, v, kv :: pkts', b',
          (hperm.cons kv).trans (.swap _ _ _), rfl, hb', ?_⟩)
        exact bisim_congr_par_right _ hs'
    | @com _ _ _ _ _ μ₂ hco hl hr =>
      cases hl with
      | send =>
        have hco' : μ₂ = .recv kv.1 kv.2 := by
          cases hco
          rfl
        subst hco'
        rcases ih hr with ⟨_, _, _, _, hbad, _⟩ | ⟨b', hb', hs'⟩ |
          ⟨_, _, _, _, _, hbad, _, _⟩
        · cases hbad
        · exact Or.inr (Or.inr ⟨kv.1, kv.2, pkts, b', .refl _, rfl, hb',
            (bisim_nil_par _).trans hs'⟩)
        · cases hbad

/-- A `withPackets` configuration can fire a single packet send `(c, v) ∈ pkts`. -/
theorem tr_withPackets_send {base : Proc Chan Val} {pkts pkts' : List (Chan × Val)}
    {c : Chan} {v : Val} (hperm : pkts.Perm ((c, v) :: pkts')) :
    ∃ s', Tr (withPackets base pkts) (.send c v) s' ∧ s' ~ₚ withPackets base pkts' := by
  have htr : Tr ((Proc.send c v).par (withPackets base pkts')) (.send c v)
      (Proc.nil.par (withPackets base pkts')) :=
    Tr.parL Tr.send
  obtain ⟨s', htr', hbis⟩ := (bisim_withPackets_perm base hperm).follow_snd htr
  exact ⟨s', htr', hbis.trans (bisim_nil_par _)⟩

/-- A `withPackets` configuration can lift any transition of `base`. -/
theorem tr_withPackets_base {base b' : Proc Chan Val} {pkts : List (Chan × Val)}
    {μ : Act Chan Val} (htr : Tr base μ b') :
    ∃ s', Tr (withPackets base pkts) μ s' ∧ s' ~ₚ withPackets b' pkts := by
  induction pkts with
  | nil => exact ⟨b', htr, strongBisim_refl b'⟩
  | cons kv pkts ih =>
    obtain ⟨s', htr', hbis'⟩ := ih
    exact ⟨(Proc.send kv.1 kv.2).par s', .parR htr', bisim_congr_par_right _ hbis'⟩

/-- A `withPackets` configuration can synchronize a buffered packet `(c, v)` with a receive
transition of `base`. -/
theorem tr_withPackets_com {base b' : Proc Chan Val} {pkts pkts' : List (Chan × Val)}
    {c : Chan} {v : Val} (hperm : pkts.Perm ((c, v) :: pkts'))
    (htr : Tr base (.recv c v) b') :
    ∃ s', Tr (withPackets base pkts) .τ s' ∧ s' ~ₚ withPackets b' pkts' := by
  obtain ⟨s', htr', hbis⟩ := tr_withPackets_base (pkts := pkts') htr
  have hcom : Tr ((Proc.send c v).par (withPackets base pkts')) .τ (Proc.nil.par s') :=
    .com (.sr c v) .send htr'
  obtain ⟨t', htr'', hbis''⟩ := (bisim_withPackets_perm base hperm).follow_snd hcom
  exact ⟨t', htr'', hbis''.trans ((bisim_nil_par _).trans hbis)⟩

/-- Silent reachability between packet-bag configurations modulo strong bisimilarity. -/
@[expose] def τReachMod (base : Proc Chan Val) (pkts₁ pkts₂ : List (Chan × Val)) : Prop :=
  ∃ s', lts.τSTr (withPackets base pkts₁) s' ∧ s' ~ₚ withPackets base pkts₂

/-- Saturated transition reachability between packet-bag configurations modulo strong
bisimilarity. -/
@[expose] def sTrReachMod (base : Proc Chan Val) (pkts₁ : List (Chan × Val)) (μ : Act Chan Val)
    (pkts₂ : List (Chan × Val)) : Prop :=
  ∃ s', lts.STr (withPackets base pkts₁) μ s' ∧ s' ~ₚ withPackets base pkts₂

theorem τReachMod.refl (base : Proc Chan Val) (pkts : List (Chan × Val)) :
    τReachMod base pkts pkts :=
  ⟨withPackets base pkts, .refl, strongBisim_refl _⟩

theorem τReachMod.of_perm (base : Proc Chan Val) {pkts₁ pkts₂ : List (Chan × Val)}
    (h : pkts₁.Perm pkts₂) : τReachMod base pkts₁ pkts₂ :=
  ⟨withPackets base pkts₁, .refl, bisim_withPackets_perm base h⟩

theorem τReachMod.trans {base : Proc Chan Val} {p₁ p₂ p₃ : List (Chan × Val)}
    (h₁ : τReachMod base p₁ p₂) (h₂ : τReachMod base p₂ p₃) : τReachMod base p₁ p₃ := by
  obtain ⟨s₁, hτ₁, hbis₁⟩ := h₁
  obtain ⟨s₂, hτ₂, hbis₂⟩ := h₂
  obtain ⟨s₃, hτ₃, hbis₃⟩ := bisimilarity_follow_τSTr hbis₁.symm hτ₂
  exact ⟨s₃, hτ₁.trans hτ₃, hbis₃.symm.trans hbis₂⟩

theorem τReachMod.step {base : Proc Chan Val} {p₁ p₂ : List (Chan × Val)}
    (h : ∃ s', Tr (withPackets base p₁) .τ s' ∧ s' ~ₚ withPackets base p₂) :
    τReachMod base p₁ p₂ := by
  obtain ⟨s', htr, hbis⟩ := h
  exact ⟨s', Relation.ReflTransGen.single htr, hbis⟩

theorem sTrReachMod.comp {base : Proc Chan Val} {p₁ p₂ p₃ p₄ : List (Chan × Val)}
    {μ : Act Chan Val} (h₁ : τReachMod base p₁ p₂) (h₂ : sTrReachMod base p₂ μ p₃)
    (h₃ : τReachMod base p₃ p₄) : sTrReachMod base p₁ μ p₄ := by
  obtain ⟨s₁, hτ₁, hbis₁⟩ := h₁
  obtain ⟨s₂, hstr₂, hbis₂⟩ := h₂
  obtain ⟨s₃, hτ₃, hbis₃⟩ := h₃
  obtain ⟨t₂, hstr₂', hbt₂⟩ := bisimilarity_follow_sTr hbis₁.symm hstr₂
  obtain ⟨t₃, hτ₃', hbt₃⟩ := bisimilarity_follow_τSTr (hbt₂.symm.trans hbis₂).symm hτ₃
  have hs₁ : lts.STr (withPackets base p₁) .τ s₁ := (lts.sTr_τSTr_iff).mpr hτ₁
  have hs₃ : lts.STr t₂ .τ t₃ := (lts.sTr_τSTr_iff).mpr hτ₃'
  exact ⟨t₃, STr.comp hs₁ hstr₂' hs₃, hbt₃.symm.trans hbis₃⟩

theorem sTrReachMod.single {base : Proc Chan Val} {p₁ p₂ : List (Chan × Val)}
    {μ : Act Chan Val} (h : ∃ s', Tr (withPackets base p₁) μ s' ∧ s' ~ₚ withPackets base p₂) :
    sTrReachMod base p₁ μ p₂ := by
  obtain ⟨s', htr, hbis⟩ := h
  exact ⟨s', .single htr, hbis⟩

theorem sTrReachMod.of_τ {base : Proc Chan Val} {p₁ p₂ : List (Chan × Val)}
    (h : τReachMod base p₁ p₂) : sTrReachMod base p₁ .τ p₂ := by
  obtain ⟨s', hτ, hbis⟩ := h
  exact ⟨s', (lts.sTr_τSTr_iff).mpr hτ, hbis⟩

end PacketBagTransitions

section ComponentInversion

variable {Chan : Type u} {Val : Type v}

/-- Transition inversion for `distributor a bs`. -/
theorem tr_distributor {a : Chan} {bs : List Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (distributor a bs) μ s') :
    ∃ v, μ = .recv a v ∧ s' ~ₚ withPackets (distributor a bs) (bs.map (·, v)) := by
  cases h with
  | rep hr =>
    cases hr with
    | @recv _ _ v =>
      refine ⟨v, rfl, ?_⟩
      exact (bisim_congr_par_left _ (bisim_sendAll_withPackets bs v)).trans
        (bisim_withPackets_par_left .nil (distributor a bs) (bs.map (·, v))).symm |>.trans
        (bisim_congr_withPackets _ (bisim_nil_par _))
  | repCom hco h₁ h₂ =>
    cases h₁
    cases h₂
    cases hco

/-- Firing a `distributor a bs` on an input value `v`. -/
theorem tr_distributor_recv (a : Chan) (bs : List Chan) (v : Val) :
    ∃ s', Tr (distributor a bs) (.recv a v) s' ∧
      s' ~ₚ withPackets (distributor a bs) (bs.map (·, v)) := by
  refine ⟨(sendAll bs v).par (distributor a bs), .rep .recv, ?_⟩
  exact (bisim_congr_par_left _ (bisim_sendAll_withPackets bs v)).trans
    (bisim_withPackets_par_left .nil (distributor a bs) (bs.map (·, v))).symm |>.trans
    (bisim_congr_withPackets _ (bisim_nil_par _))

/-- Transition inversion for `loser a`. -/
theorem tr_loser {a : Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (loser a) μ s') : ∃ v, μ = .recv a v ∧ s' ~ₚ loser a := by
  obtain ⟨v, rfl, hbis⟩ := tr_distributor h
  exact ⟨v, rfl, hbis⟩

/-- Firing a `loser a` on an input value `v`. -/
theorem tr_loser_recv (a : Chan) (v : Val) :
    ∃ s', Tr (loser a) (.recv a v) s' ∧ s' ~ₚ loser a :=
  tr_distributor_recv a [] v

/-- Transition inversion for `duplicator a`. -/
theorem tr_duplicator {a : Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (duplicator a) μ s') :
    ∃ v, μ = .recv a v ∧ s' ~ₚ withPackets (duplicator a) [(a, v), (a, v)] := by
  obtain ⟨v, rfl, hbis⟩ := tr_distributor h
  exact ⟨v, rfl, hbis⟩

/-- Firing a `duplicator a` on an input value `v`. -/
theorem tr_duplicator_recv (a : Chan) (v : Val) :
    ∃ s', Tr (duplicator a) (.recv a v) s' ∧
      s' ~ₚ withPackets (duplicator a) [(a, v), (a, v)] :=
  tr_distributor_recv a [a, a] v

/-- Transition inversion for `duploser a`. -/
theorem tr_duploser {a : Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (duploser a) μ s') :
    ∃ v, μ = .recv a v ∧
      (s' ~ₚ duploser a ∨ s' ~ₚ withPackets (duploser a) [(a, v), (a, v)]) := by
  cases h with
  | parL hl =>
    obtain ⟨v, rfl, hbis⟩ := tr_loser hl
    exact ⟨v, rfl, Or.inl (bisim_congr_par_left _ hbis)⟩
  | parR hr =>
    obtain ⟨v, rfl, hbis⟩ := tr_duplicator hr
    refine ⟨v, rfl, Or.inr ?_⟩
    exact (bisim_congr_par_right _ hbis).trans
      (bisim_withPackets_par_right (loser a) (duplicator a) [(a, v), (a, v)]).symm
  | com hco h₁ h₂ =>
    obtain ⟨_, rfl, _⟩ := tr_loser h₁
    obtain ⟨_, hμ, _⟩ := tr_duplicator h₂
    subst hμ
    cases hco

/-- Firing the losing branch of `duploser a`. -/
theorem tr_duploser_lose (a : Chan) (v : Val) :
    ∃ s', Tr (duploser a) (.recv a v) s' ∧ s' ~ₚ duploser a := by
  obtain ⟨s', htr, hbis⟩ := tr_loser_recv a v
  exact ⟨_, .parL htr, bisim_congr_par_left _ hbis⟩

/-- Firing the duplicating branch of `duploser a`. -/
theorem tr_duploser_dup (a : Chan) (v : Val) :
    ∃ s', Tr (duploser a) (.recv a v) s' ∧
      s' ~ₚ withPackets (duploser a) [(a, v), (a, v)] := by
  obtain ⟨s', htr, hbis⟩ := tr_duplicator_recv a v
  refine ⟨_, .parR htr, ?_⟩
  exact (bisim_congr_par_right _ hbis).trans
    (bisim_withPackets_par_right (loser a) (duplicator a) [(a, v), (a, v)]).symm

/-- Transition inversion for `bridge a b`. -/
theorem tr_bridge {a b : Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (bridge a b) μ s') :
    ∃ v, μ = .recv a v ∧ s' ~ₚ withPackets (bridge a b) [(b, v)] := by
  obtain ⟨v, rfl, hbis⟩ := tr_distributor h
  exact ⟨v, rfl, hbis⟩

/-- Firing `bridge a b` on an input value `v`. -/
theorem tr_bridge_recv (a b : Chan) (v : Val) :
    ∃ s', Tr (bridge a b) (.recv a v) s' ∧ s' ~ₚ withPackets (bridge a b) [(b, v)] :=
  tr_distributor_recv a [b] v

/-- Transition inversion for `losers bs`. -/
theorem tr_losers {bs : List Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (losers bs) μ s') :
    ∃ b ∈ bs, ∃ v, μ = .recv b v ∧ s' ~ₚ losers bs := by
  induction bs generalizing μ s' with
  | nil => cases h
  | cons b bs ih =>
    rw [losers_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis⟩ := tr_loser hl
      exact ⟨b, List.mem_cons_self, v, rfl, bisim_congr_par_left _ hbis⟩
    | parR hr =>
      obtain ⟨c, hc, v, rfl, hbis⟩ := ih hr
      exact ⟨c, List.mem_cons_of_mem b hc, v, rfl, bisim_congr_par_right _ hbis⟩
    | com hco hl hr =>
      obtain ⟨_, hμ₁, _⟩ := tr_loser hl
      obtain ⟨_, _, _, hμ₂, _⟩ := ih hr
      rw [hμ₁, hμ₂] at hco
      cases hco

/-- Firing a loser on `b ∈ bs` inside `losers bs`. -/
theorem tr_losers_recv {bs : List Chan} {b : Chan} (hb : b ∈ bs) (v : Val) :
    ∃ s', Tr (losers bs : Proc Chan Val) (.recv b v) s' ∧ s' ~ₚ losers bs := by
  induction bs with
  | nil => cases hb
  | cons c bs ih =>
    rw [losers_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · obtain ⟨s', htr, hbis⟩ := tr_loser_recv b v
      exact ⟨_, .parL htr, bisim_congr_par_left _ hbis⟩
    · obtain ⟨s', htr, hbis⟩ := ih hb'
      exact ⟨_, .parR htr, bisim_congr_par_right _ hbis⟩

/-- Transition inversion for `bridges a bs`. -/
theorem tr_bridges {a : Chan} {bs : List Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (bridges a bs) μ s') :
    ∃ b ∈ bs, ∃ v, μ = .recv a v ∧ s' ~ₚ withPackets (bridges a bs) [(b, v)] := by
  induction bs generalizing μ s' with
  | nil => cases h
  | cons b bs ih =>
    rw [bridges_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis⟩ := tr_bridge hl
      refine ⟨b, List.mem_cons_self, v, rfl, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (bridge a b) (bridges a bs) [(b, v)]).symm
    | parR hr =>
      obtain ⟨c, hc, v, rfl, hbis⟩ := ih hr
      refine ⟨c, List.mem_cons_of_mem b hc, v, rfl, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans
        (bisim_withPackets_par_right (bridge a b) (bridges a bs) [(c, v)]).symm
    | com hco hl hr =>
      obtain ⟨_, rfl, _⟩ := tr_bridge hl
      obtain ⟨_, _, _, hμ, _⟩ := ih hr
      subst hμ
      cases hco

/-- Firing a bridge to `b ∈ bs` inside `bridges a bs`. -/
theorem tr_bridges_recv {a : Chan} {bs : List Chan} {b : Chan} (hb : b ∈ bs) (v : Val) :
    ∃ s', Tr (bridges a bs : Proc Chan Val) (.recv a v) s' ∧
      s' ~ₚ withPackets (bridges a bs) [(b, v)] := by
  induction bs with
  | nil => cases hb
  | cons c bs ih =>
    rw [bridges_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · obtain ⟨s', htr, hbis⟩ := tr_bridge_recv a b v
      refine ⟨_, .parL htr, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (bridge a b) (bridges a bs) [(b, v)]).symm
    · obtain ⟨s', htr, hbis⟩ := ih hb'
      refine ⟨_, .parR htr, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans
        (bisim_withPackets_par_right (bridge a c) (bridges a bs) [(b, v)]).symm

end ComponentInversion

end Proc

section DistributorSplitting

variable {Chan : Type u} {Val : Type v}

open Proc

private def splitLeft (a : Chan) (bs : List Chan) : Proc Chan Val :=
  (duplicator a).par ((losers bs).par (distributor a bs))

private def splitRight (a : Chan) (bs : List Chan) : Proc Chan Val :=
  (duplicator a).par ((losers bs).par (bridges a bs))

private theorem tr_splitLeft {a : Chan} {bs : List Chan} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (splitLeft a bs : Proc Chan Val) μ s') :
    (∃ v, μ = .recv a v ∧
      s' ~ₚ withPackets (splitLeft a bs) [(a, v), (a, v)]) ∨
    (∃ b ∈ bs, ∃ v, μ = .recv b v ∧ s' ~ₚ splitLeft a bs) ∨
    (∃ v, μ = .recv a v ∧
      s' ~ₚ withPackets (splitLeft a bs) (bs.map (·, v))) := by
  cases h with
  | parL hl =>
    obtain ⟨v, rfl, hbis⟩ := tr_duplicator hl
    refine Or.inl ⟨v, rfl, ?_⟩
    exact (bisim_congr_par_left _ hbis).trans
      (bisim_withPackets_par_left (duplicator a) _ [(a, v), (a, v)]).symm
  | parR hr =>
    cases hr with
    | parL hlos =>
      obtain ⟨b, hb, v, rfl, hbis⟩ := tr_losers hlos
      exact Or.inr (Or.inl ⟨b, hb, v, rfl, bisim_congr_par_right _ (bisim_congr_par_left _ hbis)⟩)
    | parR hdist =>
      obtain ⟨v, rfl, hbis⟩ := tr_distributor hdist
      refine Or.inr (Or.inr ⟨v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
        (bisim_congr_par_right _
          (bisim_withPackets_par_right (losers bs) (distributor a bs) (bs.map (·, v))).symm).trans
          (bisim_withPackets_par_right (duplicator a) _ (bs.map (·, v))).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, _, _, rfl, _⟩ := tr_losers h₁
      obtain ⟨_, hμ, _⟩ := tr_distributor h₂
      subst hμ
      cases hco
  | com hco h₁ h₂ =>
    obtain ⟨_, rfl, _⟩ := tr_duplicator h₁
    cases h₂ with
    | parL hlos =>
      obtain ⟨_, _, _, hμ, _⟩ := tr_losers hlos
      subst hμ
      cases hco
    | parR hdist =>
      obtain ⟨_, hμ, _⟩ := tr_distributor hdist
      subst hμ
      cases hco
    | com _ _ _ => cases hco

private theorem tr_splitRight {a : Chan} {bs : List Chan} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (splitRight a bs : Proc Chan Val) μ s') :
    (∃ v, μ = .recv a v ∧
      s' ~ₚ withPackets (splitRight a bs) [(a, v), (a, v)]) ∨
    (∃ b ∈ bs, ∃ v, μ = .recv b v ∧ s' ~ₚ splitRight a bs) ∨
    (∃ b ∈ bs, ∃ v, μ = .recv a v ∧
      s' ~ₚ withPackets (splitRight a bs) [(b, v)]) := by
  cases h with
  | parL hl =>
    obtain ⟨v, rfl, hbis⟩ := tr_duplicator hl
    refine Or.inl ⟨v, rfl, ?_⟩
    exact (bisim_congr_par_left _ hbis).trans
      (bisim_withPackets_par_left (duplicator a) _ [(a, v), (a, v)]).symm
  | parR hr =>
    cases hr with
    | parL hlos =>
      obtain ⟨b, hb, v, rfl, hbis⟩ := tr_losers hlos
      exact Or.inr (Or.inl ⟨b, hb, v, rfl, bisim_congr_par_right _ (bisim_congr_par_left _ hbis)⟩)
    | parR hbr =>
      obtain ⟨b, hb, v, rfl, hbis⟩ := tr_bridges hbr
      refine Or.inr (Or.inr ⟨b, hb, v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
        (bisim_congr_par_right _
          (bisim_withPackets_par_right (losers bs) (bridges a bs) [(b, v)]).symm).trans
          (bisim_withPackets_par_right (duplicator a) _ [(b, v)]).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, _, _, rfl, _⟩ := tr_losers h₁
      obtain ⟨_, _, _, hμ, _⟩ := tr_bridges h₂
      subst hμ
      cases hco
  | com hco h₁ h₂ =>
    obtain ⟨_, rfl, _⟩ := tr_duplicator h₁
    cases h₂ with
    | parL hlos =>
      obtain ⟨_, _, _, hμ, _⟩ := tr_losers hlos
      subst hμ
      cases hco
    | parR hbr =>
      obtain ⟨_, _, _, hμ, _⟩ := tr_bridges hbr
      subst hμ
      cases hco
    | com _ _ _ => cases hco

private theorem splitLeft_dup_recv (a : Chan) (bs : List Chan) (v : Val) :
    ∃ s', Tr (splitLeft a bs : Proc Chan Val) (.recv a v) s' ∧
      s' ~ₚ withPackets (splitLeft a bs) [(a, v), (a, v)] := by
  obtain ⟨s', htr, hbis⟩ := tr_duplicator_recv a v
  exact ⟨_, .parL htr, (bisim_congr_par_left _ hbis).trans
    (bisim_withPackets_par_left (duplicator a) _ [(a, v), (a, v)]).symm⟩

private theorem splitLeft_lose_recv {a b : Chan} {bs : List Chan} (hb : b ∈ bs) (v : Val) :
    ∃ s', Tr (splitLeft a bs : Proc Chan Val) (.recv b v) s' ∧ s' ~ₚ splitLeft a bs := by
  obtain ⟨s', htr, hbis⟩ := tr_losers_recv hb v
  exact ⟨_, .parR (.parL htr), bisim_congr_par_right _ (bisim_congr_par_left _ hbis)⟩

private theorem splitLeft_dist_recv (a : Chan) (bs : List Chan) (v : Val) :
    ∃ s', Tr (splitLeft a bs : Proc Chan Val) (.recv a v) s' ∧
      s' ~ₚ withPackets (splitLeft a bs) (bs.map (·, v)) := by
  obtain ⟨s', htr, hbis⟩ := tr_distributor_recv a bs v
  refine ⟨_, .parR (.parR htr), ?_⟩
  exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
    (bisim_congr_par_right _
      (bisim_withPackets_par_right (losers bs) (distributor a bs) (bs.map (·, v))).symm).trans
      (bisim_withPackets_par_right (duplicator a) _ (bs.map (·, v))).symm

private theorem splitRight_dup_recv (a : Chan) (bs : List Chan) (v : Val) :
    ∃ s', Tr (splitRight a bs : Proc Chan Val) (.recv a v) s' ∧
      s' ~ₚ withPackets (splitRight a bs) [(a, v), (a, v)] := by
  obtain ⟨s', htr, hbis⟩ := tr_duplicator_recv a v
  exact ⟨_, .parL htr, (bisim_congr_par_left _ hbis).trans
    (bisim_withPackets_par_left (duplicator a) _ [(a, v), (a, v)]).symm⟩

private theorem splitRight_lose_recv {a b : Chan} {bs : List Chan} (hb : b ∈ bs) (v : Val) :
    ∃ s', Tr (splitRight a bs : Proc Chan Val) (.recv b v) s' ∧ s' ~ₚ splitRight a bs := by
  obtain ⟨s', htr, hbis⟩ := tr_losers_recv hb v
  exact ⟨_, .parR (.parL htr), bisim_congr_par_right _ (bisim_congr_par_left _ hbis)⟩

private theorem splitRight_bridge_recv {a b : Chan} {bs : List Chan} (hb : b ∈ bs) (v : Val) :
    ∃ s', Tr (splitRight a bs : Proc Chan Val) (.recv a v) s' ∧
      s' ~ₚ withPackets (splitRight a bs) [(b, v)] := by
  obtain ⟨s', htr, hbis⟩ := tr_bridges_recv hb v
  refine ⟨_, .parR (.parR htr), ?_⟩
  exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
    (bisim_congr_par_right _
      (bisim_withPackets_par_right (losers bs) (bridges a bs) [(b, v)]).symm).trans
      (bisim_withPackets_par_right (duplicator a) _ [(b, v)]).symm

private theorem splitRight_τReach_dup_replicate (a : Chan) (bs : List Chan) (v : Val)
    (k : ℕ) (pkts : List (Chan × Val)) :
    τReachMod (splitRight a bs) ((a, v) :: pkts) (List.replicate (k + 1) (a, v) ++ pkts) := by
  induction k with
  | zero => exact .refl _ _
  | succ k ih =>
    refine ih.trans (.step ?_)
    obtain ⟨s', htr, hbis⟩ := splitRight_dup_recv a bs v
    obtain ⟨t', hcom, hbis'⟩ := tr_withPackets_com
      (base := splitRight a bs) (pkts := List.replicate (k + 1) (a, v) ++ pkts)
      (pkts' := List.replicate k (a, v) ++ pkts) (.refl _) htr
    refine ⟨t', hcom, hbis'.trans ?_⟩
    exact (bisim_congr_withPackets _ hbis).trans
      (bisim_withPackets_withPackets _ [(a, v), (a, v)] _)

private theorem splitRight_τReach_bridges (a : Chan) (bs cs : List Chan)
    (hcs : ∀ c ∈ cs, c ∈ bs) (v : Val) (pkts : List (Chan × Val)) :
    τReachMod (splitRight a bs) (List.replicate cs.length (a, v) ++ pkts)
      (cs.map (·, v) ++ pkts) := by
  induction cs generalizing pkts with
  | nil => exact .refl _ _
  | cons c cs ih =>
    have hc : c ∈ bs := hcs c List.mem_cons_self
    have hcs' : ∀ d ∈ cs, d ∈ bs := fun d hd => hcs d (List.mem_cons_of_mem c hd)
    have hstep : τReachMod (splitRight a bs)
        (List.replicate (cs.length + 1) (a, v) ++ pkts)
        (List.replicate cs.length (a, v) ++ ((c, v) :: pkts)) := by
      refine .step ?_
      obtain ⟨s', htr, hbis⟩ := splitRight_bridge_recv hc v
      obtain ⟨t', hcom, hbis'⟩ := tr_withPackets_com
        (base := splitRight a bs)
        (pkts := List.replicate (cs.length + 1) (a, v) ++ pkts)
        (pkts' := List.replicate cs.length (a, v) ++ pkts) (.refl _) htr
      refine ⟨t', hcom, hbis'.trans ?_⟩
      refine (bisim_congr_withPackets _ hbis).trans <|
        (bisim_withPackets_withPackets _ [(c, v)] _).trans ?_
      rw [List.singleton_append]
      exact bisim_withPackets_perm _ List.perm_middle.symm
    refine hstep.trans <| (ih hcs' ((c, v) :: pkts)).trans ?_
    exact τReachMod.of_perm _ (by simp [List.perm_middle])

private theorem splitLeft_τReach_drop_all (a : Chan) (bs cs : List Chan)
    (hcs : ∀ c ∈ cs, c ∈ bs) (v : Val) (pkts : List (Chan × Val)) :
    τReachMod (splitLeft a bs) (cs.map (·, v) ++ pkts) pkts := by
  induction cs with
  | nil => exact .refl _ _
  | cons c cs ih =>
    have hc : c ∈ bs := hcs c List.mem_cons_self
    have hcs' : ∀ d ∈ cs, d ∈ bs := fun d hd => hcs d (List.mem_cons_of_mem c hd)
    have hstep : τReachMod (splitLeft a bs) ((c, v) :: (cs.map (·, v) ++ pkts))
        (cs.map (·, v) ++ pkts) := by
      refine .step ?_
      obtain ⟨s', htr, hbis⟩ := splitLeft_lose_recv hc v
      obtain ⟨t', hcom, hbis'⟩ := tr_withPackets_com (pkts := (c, v) :: (cs.map (·, v) ++ pkts))
        (pkts' := cs.map (·, v) ++ pkts) (.refl _) htr
      exact ⟨t', hcom, hbis'.trans (bisim_congr_withPackets _ hbis)⟩
    exact hstep.trans (ih hcs')

private theorem splitRight_match_dist (a : Chan) (bs : List Chan) (hbs : bs ≠ [])
    (v : Val) (pkts : List (Chan × Val)) :
    sTrReachMod (splitRight a bs) pkts (.recv a v) (bs.map (·, v) ++ pkts) := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b₀ bs' =>
    cases bs' with
    | nil =>
      obtain ⟨s', htr, hbis⟩ := splitRight_bridge_recv (bs := [b₀]) List.mem_cons_self v
      obtain ⟨t', htr', hbis'⟩ := tr_withPackets_base (pkts := pkts) htr
      refine .single ⟨t', htr', hbis'.trans ?_⟩
      exact (bisim_congr_withPackets pkts hbis).trans
        (bisim_withPackets_withPackets _ [(b₀, v)] pkts)
    | cons b₁ bs'' =>
      have hrecv : sTrReachMod (splitRight a (b₀ :: b₁ :: bs'')) pkts (.recv a v)
          ((a, v) :: (a, v) :: pkts) := by
        obtain ⟨s', htr, hbis⟩ := splitRight_dup_recv a (b₀ :: b₁ :: bs'') v
        obtain ⟨t', htr', hbis'⟩ := tr_withPackets_base (pkts := pkts) htr
        refine .single ⟨t', htr', hbis'.trans ?_⟩
        exact (bisim_congr_withPackets pkts hbis).trans
          (bisim_withPackets_withPackets _ [(a, v), (a, v)] pkts)
      have hdup := splitRight_τReach_dup_replicate a (b₀ :: b₁ :: bs'') v
        bs''.length ((a, v) :: pkts)
      have hperm : (List.replicate (bs''.length + 1) (a, v) ++ ((a, v) :: pkts)).Perm
          (List.replicate (b₀ :: b₁ :: bs'').length (a, v) ++ pkts) := by
        have hlen : (b₀ :: b₁ :: bs'').length = bs''.length + 2 := rfl
        rw [hlen, List.replicate_succ]
        exact List.perm_middle
      have hbr := splitRight_τReach_bridges a (b₀ :: b₁ :: bs'') (b₀ :: b₁ :: bs'')
        (fun _ h => h) v pkts
      exact sTrReachMod.comp (.refl _ _) hrecv
        (hdup.trans ((τReachMod.of_perm _ hperm).trans hbr))

private theorem splitRight_match_dist_com (a : Chan) (bs : List Chan) (hbs : bs ≠ [])
    {pkts pkts' : List (Chan × Val)} (v : Val) (hperm : pkts.Perm ((a, v) :: pkts')) :
    τReachMod (splitRight a bs) pkts (bs.map (·, v) ++ pkts') := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b₀ bs' =>
    have hdup := splitRight_τReach_dup_replicate a (b₀ :: bs') v bs'.length pkts'
    have hbr := splitRight_τReach_bridges a (b₀ :: bs') (b₀ :: bs') (fun _ h => h) v pkts'
    have hlen : (b₀ :: bs').length = bs'.length + 1 := rfl
    rw [hlen] at hbr
    exact (τReachMod.of_perm _ hperm).trans (hdup.trans hbr)

private theorem splitLeft_match_bridge {a b : Chan} {bs : List Chan} (hb : b ∈ bs)
    (v : Val) (pkts : List (Chan × Val)) :
    sTrReachMod (splitLeft a bs) pkts (.recv a v) ((b, v) :: pkts) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hb
  have hrecv : sTrReachMod (splitLeft a (l₁ ++ b :: l₂)) pkts (.recv a v)
      ((l₁ ++ b :: l₂).map (·, v) ++ pkts) := by
    obtain ⟨s', htr, hbis⟩ := splitLeft_dist_recv a (l₁ ++ b :: l₂) v
    obtain ⟨t', htr', hbis'⟩ := tr_withPackets_base (pkts := pkts) htr
    refine .single ⟨t', htr', hbis'.trans ?_⟩
    exact (bisim_congr_withPackets pkts hbis).trans
      (bisim_withPackets_withPackets _ _ pkts)
  have hperm : ((l₁ ++ b :: l₂).map (·, v) ++ pkts).Perm
      ((l₁ ++ l₂).map (·, v) ++ ((b, v) :: pkts)) := by
    rw [List.map_append, List.map_cons, List.map_append, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_middle.symm
  have hdrop := splitLeft_τReach_drop_all a (l₁ ++ b :: l₂) (l₁ ++ l₂)
    (fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem b h))
    v ((b, v) :: pkts)
  exact sTrReachMod.comp (.refl _ _) hrecv ((τReachMod.of_perm _ hperm).trans hdrop)

private theorem splitLeft_match_bridge_com {a b : Chan} {bs : List Chan} (hb : b ∈ bs)
    {pkts pkts' : List (Chan × Val)} (v : Val) (hperm : pkts.Perm ((a, v) :: pkts')) :
    τReachMod (splitLeft a bs) pkts ((b, v) :: pkts') := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hb
  have hstep : τReachMod (splitLeft a (l₁ ++ b :: l₂)) pkts
      ((l₁ ++ b :: l₂).map (·, v) ++ pkts') := by
    refine .step ?_
    obtain ⟨s', htr, hbis⟩ := splitLeft_dist_recv a (l₁ ++ b :: l₂) v
    obtain ⟨t', hcom, hbis'⟩ := tr_withPackets_com (pkts := pkts) (pkts' := pkts') hperm htr
    refine ⟨t', hcom, hbis'.trans ?_⟩
    exact (bisim_congr_withPackets pkts' hbis).trans
      (bisim_withPackets_withPackets _ _ pkts')
  have hperm' : ((l₁ ++ b :: l₂).map (·, v) ++ pkts').Perm
      ((l₁ ++ l₂).map (·, v) ++ ((b, v) :: pkts')) := by
    rw [List.map_append, List.map_cons, List.map_append, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_middle.symm
  have hdrop := splitLeft_τReach_drop_all a (l₁ ++ b :: l₂) (l₁ ++ l₂)
    (fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem b h))
    v ((b, v) :: pkts')
  exact hstep.trans ((τReachMod.of_perm _ hperm').trans hdrop)

private inductive SplitRel (a : Chan) (bs : List Chan) : Proc Chan Val → Proc Chan Val → Prop where
  | mk (pkts : List (Chan × Val)) :
      SplitRel a bs (withPackets (splitLeft a bs) pkts) (withPackets (splitRight a bs) pkts)

private theorem splitRel_isSWBisimUpToStrong (a : Chan) (bs : List Chan) (hbs : bs ≠ []) :
    IsSWBisimulationUpToStrong Proc.lts (SplitRel (Chan := Chan) (Val := Val) a bs) := by
  intro s₁ s₂ hr μ
  cases hr with
  | mk pkts =>
    constructor
    · intro s₁' htr
      rcases tr_withPackets htr with ⟨c, v, pkts', hperm, rfl, hs'⟩ | ⟨b', hb', hs'⟩ |
        ⟨c, v, pkts', b', hperm, rfl, hb', hs'⟩
      · obtain ⟨s₂', htr₂, hs₂'⟩ := tr_withPackets_send (base := splitRight a bs) hperm
        exact ⟨s₂', .single htr₂, ⟨_, hs', _, .mk pkts', hs₂'.symm⟩⟩
      · rcases tr_splitLeft hb' with ⟨v, rfl, hb''⟩ | ⟨b, hb, v, rfl, hb''⟩ |
          ⟨v, rfl, hb''⟩
        · obtain ⟨s₂', htr₂, hs₂'⟩ := splitRight_dup_recv a bs v
          obtain ⟨t₂', htr₂', ht₂'⟩ := tr_withPackets_base (pkts := pkts) htr₂
          have hs₁' : s₁' ~ₚ withPackets (splitLeft a bs) ([(a, v), (a, v)] ++ pkts) :=
            hs'.trans <| (bisim_congr_withPackets pkts hb'').trans
              (bisim_withPackets_withPackets _ _ pkts)
          have ht₂'' : t₂' ~ₚ withPackets (splitRight a bs) ([(a, v), (a, v)] ++ pkts) :=
            ht₂'.trans <| (bisim_congr_withPackets pkts hs₂').trans
              (bisim_withPackets_withPackets _ _ pkts)
          exact ⟨t₂', .single htr₂', ⟨_, hs₁', _, .mk _, ht₂''.symm⟩⟩
        · obtain ⟨s₂', htr₂, hs₂'⟩ := splitRight_lose_recv hb v
          obtain ⟨t₂', htr₂', ht₂'⟩ := tr_withPackets_base (pkts := pkts) htr₂
          exact ⟨t₂', .single htr₂',
            ⟨_, hs'.trans (bisim_congr_withPackets pkts hb''), _, .mk pkts,
              (ht₂'.trans (bisim_congr_withPackets pkts hs₂')).symm⟩⟩
        · obtain ⟨t₂', hstr₂, ht₂'⟩ := splitRight_match_dist a bs hbs v pkts
          have hs₁' : s₁' ~ₚ withPackets (splitLeft a bs) (bs.map (·, v) ++ pkts) :=
            hs'.trans <| (bisim_congr_withPackets pkts hb'').trans
              (bisim_withPackets_withPackets _ _ pkts)
          exact ⟨t₂', hstr₂, ⟨_, hs₁', _, .mk _, ht₂'.symm⟩⟩
      · rcases tr_splitLeft hb' with ⟨v', hμ, hb''⟩ | ⟨b, hb, v', hμ, hb''⟩ |
          ⟨v', hμ, hb''⟩
        · cases hμ
          obtain ⟨s₂', htr₂, hs₂'⟩ := splitRight_dup_recv a bs v
          obtain ⟨t₂', htr₂', ht₂'⟩ := tr_withPackets_com hperm htr₂
          have hs₁' : s₁' ~ₚ withPackets (splitLeft a bs) ([(a, v), (a, v)] ++ pkts') :=
            hs'.trans <| (bisim_congr_withPackets pkts' hb'').trans
              (bisim_withPackets_withPackets _ _ pkts')
          have ht₂'' : t₂' ~ₚ withPackets (splitRight a bs) ([(a, v), (a, v)] ++ pkts') :=
            ht₂'.trans <| (bisim_congr_withPackets pkts' hs₂').trans
              (bisim_withPackets_withPackets _ _ pkts')
          exact ⟨t₂', .single htr₂', ⟨_, hs₁', _, .mk _, ht₂''.symm⟩⟩
        · cases hμ
          obtain ⟨s₂', htr₂, hs₂'⟩ := splitRight_lose_recv hb v
          obtain ⟨t₂', htr₂', ht₂'⟩ := tr_withPackets_com hperm htr₂
          exact ⟨t₂', .single htr₂',
            ⟨_, hs'.trans (bisim_congr_withPackets pkts' hb''), _, .mk pkts',
              (ht₂'.trans (bisim_congr_withPackets pkts' hs₂')).symm⟩⟩
        · cases hμ
          obtain ⟨t₂', hτ₂, ht₂'⟩ := splitRight_match_dist_com a bs hbs v hperm
          have hs₁' : s₁' ~ₚ withPackets (splitLeft a bs) (bs.map (·, v) ++ pkts') :=
            hs'.trans <| (bisim_congr_withPackets pkts' hb'').trans
              (bisim_withPackets_withPackets _ _ pkts')
          exact ⟨t₂', (lts.sTr_τSTr_iff).mpr hτ₂, ⟨_, hs₁', _, .mk _, ht₂'.symm⟩⟩
    · intro s₂' htr
      rcases tr_withPackets htr with ⟨c, v, pkts', hperm, rfl, hs'⟩ | ⟨b', hb', hs'⟩ |
        ⟨c, v, pkts', b', hperm, rfl, hb', hs'⟩
      · obtain ⟨s₁', htr₁, hs₁'⟩ := tr_withPackets_send (base := splitLeft a bs) hperm
        exact ⟨s₁', .single htr₁, ⟨_, hs₁', _, .mk pkts', hs'.symm⟩⟩
      · rcases tr_splitRight hb' with ⟨v, rfl, hb''⟩ | ⟨b, hb, v, rfl, hb''⟩ |
          ⟨b, hb, v, rfl, hb''⟩
        · obtain ⟨s₁', htr₁, hs₁'⟩ := splitLeft_dup_recv a bs v
          obtain ⟨t₁', htr₁', ht₁'⟩ := tr_withPackets_base (pkts := pkts) htr₁
          have ht₁'' : t₁' ~ₚ withPackets (splitLeft a bs) ([(a, v), (a, v)] ++ pkts) :=
            ht₁'.trans <| (bisim_congr_withPackets pkts hs₁').trans
              (bisim_withPackets_withPackets _ _ pkts)
          have hs₂' : s₂' ~ₚ withPackets (splitRight a bs) ([(a, v), (a, v)] ++ pkts) :=
            hs'.trans <| (bisim_congr_withPackets pkts hb'').trans
              (bisim_withPackets_withPackets _ _ pkts)
          exact ⟨t₁', .single htr₁', ⟨_, ht₁'', _, .mk _, hs₂'.symm⟩⟩
        · obtain ⟨s₁', htr₁, hs₁'⟩ := splitLeft_lose_recv hb v
          obtain ⟨t₁', htr₁', ht₁'⟩ := tr_withPackets_base (pkts := pkts) htr₁
          exact ⟨t₁', .single htr₁',
            ⟨_, ht₁'.trans (bisim_congr_withPackets pkts hs₁'), _, .mk pkts,
              (hs'.trans (bisim_congr_withPackets pkts hb'')).symm⟩⟩
        · obtain ⟨t₁', hstr₁, ht₁'⟩ := splitLeft_match_bridge hb v pkts
          have hs₂' : s₂' ~ₚ withPackets (splitRight a bs) ((b, v) :: pkts) :=
            hs'.trans <| (bisim_congr_withPackets pkts hb'').trans
              (bisim_withPackets_withPackets _ [(b, v)] pkts)
          exact ⟨t₁', hstr₁, ⟨_, ht₁', _, .mk _, hs₂'.symm⟩⟩
      · rcases tr_splitRight hb' with ⟨v', hμ, hb''⟩ | ⟨b, hb, v', hμ, hb''⟩ |
          ⟨b, hb, v', hμ, hb''⟩
        · cases hμ
          obtain ⟨s₁', htr₁, hs₁'⟩ := splitLeft_dup_recv a bs v
          obtain ⟨t₁', htr₁', ht₁'⟩ := tr_withPackets_com hperm htr₁
          have ht₁'' : t₁' ~ₚ withPackets (splitLeft a bs) ([(a, v), (a, v)] ++ pkts') :=
            ht₁'.trans <| (bisim_congr_withPackets pkts' hs₁').trans
              (bisim_withPackets_withPackets _ _ pkts')
          have hs₂' : s₂' ~ₚ withPackets (splitRight a bs) ([(a, v), (a, v)] ++ pkts') :=
            hs'.trans <| (bisim_congr_withPackets pkts' hb'').trans
              (bisim_withPackets_withPackets _ _ pkts')
          exact ⟨t₁', .single htr₁', ⟨_, ht₁'', _, .mk _, hs₂'.symm⟩⟩
        · cases hμ
          obtain ⟨s₁', htr₁, hs₁'⟩ := splitLeft_lose_recv hb v
          obtain ⟨t₁', htr₁', ht₁'⟩ := tr_withPackets_com hperm htr₁
          exact ⟨t₁', .single htr₁',
            ⟨_, ht₁'.trans (bisim_congr_withPackets pkts' hs₁'), _, .mk pkts',
              (hs'.trans (bisim_congr_withPackets pkts' hb'')).symm⟩⟩
        · cases hμ
          obtain ⟨t₁', hτ₁, ht₁'⟩ := splitLeft_match_bridge_com hb v hperm
          have hs₂' : s₂' ~ₚ withPackets (splitRight a bs) ((b, v) :: pkts') :=
            hs'.trans <| (bisim_congr_withPackets pkts' hb'').trans
              (bisim_withPackets_withPackets _ [(b, v)] pkts')
          exact ⟨t₁', (lts.sTr_τSTr_iff).mpr hτ₁, ⟨_, ht₁', _, .mk _, hs₂'.symm⟩⟩

/-- **Distributor splitting lemma** (`arXiv:2208.11241`, Section 4 and Figure 4):
with a duplicator on the source channel `a` and losers on every target channel in `bs ≠ []`,
a distributor `a ⇒ bs` is weakly bisimilar to the parallel composition of bridges
`a → b` for `b ∈ bs`. -/
theorem distributor_splitting (a : Chan) (bs : List Chan) (hbs : bs ≠ []) :
    (Proc.duplicator a : Proc Chan Val).par ((Proc.losers bs).par (Proc.distributor a bs))
      ≈ₚ
    (Proc.duplicator a : Proc Chan Val).par ((Proc.losers bs).par (Proc.bridges a bs)) :=
  (splitRel_isSWBisimUpToStrong a bs hbs).le_weakBisimilarity (.mk [])

end DistributorSplitting

section Step1Proof

variable {Chan : Type u} {Val : Type v}

open Proc

/-- Parallel composition of duplosers on a channel list `ds`. -/
@[expose] def duplosers (ds : List Chan) : Proc Chan Val :=
  parList (ds.map duploser)

/-- Parallel composition of duplicators on a channel list `ds`. -/
@[expose] def duplicators (ds : List Chan) : Proc Chan Val :=
  parList (ds.map duplicator)

theorem bisim_duplicator_par_duplicator (a : Chan) :
    (duplicator a : Proc Chan Val).par (duplicator a) ~ₚ duplicator a :=
  bisim_rep_par_rep _

theorem bisim_duplicator_mem_duplicators {a : Chan} {ds : List Chan} (ha : a ∈ ds) :
    (duplicators ds : Proc Chan Val) ~ₚ (duplicator a).par (duplicators ds) := by
  obtain ⟨ds₁, ds₂, rfl⟩ := List.mem_iff_append.mp ha
  have hperm : (ds₁ ++ a :: ds₂).Perm (a :: ds₁ ++ ds₂) :=
    List.perm_middle (a := a) (l₁ := ds₁) (l₂ := ds₂)
  calc
    duplicators (ds₁ ++ a :: ds₂)
      ~ₚ duplicators (a :: ds₁ ++ ds₂) := bisim_parList_perm (hperm.map duplicator)
    _ = (duplicator a).par (duplicators (ds₁ ++ ds₂)) := rfl
    _ ~ₚ ((duplicator a).par (duplicator a)).par (duplicators (ds₁ ++ ds₂)) :=
      bisim_congr_par_left _ (bisim_duplicator_par_duplicator a).symm
    _ ~ₚ (duplicator a).par ((duplicator a).par (duplicators (ds₁ ++ ds₂))) :=
      bisim_par_assoc _ _ _
    _ = (duplicator a).par (duplicators (a :: ds₁ ++ ds₂)) := rfl
    _ ~ₚ (duplicator a).par (duplicators (ds₁ ++ a :: ds₂)) :=
      bisim_congr_par_right _ (bisim_parList_perm (hperm.symm.map duplicator))

theorem bisim_duplosers_split (ds : List Chan) :
    (duplosers ds : Proc Chan Val) ~ₚ (losers ds).par (duplicators ds) := by
  induction ds with
  | nil => exact (bisim_par_nil .nil).symm
  | cons d ds ih =>
    calc
      duplosers (d :: ds) = ((loser d).par (duplicator d)).par (duplosers ds) := rfl
      _ ~ₚ ((loser d).par (duplicator d)).par ((losers ds).par (duplicators ds)) :=
        bisim_congr_par_right _ ih
      _ ~ₚ (loser d).par ((duplicator d).par ((losers ds).par (duplicators ds))) :=
        bisim_par_assoc _ _ _
      _ ~ₚ (loser d).par (((duplicator d).par (losers ds)).par (duplicators ds)) :=
        bisim_congr_par_right _ (bisim_par_assoc _ _ _).symm
      _ ~ₚ (loser d).par (((losers ds).par (duplicator d)).par (duplicators ds)) :=
        bisim_congr_par_right _ (bisim_congr_par_left _ (bisim_par_comm _ _))
      _ ~ₚ (loser d).par ((losers ds).par ((duplicator d).par (duplicators ds))) :=
        bisim_congr_par_right _ (bisim_par_assoc _ _ _)
      _ ~ₚ ((loser d).par (losers ds)).par ((duplicator d).par (duplicators ds)) :=
        (bisim_par_assoc _ _ _).symm
      _ = (losers (d :: ds)).par (duplicators (d :: ds)) := rfl

theorem bisim_losers_append (rs₁ rs₂ : List Chan) :
    (losers (rs₁ ++ rs₂) : Proc Chan Val) ~ₚ (losers rs₁).par (losers rs₂) := by
  rw [losers, List.map_append]
  exact bisim_parList_append _ _

/-- Splitting one distributor in the presence of background losers `rs`, link duplosers `ds`,
and arbitrary parallel context `rest`. -/
theorem weakBisim_losers_dups_split (rs ds : List Chan) (a : Chan) (bs : List Chan)
    (ha : a ∈ ds) (hbs : bs ≠ []) (hsub : ∀ b ∈ bs, b ∈ rs ++ ds) (rest : Proc Chan Val) :
    (losers rs).par ((duplosers ds).par (rest.par (distributor a bs)))
      ≈ₚ
    (losers rs).par ((duplosers ds).par (rest.par (bridges a bs))) := by
  have factor (x : Proc Chan Val) :
      (losers rs).par ((duplosers ds).par (rest.par x))
        ~ₚ
      (((losers (rs ++ ds)).par (duplicators ds)).par rest).par
        ((duplicator a).par ((losers bs).par x)) := by
    have h1 : (losers rs).par (duplosers ds : Proc Chan Val) ~ₚ
        ((losers (rs ++ ds)).par (losers bs : Proc Chan Val)).par
          ((duplicator a : Proc Chan Val).par (duplicators ds : Proc Chan Val)) := by
      calc
        (losers rs).par (duplosers ds)
          ~ₚ (losers rs).par ((losers ds).par (duplicators ds)) :=
            bisim_congr_par_right _ (bisim_duplosers_split ds)
        _ ~ₚ ((losers rs).par (losers ds)).par (duplicators ds) :=
            (bisim_par_assoc _ _ _).symm
        _ ~ₚ (losers (rs ++ ds)).par (duplicators ds) :=
            bisim_congr_par_left _ (bisim_losers_append rs ds).symm
        _ ~ₚ ((losers bs).par (losers (rs ++ ds))).par ((duplicator a).par (duplicators ds)) :=
            bisim_congr_par (bisim_losers_subset hsub) (bisim_duplicator_mem_duplicators ha)
        _ ~ₚ ((losers (rs ++ ds)).par (losers bs)).par ((duplicator a).par (duplicators ds)) :=
            bisim_congr_par_left _ (bisim_par_comm _ _)
    have h2 : ((losers (rs ++ ds) : Proc Chan Val).par (losers bs)).par
          ((duplicator a).par (duplicators ds)) ~ₚ
        ((losers (rs ++ ds) : Proc Chan Val).par (duplicators ds)).par
          ((duplicator a).par (losers bs)) := by
      calc
        ((losers (rs ++ ds) : Proc Chan Val).par (losers bs)).par
            ((duplicator a).par (duplicators ds))
          ~ₚ (losers (rs ++ ds)).par ((losers bs).par ((duplicator a).par (duplicators ds))) :=
            bisim_par_assoc _ _ _
        _ ~ₚ (losers (rs ++ ds)).par (((losers bs).par (duplicator a)).par (duplicators ds)) :=
            bisim_congr_par_right _ (bisim_par_assoc _ _ _).symm
        _ ~ₚ (losers (rs ++ ds)).par (((duplicator a).par (losers bs)).par (duplicators ds)) :=
            bisim_congr_par_right _ (bisim_congr_par_left _ (bisim_par_comm _ _))
        _ ~ₚ (losers (rs ++ ds)).par ((duplicators ds).par ((duplicator a).par (losers bs))) :=
            bisim_congr_par_right _ (bisim_par_comm _ _)
        _ ~ₚ ((losers (rs ++ ds)).par (duplicators ds)).par ((duplicator a).par (losers bs)) :=
            (bisim_par_assoc _ _ _).symm
    calc
      (losers rs).par ((duplosers ds).par (rest.par x))
        ~ₚ ((losers rs).par (duplosers ds)).par (rest.par x) :=
          (bisim_par_assoc _ _ _).symm
      _ ~ₚ (((losers (rs ++ ds)).par (duplicators ds)).par
            ((duplicator a).par (losers bs))).par (rest.par x) :=
          bisim_congr_par_left _ (h1.trans h2)
      _ ~ₚ ((losers (rs ++ ds)).par (duplicators ds)).par
            (((duplicator a).par (losers bs)).par (rest.par x)) :=
          bisim_par_assoc _ _ _
      _ ~ₚ ((losers (rs ++ ds)).par (duplicators ds)).par
            (rest.par ((duplicator a).par ((losers bs).par x))) := by
          refine bisim_congr_par_right _ ?_
          calc
            ((duplicator a).par (losers bs)).par (rest.par x)
              ~ₚ (rest.par x).par ((duplicator a).par (losers bs)) := bisim_par_comm _ _
            _ ~ₚ rest.par (x.par ((duplicator a).par (losers bs))) := bisim_par_assoc _ _ _
            _ ~ₚ rest.par (((duplicator a).par (losers bs)).par x) :=
              bisim_congr_par_right _ (bisim_par_comm _ _)
            _ ~ₚ rest.par ((duplicator a).par ((losers bs).par x)) :=
              bisim_congr_par_right _ (bisim_par_assoc _ _ _)
      _ ~ₚ (((losers (rs ++ ds)).par (duplicators ds)).par rest).par
            ((duplicator a).par ((losers bs).par x)) :=
          (bisim_par_assoc _ _ _).symm
  calc
    (losers rs).par ((duplosers ds).par (rest.par (distributor a bs)))
      ~ₚ (((losers (rs ++ ds)).par (duplicators ds)).par rest).par
          ((duplicator a).par ((losers bs).par (distributor a bs))) :=
        factor (distributor a bs)
    _ ≈ₚ (((losers (rs ++ ds)).par (duplicators ds)).par rest).par
          ((duplicator a).par ((losers bs).par (bridges a bs))) :=
        weakBisim_congr_par_right _ (distributor_splitting a bs hbs)
    _ ~ₚ (losers rs).par ((duplosers ds).par (rest.par (bridges a bs))) :=
        (factor (bridges a bs)).symm

/-- Splitting a list of distributors `(a, bs)` in the presence of losers `rs` and duplosers `ds`.
-/
theorem weakBisim_losers_dups_split_list (rs ds : List Chan) (rules : List (Chan × List Chan))
    (hrules : ∀ rule ∈ rules, rule.1 ∈ ds ∧ rule.2 ≠ [] ∧ ∀ b ∈ rule.2, b ∈ rs ++ ds)
    (rest : Proc Chan Val) :
    (losers rs).par
        ((duplosers ds).par (rest.par (parList (rules.map fun r => distributor r.1 r.2))))
      ≈ₚ
    (losers rs).par
        ((duplosers ds).par (rest.par (parList (rules.map fun r => bridges r.1 r.2)))) := by
  induction rules generalizing rest with
  | nil => exact weakBisim_refl _
  | cons rule rules ih =>
    obtain ⟨ha, hbs, hsub⟩ := hrules rule List.mem_cons_self
    have hrest : ∀ r ∈ rules, r.1 ∈ ds ∧ r.2 ≠ [] ∧ ∀ b ∈ r.2, b ∈ rs ++ ds :=
      fun r hr => hrules r (List.mem_cons_of_mem rule hr)
    let d : Proc Chan Val := distributor rule.1 rule.2
    let b : Proc Chan Val := bridges rule.1 rule.2
    let restD : Proc Chan Val := parList (rules.map fun r => distributor r.1 r.2)
    let restB : Proc Chan Val := parList (rules.map fun r => bridges r.1 r.2)
    have hstep1 :
        (losers rs).par ((duplosers ds).par (rest.par (d.par restD)))
          ≈ₚ
        (losers rs).par ((duplosers ds).par (rest.par (b.par restD))) := by
      have wrap (x : Proc Chan Val) :
          (losers rs).par ((duplosers ds).par (rest.par (x.par restD)))
            ~ₚ
          (losers rs).par ((duplosers ds).par ((rest.par restD).par x)) := by
        refine bisim_congr_par_right _ (bisim_congr_par_right _ ?_)
        calc
          rest.par (x.par restD)
            ~ₚ rest.par (restD.par x) := bisim_congr_par_right _ (bisim_par_comm _ _)
          _ ~ₚ (rest.par restD).par x := (bisim_par_assoc _ _ _).symm
      calc
        (losers rs).par ((duplosers ds).par (rest.par (d.par restD)))
          ~ₚ (losers rs).par ((duplosers ds).par ((rest.par restD).par d)) := wrap d
        _ ≈ₚ (losers rs).par ((duplosers ds).par ((rest.par restD).par b)) :=
            weakBisim_losers_dups_split rs ds rule.1 rule.2 ha hbs hsub (rest.par restD)
        _ ~ₚ (losers rs).par ((duplosers ds).par (rest.par (b.par restD))) := (wrap b).symm
    have hstep2 :
        (losers rs).par ((duplosers ds).par (rest.par (b.par restD)))
          ≈ₚ
        (losers rs).par ((duplosers ds).par (rest.par (b.par restB))) := by
      have wrap (x : Proc Chan Val) :
          (losers rs).par ((duplosers ds).par (rest.par (b.par x)))
            ~ₚ
          (losers rs).par ((duplosers ds).par ((rest.par b).par x)) :=
        bisim_congr_par_right _ (bisim_congr_par_right _ (bisim_par_assoc _ _ _).symm)
      calc
        (losers rs).par ((duplosers ds).par (rest.par (b.par restD)))
          ~ₚ (losers rs).par ((duplosers ds).par ((rest.par b).par restD)) := wrap restD
        _ ≈ₚ (losers rs).par ((duplosers ds).par ((rest.par b).par restB)) :=
            ih hrest (rest.par b)
        _ ~ₚ (losers rs).par ((duplosers ds).par (rest.par (b.par restB))) := (wrap restB).symm
    exact hstep1.trans hstep2

/-- **Step 1 of the broadcast correctness proof** (`arXiv:2208.11241`, Section 4 and
Figure 3): splitting the relay distributors of `multicastBroadcast` into bridges produces
`multicastAfterSplit`, weakly bisimilar up to loss on `[r 0, r 1, r 2, r 3]`. -/
theorem multicast_step1_distributor_split (s r : Fin 4 → Chan)
    (l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Chan)
    (hl_fresh : ∀ c ∈ [l₀₁, l₀₂, l₁₃, l₂₃, l₃₀], c ∉ [r 0, r 1, r 2, r 3]) :
    WeakBisimUpToLoss [r 0, r 1, r 2, r 3]
      (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀ : Proc Chan Val)
      (multicastAfterSplit s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) := by
  let rs : List Chan := [r 0, r 1, r 2, r 3]
  let ds : List Chan := [l₀₁, l₀₂, l₁₃, l₂₃, l₃₀]
  let rules : List (Chan × List Chan) :=
    [(l₀₁, [r 1, l₁₃]), (l₀₂, [r 2, l₂₃]), (l₁₃, [r 3, l₃₀]),
      (l₂₃, [r 3, l₃₀]), (l₃₀, [r 0, l₀₁, l₀₂])]
  have hfresh : ∀ c ∈ ds, ¬ FreeIn c (losers rs : Proc Chan Val) :=
    fun c hc => not_freeIn_losers_of_not_mem (hl_fresh c hc)
  have hrules : ∀ rule ∈ rules, rule.1 ∈ ds ∧ rule.2 ≠ [] ∧ ∀ b ∈ rule.2, b ∈ rs ++ ds := by
    intro rule hr
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp [ds], by simp, ?_⟩ <;>
      · intro b hb
        simp only [rs, ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        tauto
  have hinner := weakBisim_losers_dups_split_list (Val := Val) rs ds rules hrules
    (multicastInbound s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀)
  have hres := weakBisim_congr_resList ds hinner
  have hL : (losers rs : Proc Chan Val).par (multicastBroadcast s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) ~ₚ
      resList ds ((losers rs).par ((duplosers ds).par
        ((multicastInbound s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀).par
          (parList (rules.map fun rl => distributor rl.1 rl.2))))) :=
    (bisim_resList_par_fresh_left ds hfresh).symm
  have hR : resList ds ((losers rs : Proc Chan Val).par ((duplosers ds).par
        ((multicastInbound s l₀₁ l₀₂ l₁₃ l₂₃ l₃₀).par
          (parList (rules.map fun rl => bridges rl.1 rl.2))))) ~ₚ
      (losers rs).par (multicastAfterSplit s r l₀₁ l₀₂ l₁₃ l₂₃ l₃₀) :=
    bisim_resList_par_fresh_left ds hfresh
  exact (weakBisim_of_strong hL).trans (hres.trans (weakBisim_of_strong hR))

end Step1Proof

end Papers.arxiv_2208_11241
