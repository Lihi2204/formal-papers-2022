module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.Algorithm
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Running Time Analysis of Algorithm 1, Theorem 2, and Hall's Theorem

This module formalizes Section 2.5 (Lemma 2, Proposition 4 upper bound, and Theorem 2) and the
algorithmic proof of Hall's theorem (Theorem 1) from Sylvain Guillemot, *"Alternative
polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`, `main.tex:55-56,111-114,
208-238`).

## Main definitions

* `Papers.«arxiv-2211.00711».ArrayAlgoState`, `Papers.«arxiv-2211.00711».scanCandTimed`,
  `Papers.«arxiv-2211.00711».arrayStepTimed`, `Papers.«arxiv-2211.00711».arrayLoopTimed`, and
  `Papers.«arxiv-2211.00711».computeAssignmentTimed`: `Cslib.Algorithms.Lean.TimeM ℕ`
  implementation of Algorithm 1 using an adjacency matrix and length-`n` arrays (`main.tex:238`).

## Main results

* `Papers.«arxiv-2211.00711».lem2` (`\label{lem2}`, `main.tex:219-220`): `|S_v| ≤ 2n` for every
  vertex `v ∈ V'`.
* `Papers.«arxiv-2211.00711».prop4_upper` (`\label{prop4}`, `main.tex:230-233`): Algorithm 1
  terminates within `2n²` iterations (`|S| ≤ 2n² + 1`).
* `Papers.«arxiv-2211.00711».thm2` (`\label{thm2}`, `main.tex:111-112`): computes an assignment
  for `(G', v₀)` in `O(n³)` time (`≤ 7n³` operations in `TimeM ℕ`).
* `Papers.«arxiv-2211.00711».thm1` (`\label{thm1}`, `main.tex:55-56`): alternative algorithmic
  proof of Hall's theorem combining Theorem 2 and Proposition 2.
* `Papers.«arxiv-2211.00711».player1Winning_iff_exists_matching` (`main.tex:62`): Player 1 has a
  winning strategy in `𝒢(G', v₀)` iff `G` has a matching covering `V₁`.
-/

public section

namespace Papers.arxiv_2211_00711

open Cslib.Algorithms.Lean

section RunningTime

/-- Helper: whenever `2 ≤ st.revP.length`, both `v₀` and `v₁` lie in `st.revP`. -/
private theorem v₀_v₁_mem_revP {V : Type*} [DecidableEq V] {G : SimpleGraph V} {V₁ : Set V}
    {st : AlgoState (AugVertex V)} (h : AlgoInv G V₁ st)
    (hlen : 2 ≤ st.revP.length) {v : AugVertex V} (hv : v = .v₀ ∨ v = .v₁) :
    v ∈ st.revP := by
  have hne : st.revP ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  have hlast := h.end_v₀ hne
  rcases hv with rfl | rfl
  · exact List.mem_of_getLast? hlast
  · have hrev_ch : st.revP.reverse.IsChain (augGraph G V₁).Adj :=
      isChain_reverse_of_symm (fun _ _ hadj ↦ hadj.symm) h.chain
    have hrev_head : st.revP.reverse.head? = some .v₀ := by
      rw [List.head?_reverse]; exact hlast
    cases hr : st.revP.reverse with
    | nil =>
      have : st.revP.reverse.length = st.revP.length := List.length_reverse
      rw [hr] at this; simp at this; omega
    | cons a l =>
      cases l with
      | nil =>
        have : st.revP.reverse.length = st.revP.length := List.length_reverse
        rw [hr] at this; simp at this; omega
      | cons b l' =>
        rw [hr] at hrev_head hrev_ch
        cases Option.some.inj hrev_head
        have hb : b = .v₁ := augGraph_adj_v₀_iff.mp (List.isChain_cons_cons.mp hrev_ch).1
        subst hb
        exact List.mem_reverse.mp (by simp [hr])

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {V₁ V₂ : Set V}
variable [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]

/-- Helper: `R` grows monotonically along `algoTrace`. -/
private theorem algoTrace_R_mono (rule : ChoiceRule (AugVertex V)) {s t : ℕ} (hst : s ≤ t) :
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).R ⊆
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule t).R := by
  induction hst with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    refine Finset.Subset.trans ih ?_
    rw [Nat.succ_eq_add_one, algoTrace_succ]
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule m) with
      ⟨_, hstep⟩ | ⟨_, _, _, _, _, hstep⟩ | ⟨_, _, _, _, _, ⟨_, hstep⟩ | ⟨_, _, hstep⟩⟩
    · rw [hstep]
    · rw [hstep]
    · rw [hstep]; exact Finset.subset_insert _ _
    · rw [hstep]; exact Finset.subset_insert _ _

/-- Helper: once `revP.length < 2`, all subsequent steps stay halted. -/
private theorem algoTrace_halted_mono (rule : ChoiceRule (AugVertex V)) {s t : ℕ} (hst : s ≤ t)
    (hdone : (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP.length < 2) :
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule t).revP.length < 2 := by
  induction hst with
  | refl => exact hdone
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one, algoTrace_succ]
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule m) with
      ⟨_, hstep⟩ | ⟨_, _, _, hP, _, _⟩ | ⟨_, _, _, hP, _, _⟩
    · rw [hstep]; exact ih
    · rw [hP] at ih; simp at ih
    · rw [hP] at ih; simp at ih

/-- Helper: `insSingle z` implies `z ∉ R^s` and `z ∈ R^{s+1}`. -/
private theorem insSingle_fresh (rule : ChoiceRule (AugVertex V)) {s : ℕ} {z : AugVertex V}
    (he : transEvent (augGraph G V₁) .v₀ .v₁ rule s = .insSingle z) :
    z ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).R ∧
    z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).R := by
  have hinv := algoInv_trace (G := G) (V₁ := V₁) rule s
  have hvalid_pt := validTuple_iff_pointwise.mp hinv.valid
  rw [transEvent_eq] at he
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
    ⟨_, hstep⟩ | ⟨_, _, _, _, _, hstep⟩ | ⟨vk, _, _, _, hZ, ⟨hτ, hstep⟩ | ⟨w, _, hstep⟩⟩
  · rw [hstep] at he; cases he
  · rw [hstep] at he; cases he
  · rw [hstep] at he
    dsimp only at he
    have hz_eq : rule.choose (candSet (augGraph G V₁)
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) vk) hZ = z := StepEvent.insSingle.inj he
    have hzZ : z ∈ candSet (augGraph G V₁) (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) vk := by
      rw [← hz_eq]; exact rule.choose_mem _ hZ
    obtain ⟨hzP, _, hzσ⟩ := mem_candSet.mp hzZ
    have hτz : (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).τ z = none := hz_eq ▸ hτ
    refine ⟨?_, ?_⟩
    · intro hzR
      have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q :=
        AlgoState.mem_Q.mpr ⟨hzR, hzP⟩
      obtain ⟨y, _, hm | hm⟩ := hvalid_pt.2 z hzQ
      · exact Option.some_ne_none _ ((isAlgoMatch_iff.mp hm).2.1.symm.trans hzσ)
      · exact Option.some_ne_none _ ((isAlgoMatch_iff.mp hm).2.2.2.2.symm.trans hτz)
    · rw [algoTrace_succ, hstep, hz_eq]; exact Finset.mem_insert_self _ _
  · rw [hstep] at he; cases he

/-- Helper: `insSingle z` can occur at most once for any given vertex `z`. -/
private theorem insSingle_unique (rule : ChoiceRule (AugVertex V)) {s₁ s₂ : ℕ} {z : AugVertex V}
    (h₁ : transEvent (augGraph G V₁) .v₀ .v₁ rule s₁ = .insSingle z)
    (h₂ : transEvent (augGraph G V₁) .v₀ .v₁ rule s₂ = .insSingle z) : s₁ = s₂ := by
  have f₁ := insSingle_fresh (G := G) (V₁ := V₁) rule h₁
  have f₂ := insSingle_fresh (G := G) (V₁ := V₁) rule h₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact f₂.1 (algoTrace_R_mono (G := G) (V₁ := V₁) rule hlt f₁.2)
  · exact f₁.1 (algoTrace_R_mono (G := G) (V₁ := V₁) rule hgt f₂.2)

/-- Helper: effect of one transition on `revP.length`. -/
private theorem revP_length_step (rule : ChoiceRule (AugVertex V)) (s : ℕ) :
    let L₀ := (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP.length
    let L₁ := (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).revP.length
    match transEvent (augGraph G V₁) .v₀ .v₁ rule s with
    | .halted => L₁ = L₀
    | .del _ _ => L₀ ≥ 2 ∧ L₁ + 2 = L₀
    | .insSingle _ => L₁ = L₀ + 1
    | .insPair _ _ => L₁ = L₀ + 2 := by
  dsimp only
  rw [transEvent_eq, algoTrace_succ]
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
    ⟨_, hstep⟩ | ⟨_, _, _, hP, _, hstep⟩ | ⟨_, _, _, hP, _, ⟨_, hstep⟩ | ⟨_, _, hstep⟩⟩
  · rw [hstep]
  · rw [hstep]; simp [hP]
  · rw [hstep]; simp [hP]
  · rw [hstep]; simp [hP]

/-- Helper: if `revP.length % 2` differs between `s₁` and `s₂` (`s₁ ≤ s₂`), some step `t` with
`s₁ ≤ t < s₂` executes `insSingle z`. -/
private theorem exists_insSingle_of_parity_ne (rule : ChoiceRule (AugVertex V)) {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂)
    (hpar : (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).revP.length % 2 ≠
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂).revP.length % 2) :
    ∃ t, s₁ ≤ t ∧ t < s₂ ∧ ∃ z, transEvent (augGraph G V₁) .v₀ .v₁ rule t = .insSingle z := by
  induction hle with
  | refl => exact False.elim (hpar rfl)
  | @step m hsm ih =>
    by_cases hpar' : (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).revP.length % 2 =
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).revP.length % 2
    · have hchg := revP_length_step (G := G) (V₁ := V₁) rule m
      have hsucc : Nat.succ m = m + 1 := rfl
      rw [hsucc] at hpar
      cases he : transEvent (augGraph G V₁) .v₀ .v₁ rule m with
      | halted => rw [he] at hchg; omega
      | del x y => rw [he] at hchg; omega
      | insPair z w => rw [he] at hchg; omega
      | insSingle z => exact ⟨m, hsm, Nat.lt_succ_self m, z, he⟩
    · obtain ⟨t, ht₁, ht₂, z, hz⟩ := ih hpar'
      exact ⟨t, ht₁, Nat.lt_succ_of_lt ht₂, z, hz⟩

/-- Helper: in any bipartite graph `G' = (A, B)`, along any path ending at `v₀ ∈ A`, the head
vertex belongs to `A` iff the path has odd list length. -/
private theorem head_mem_side_iff_of_chain {V' : Type*} {G' : SimpleGraph V'} {A B : Set V'}
    (hBip : G'.IsBipartiteWith A B) {l : List V'} {v₀ : V'} (hv₀ : v₀ ∈ A)
    (hch : l.IsChain G'.Adj) (hlast : l.getLast? = some v₀) :
    ∀ x, l.head? = some x → (x ∈ A ↔ l.length % 2 = 1) := by
  induction l with
  | nil => simp at hlast
  | cons a rest ih =>
    intro x hx
    cases Option.some.inj hx
    cases rest with
    | nil =>
      have ha : a = v₀ := Option.some.inj (by simpa using hlast)
      subst ha; simp [hv₀]
    | cons b tl =>
      have hlast' : (b :: tl).getLast? = some v₀ := by
        simpa [List.getLast?_cons_of_ne_nil] using hlast
      have hch' := List.isChain_cons_cons.mp hch
      have ihb := ih hch'.2 hlast' b rfl
      have hstep : a ∈ A ↔ b ∉ A := by
        constructor
        · intro ha hb
          exact Set.disjoint_left.mp hBip.disjoint hb (hBip.mem_of_mem_adj ha hch'.1)
        · intro hnb
          rcases hBip.mem_of_adj hch'.1 with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact ha
          · exact False.elim (hnb hb)
      have hlen : (a :: b :: tl).length % 2 = 1 ↔ (b :: tl).length % 2 ≠ 1 := by
        simp only [List.length_cons]; omega
      rw [hstep, ihb, hlen]

/-- Helper: `v₀` and `v₁` are touched at most once in any execution (only on the final step). -/
private theorem touchStepsUpTo_card_le_one_of_v₀_v₁ (rule : ChoiceRule (AugVertex V)) (T : ℕ)
    {v : AugVertex V} (hv : v = .v₀ ∨ v = .v₁) :
    (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card ≤ 1 := by
  have hhalts_after : ∀ s, (transEvent (augGraph G V₁) .v₀ .v₁ rule s).touches v →
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).revP.length < 2 := by
    intro s ht
    have hinv := algoInv_trace (G := G) (V₁ := V₁) rule s
    have hvalid_pt := validTuple_iff_pointwise.mp hinv.valid
    rw [transEvent_eq] at ht
    rw [algoTrace_succ]
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
      ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
        ⟨vk, vkm1, rest, hP, hZ, ⟨hτ, hstep⟩ | ⟨w, hτ, hstep⟩⟩
    · rw [hstep] at ht; exact False.elim ht
    · rw [hstep] at ht ⊢; dsimp only at ht ⊢
      have hnd := hinv.nodup; rw [hP] at hnd
      have hv_not_rest : v ∉ rest := by
        rcases ht with rfl | rfl
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        · exact fun hm ↦ (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem vkm1 hm)
      by_contra hge
      push Not at hge
      have hinv' := algoInv_trace (G := G) (V₁ := V₁) rule (s + 1)
      have hrest_eq : (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).revP = rest := by
        rw [algoTrace_succ, hstep]
      exact hv_not_rest (hrest_eq ▸ v₀_v₁_mem_revP hinv' (hrest_eq ▸ hge) hv)
    · rw [hstep] at ht; dsimp only at ht
      have hvP := v₀_v₁_mem_revP hinv (by rw [hP]; simp) hv
      have hz_notP := (mem_candSet.mp (rule.choose_mem _ hZ)).1
      exact False.elim (hz_notP (ht ▸ hvP))
    · rw [hstep] at ht; dsimp only at ht
      have hvP := v₀_v₁_mem_revP hinv (by rw [hP]; simp) hv
      set z := rule.choose _ hZ
      have hz_notP := (mem_candSet.mp (rule.choose_mem _ hZ)).1
      have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q :=
        AlgoState.mem_Q.mpr ⟨hvalid_pt.1 z (Or.inr (by simp [hτ])), hz_notP⟩
      have hw_notP : w ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP := by
        obtain ⟨y, hyQ, hm | hm⟩ := hvalid_pt.2 z hzQ
        · exact False.elim (Option.some_ne_none _
            ((isAlgoMatch_iff.mp hm).2.1.symm.trans (mem_candSet.mp (rule.choose_mem _ hZ)).2.2))
        · exact (AlgoState.mem_Q.mp
            ((Option.some.inj ((isAlgoMatch_iff.mp hm).2.2.2.2.symm.trans hτ)) ▸ hyQ)).2
      rcases ht with rfl | rfl
      · exact False.elim (hz_notP hvP)
      · exact False.elim (hw_notP hvP)
  refine Finset.card_le_one.mpr ?_
  intro t₁ ht₁ t₂ ht₂
  rw [mem_touchStepsUpTo] at ht₁ ht₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hdone := algoTrace_halted_mono (G := G) (V₁ := V₁) rule hlt (hhalts_after t₁.1 ht₁)
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule t₂.1) with
      ⟨_, hstep⟩ | ⟨_, _, _, hP, _, _⟩ | ⟨_, _, _, hP, _, _⟩
    · rw [transEvent_eq, hstep] at ht₂; exact ht₂
    · rw [hP] at hdone; simp at hdone
    · rw [hP] at hdone; simp at hdone
  · have hdone := algoTrace_halted_mono (G := G) (V₁ := V₁) rule hgt (hhalts_after t₂.1 ht₂)
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule t₁.1) with
      ⟨_, hstep⟩ | ⟨_, _, _, hP, _, _⟩ | ⟨_, _, _, hP, _, _⟩
    · rw [transEvent_eq, hstep] at ht₁; exact ht₁
    · rw [hP] at hdone; simp at hdone
    · rw [hP] at hdone; simp at hdone

/-- Helper: effect of a step not touching `v` on `(v ∈ revP, v ∈ R, σ v, τ v)`. -/
private theorem step_preserves_untouched (rule : ChoiceRule (AugVertex V)) {s : ℕ}
    {v : AugVertex V} (hnt : ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule s).touches v) :
    let st := algoTrace (augGraph G V₁) .v₀ .v₁ rule s
    let st' := algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)
    (v ∈ st'.revP ↔ v ∈ st.revP) ∧ (v ∈ st'.R ↔ v ∈ st.R) ∧
    st'.σ v = st.σ v ∧ st'.τ v = st.τ v := by
  dsimp only
  rw [transEvent_eq] at hnt
  rw [algoTrace_succ]
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
    ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
      ⟨vk, vkm1, rest, hP, hZ, ⟨_, hstep⟩ | ⟨w, _, hstep⟩⟩
  · rw [hstep]; exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩
  · rw [hstep] at hnt ⊢; dsimp only at hnt ⊢
    have hne : v ≠ vkm1 ∧ v ≠ vk := not_or.mp hnt
    simp [hP, hne.1, hne.2]
  · rw [hstep] at hnt ⊢; dsimp only at hnt ⊢
    have hne : v ≠ rule.choose _ hZ := hnt
    simp [hne]
  · rw [hstep] at hnt ⊢; dsimp only at hnt ⊢
    have hne : v ≠ rule.choose _ hZ ∧ v ≠ w := not_or.mp hnt
    simp [hne.1, hne.2]

/-- Helper: if `v` is untouched during `[s₁, s₂)`, its status `(v ∈ revP, v ∈ R, σ v, τ v)` is
unchanged. -/
private theorem interval_preserves_untouched (rule : ChoiceRule (AugVertex V)) {s₁ s₂ : ℕ}
    {v : AugVertex V} (hle : s₁ ≤ s₂)
    (hnt : ∀ t, s₁ ≤ t → t < s₂ → ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule t).touches v) :
    let st₁ := algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁
    let st₂ := algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂
    (v ∈ st₂.revP ↔ v ∈ st₁.revP) ∧ (v ∈ st₂.R ↔ v ∈ st₁.R) ∧
    st₂.σ v = st₁.σ v ∧ st₂.τ v = st₁.τ v := by
  induction hle with
  | refl => exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩
  | @step m hsm ih =>
    have ih' := ih (fun t h1 h2 ↦ hnt t h1 (Nat.lt_succ_of_lt h2))
    have hstep := step_preserves_untouched (G := G) (V₁ := V₁) rule
      (hnt m hsm (Nat.lt_succ_self m))
    exact ⟨hstep.1.trans ih'.1, hstep.2.1.trans ih'.2.1,
      hstep.2.2.1.trans ih'.2.2.1, hstep.2.2.2.trans ih'.2.2.2⟩

/-- Helper: if `{x, y}` is a match in `Q` with `v ∈ {x, y}` at step `s₁` and `v` is untouched
throughout `[s₁, s₂)`, then `{x, y}` remains a match in `Q` at `s₂`. -/
private theorem interval_preserves_match (rule : ChoiceRule (AugVertex V)) {s₁ s₂ : ℕ}
    {v x y : AugVertex V} (hle : s₁ ≤ s₂) (hv : v = x ∨ v = y)
    (hxQ : x ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).Q)
    (hyQ : y ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).Q)
    (hm : IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).σ
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₁).τ x y)
    (hnt : ∀ t, s₁ ≤ t → t < s₂ → ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule t).touches v) :
    x ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂).Q ∧
    y ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂).Q ∧
    IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂).σ
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s₂).τ x y := by
  induction hle with
  | refl => exact ⟨hxQ, hyQ, hm⟩
  | @step m hsm ih =>
    obtain ⟨hxQm, hyQm, hmm⟩ := ih (fun t h1 h2 ↦ hnt t h1 (Nat.lt_succ_of_lt h2))
    have hnt_v := hnt m hsm (Nat.lt_succ_self m)
    have hinv := algoInv_trace (G := G) (V₁ := V₁) rule m
    have hvalid_pt := validTuple_iff_pointwise.mp hinv.valid
    have hx_notP : x ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).revP :=
      (AlgoState.mem_Q.mp hxQm).2
    have hy_notP : y ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).revP :=
      (AlgoState.mem_Q.mp hyQm).2
    have hmm' := isAlgoMatch_iff.mp hmm
    have hnt_xy : ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule m).touches x ∧
        ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule m).touches y := by
      rw [transEvent_eq] at hnt_v ⊢
      rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule m) with
        ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
          ⟨vk, vkm1, rest, hP, hZ, ⟨hτ, hstep⟩ | ⟨w, hτ, hstep⟩⟩
      · rw [hstep]; exact ⟨id, id⟩
      · rw [hstep]; dsimp only
        refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
        · rcases ht with rfl | rfl <;> exact hx_notP (by simp [hP])
        · rcases ht with rfl | rfl <;> exact hy_notP (by simp [hP])
      · rw [hstep]; dsimp only
        have he_s : transEvent (augGraph G V₁) .v₀ .v₁ rule m =
            .insSingle (rule.choose _ hZ) := by rw [transEvent_eq, hstep]
        have hz_notR := (insSingle_fresh (G := G) (V₁ := V₁) rule he_s).1
        exact ⟨fun ht ↦ hz_notR (ht ▸ (AlgoState.mem_Q.mp hxQm).1),
          fun ht ↦ hz_notR (ht ▸ (AlgoState.mem_Q.mp hyQm).1)⟩
      · rw [hstep] at hnt_v ⊢; dsimp only at hnt_v ⊢
        set z := rule.choose _ hZ
        obtain ⟨hz_notP, _, hz_σ⟩ := mem_candSet.mp (rule.choose_mem _ hZ)
        have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).Q :=
          AlgoState.mem_Q.mpr ⟨hvalid_pt.1 z (Or.inr (by simp [hτ])), hz_notP⟩
        have hzw_match : IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).σ
            (algoTrace (augGraph G V₁) .v₀ .v₁ rule m).τ w z := by
          obtain ⟨a, _, hma | hma⟩ := hvalid_pt.2 z hzQ
          · exact False.elim (Option.some_ne_none _ ((isAlgoMatch_iff.mp hma).2.1.symm.trans hz_σ))
          · exact (Option.some.inj ((isAlgoMatch_iff.mp hma).2.2.2.2.symm.trans hτ)) ▸ hma
        have hzw' := isAlgoMatch_iff.mp hzw_match
        have htouch_both : ((x = z ∨ x = w) ∨ (y = z ∨ y = w)) → (z = y ∧ w = x) := by
          rintro ((rfl | rfl) | (rfl | rfl))
          · exact False.elim (Option.some_ne_none _ (hmm'.2.1.symm.trans hz_σ))
          · exact ⟨Option.some.inj (hzw'.2.1.symm.trans hmm'.2.1), rfl⟩
          · exact ⟨rfl, Option.some.inj (hτ.symm.trans hmm'.2.2.2.2)⟩
          · exact False.elim (Option.some_ne_none _ (hzw'.2.1.symm.trans hmm'.2.2.2.1))
        refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
        · have ⟨hzy, hwx⟩ := htouch_both (Or.inl ht)
          apply hnt_v
          rcases hv with rfl | rfl
          · exact Or.inr hwx.symm
          · exact Or.inl hzy.symm
        · have ⟨hzy, hwx⟩ := htouch_both (Or.inr ht)
          apply hnt_v
          rcases hv with rfl | rfl
          · exact Or.inr hwx.symm
          · exact Or.inl hzy.symm
    have hpx := step_preserves_untouched (G := G) (V₁ := V₁) rule hnt_xy.1
    have hpy := step_preserves_untouched (G := G) (V₁ := V₁) rule hnt_xy.2
    refine ⟨AlgoState.mem_Q.mpr ⟨hpx.2.1.mpr (AlgoState.mem_Q.mp hxQm).1,
        fun hmP ↦ hx_notP (hpx.1.mp hmP)⟩,
      AlgoState.mem_Q.mpr ⟨hpy.2.1.mpr (AlgoState.mem_Q.mp hyQm).1,
        fun hmP ↦ hy_notP (hpy.1.mp hmP)⟩,
      isAlgoMatch_iff.mpr ⟨hmm'.1, hpx.2.2.1.trans hmm'.2.1, hpx.2.2.2.trans hmm'.2.2.1,
        hpy.2.2.1.trans hmm'.2.2.2.1, hpy.2.2.2.trans hmm'.2.2.2.2⟩⟩

/-- Helper: touching `v` when `v ∈ revP` must be a deletion `del x y` placing `{x, y}` into `Q`. -/
private theorem touch_when_in_revP (rule : ChoiceRule (AugVertex V)) {s : ℕ} {v : AugVertex V}
    (hvP : v ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP)
    (ht : (transEvent (augGraph G V₁) .v₀ .v₁ rule s).touches v) :
    ∃ x y, transEvent (augGraph G V₁) .v₀ .v₁ rule s = .del x y ∧
      (v = x ∨ v = y) ∧
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP.head? = some y ∧
      x ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).Q ∧
      y ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).Q ∧
      IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).σ
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).τ x y := by
  have hinv := algoInv_trace (G := G) (V₁ := V₁) rule s
  have hvalid_pt := validTuple_iff_pointwise.mp hinv.valid
  rw [transEvent_eq] at ht ⊢
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
    ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
      ⟨vk, vkm1, rest, hP, hZ, ⟨_, hstep⟩ | ⟨w, hτ, hstep⟩⟩
  · rw [hstep] at ht; exact False.elim ht
  · rw [hstep] at ht ⊢; dsimp only at ht ⊢
    have hnd := hinv.nodup; rw [hP] at hnd
    have hne : vk ≠ vkm1 := fun heq ↦ (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hvk_not_rest : vk ∉ rest := fun hm ↦ (List.nodup_cons.mp hnd).1 (by simp [hm])
    have hvkm1_not_rest : vkm1 ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hstep_eq : algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1) =
        (algoStepWithEvent (augGraph G V₁) rule
          (algoTrace (augGraph G V₁) .v₀ .v₁ rule s)).1 := algoTrace_succ _ _ _ _
    rw [hstep] at hstep_eq
    refine ⟨vkm1, vk, rfl, ht, by simp [hP], ?_, ?_, ?_⟩
    · rw [hstep_eq]; exact AlgoState.mem_Q.mpr ⟨hinv.subR vkm1 (by simp [hP]), hvkm1_not_rest⟩
    · rw [hstep_eq]; exact AlgoState.mem_Q.mpr ⟨hinv.subR vk (by simp [hP]), hvk_not_rest⟩
    · rw [hstep_eq]
      exact isAlgoMatch_iff.mpr ⟨hne.symm, by simp [hne.symm], by simp, by simp, by simp [hne]⟩
  · rw [hstep] at ht; dsimp only at ht
    have hz_notP := (mem_candSet.mp (rule.choose_mem _ hZ)).1
    exact False.elim (hz_notP (ht ▸ hvP))
  · rw [hstep] at ht; dsimp only at ht
    set z := rule.choose _ hZ
    obtain ⟨hz_notP, _, hz_σ⟩ := mem_candSet.mp (rule.choose_mem _ hZ)
    have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q :=
      AlgoState.mem_Q.mpr ⟨hvalid_pt.1 z (Or.inr (by simp [hτ])), hz_notP⟩
    have hw_notP : w ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP := by
      obtain ⟨y, hyQ, hm | hm⟩ := hvalid_pt.2 z hzQ
      · exact False.elim (Option.some_ne_none _ ((isAlgoMatch_iff.mp hm).2.1.symm.trans hz_σ))
      · exact (AlgoState.mem_Q.mp
          ((Option.some.inj ((isAlgoMatch_iff.mp hm).2.2.2.2.symm.trans hτ)) ▸ hyQ)).2
    rcases ht with rfl | rfl
    · exact False.elim (hz_notP hvP)
    · exact False.elim (hw_notP hvP)

/-- Helper: touching `v` when `{x, y}` is a match in `Q` with `v ∈ {x, y}` must be `insPair y x`,
putting `v` into `revP` and making `y` adjacent to the head of `revP` before the step. -/
private theorem touch_when_in_match (rule : ChoiceRule (AugVertex V)) {s : ℕ}
    {v x y : AugVertex V} (hv : v = x ∨ v = y)
    (hxQ : x ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q)
    (hyQ : y ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q)
    (hm : IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).σ
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).τ x y)
    (ht : (transEvent (augGraph G V₁) .v₀ .v₁ rule s).touches v) :
    transEvent (augGraph G V₁) .v₀ .v₁ rule s = .insPair y x ∧
    v ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).revP ∧
    ∃ head, (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP.head? = some head ∧
      (augGraph G V₁).Adj y head := by
  have hinv := algoInv_trace (G := G) (V₁ := V₁) rule s
  have hvalid_pt := validTuple_iff_pointwise.mp hinv.valid
  have hm' := isAlgoMatch_iff.mp hm
  have hv_notP : v ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP := by
    rcases hv with rfl | rfl
    · exact (AlgoState.mem_Q.mp hxQ).2
    · exact (AlgoState.mem_Q.mp hyQ).2
  have hvR : v ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).R := by
    rcases hv with rfl | rfl
    · exact (AlgoState.mem_Q.mp hxQ).1
    · exact (AlgoState.mem_Q.mp hyQ).1
  rw [transEvent_eq] at ht ⊢
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) with
    ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
      ⟨vk, vkm1, rest, hP, hZ, ⟨_, hstep⟩ | ⟨w, hτ, hstep⟩⟩
  · rw [hstep] at ht; exact False.elim ht
  · rw [hstep] at ht; dsimp only at ht
    rcases ht with rfl | rfl <;> exact False.elim (hv_notP (by simp [hP]))
  · rw [hstep] at ht; dsimp only at ht
    have he_s : transEvent (augGraph G V₁) .v₀ .v₁ rule s =
        .insSingle (rule.choose _ hZ) := by rw [transEvent_eq, hstep]
    exact False.elim ((insSingle_fresh (G := G) (V₁ := V₁) rule he_s).1 (ht ▸ hvR))
  · rw [hstep] at ht ⊢; dsimp only at ht ⊢
    set z := rule.choose _ hZ
    obtain ⟨hz_notP, hz_adj, hz_σ⟩ := mem_candSet.mp (rule.choose_mem _ hZ)
    have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).Q :=
      AlgoState.mem_Q.mpr ⟨hvalid_pt.1 z (Or.inr (by simp [hτ])), hz_notP⟩
    have hzw_m : IsAlgoMatch (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).σ
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).τ w z := by
      obtain ⟨a, _, hma | hma⟩ := hvalid_pt.2 z hzQ
      · exact False.elim (Option.some_ne_none _ ((isAlgoMatch_iff.mp hma).2.1.symm.trans hz_σ))
      · exact (Option.some.inj ((isAlgoMatch_iff.mp hma).2.2.2.2.symm.trans hτ)) ▸ hma
    have hzw' := isAlgoMatch_iff.mp hzw_m
    have hpair : z = y ∧ w = x := by
      rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
      · exact False.elim (Option.some_ne_none _ (hm'.2.1.symm.trans hz_σ))
      · exact ⟨Option.some.inj (hzw'.2.1.symm.trans hm'.2.1), rfl⟩
      · exact ⟨rfl, Option.some.inj (hτ.symm.trans hm'.2.2.2.2)⟩
      · exact False.elim (Option.some_ne_none _ (hzw'.2.1.symm.trans hm'.2.2.2.1))
    obtain ⟨hzy, hwx⟩ := hpair
    have hstep_revP : (algoTrace (augGraph G V₁) .v₀ .v₁ rule (s + 1)).revP =
        w :: z :: (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP := by
      rw [algoTrace_succ, hstep]
    refine ⟨by rw [hzy, hwx], ?_, vk, by simp [hP], hzy ▸ hz_adj⟩
    rw [hstep_revP, hzy, hwx]
    rcases hv with rfl | rfl <;> simp

/-- **Lemma 2** (`\label{lem2}`, `main.tex:219-220`): on a bipartite graph `G`, for every
vertex `v ∈ V'` and every finite horizon `T`, the number of steps touching `v` is at most
`2n`, where `n = |V'|`. -/
theorem lem2 (hG : G.IsBipartiteWith V₁ V₂) (rule : ChoiceRule (AugVertex V))
    (T : ℕ) (v : AugVertex V) :
    (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card ≤ 2 * Fintype.card (AugVertex V) := by
  have hn2 : 2 ≤ Fintype.card (AugVertex V) := by rw [card_augVertex]; omega
  by_cases hv01 : v = .v₀ ∨ v = .v₁
  · have hle := touchStepsUpTo_card_le_one_of_v₀_v₁ (G := G) (V₁ := V₁) rule T hv01
    omega
  push Not at hv01
  set Sv := touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v
  set m := Sv.card
  by_cases hm0 : m ≤ 2
  · omega
  let emb : Fin m ↪o Fin T := Sv.orderEmbOfFin rfl
  have hemb_mem : ∀ j : Fin m, (transEvent (augGraph G V₁) .v₀ .v₁ rule (emb j).1).touches v := by
    intro j
    exact mem_touchStepsUpTo.mp (Finset.orderEmbOfFin_mem Sv rfl j)
  have hmem_range : ∀ x : Fin T, x ∈ Sv → ∃ k : Fin m, emb k = x := by
    intro x hx
    have hrange : (x : Fin T) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin Sv rfl]; exact hx
    exact hrange
  have hbetween : ∀ (j : Fin m) (hj : j.1 + 1 < m) (t : ℕ),
      (emb j).1 < t → t < (emb ⟨j.1 + 1, hj⟩).1 →
      ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule t).touches v := by
    intro j hj t hgt hlt ht
    have ht_lt_T : t < T := lt_trans hlt (emb ⟨j.1 + 1, hj⟩).2
    obtain ⟨k, hk⟩ := hmem_range ⟨t, ht_lt_T⟩ (mem_touchStepsUpTo.mpr ht)
    have h1 : j < k := by rw [← emb.lt_iff_lt, hk]; exact hgt
    have h2 : k < ⟨j.1 + 1, hj⟩ := by rw [← emb.lt_iff_lt, hk]; exact hlt
    simp only [Fin.lt_def] at h1 h2
    omega
  have hbefore0 : ∀ t < (emb ⟨0, by omega⟩).1,
      ¬ (transEvent (augGraph G V₁) .v₀ .v₁ rule t).touches v := by
    intro t hlt ht
    have ht_lt_T : t < T := lt_trans hlt (emb ⟨0, by omega⟩).2
    obtain ⟨k, hk⟩ := hmem_range ⟨t, ht_lt_T⟩ (mem_touchStepsUpTo.mpr ht)
    have h2 : k < ⟨0, by omega⟩ := by rw [← emb.lt_iff_lt, hk]; exact hlt
    simp only [Fin.lt_def] at h2
    omega
  have hs0_in_P :
      v ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule ((emb ⟨0, by omega⟩).1 + 1)).revP := by
    have hpres := interval_preserves_untouched (G := G) (V₁ := V₁) rule (Nat.zero_le _)
      (fun t _ hlt ↦ hbefore0 t hlt)
    have hv_notR : v ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1).R := by
      rw [hpres.2.1]; simp [hv01.1, hv01.2]
    have hv_notP : v ∉ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1).revP := by
      rw [hpres.1]; simp [hv01.1, hv01.2]
    have ht0 := hemb_mem ⟨0, by omega⟩
    have hinv0 := algoInv_trace (G := G) (V₁ := V₁) rule (emb ⟨0, by omega⟩).1
    have hvalid0 := validTuple_iff_pointwise.mp hinv0.valid
    rw [transEvent_eq] at ht0
    rw [algoTrace_succ]
    rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1) with
      ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, _, hstep⟩ |
        ⟨vk, vkm1, rest, hP, hZ, ⟨_, hstep⟩ | ⟨w, hτ, hstep⟩⟩
    · rw [hstep] at ht0; exact False.elim ht0
    · rw [hstep] at ht0; dsimp only at ht0
      rcases ht0 with rfl | rfl <;> exact False.elim (hv_notP (by simp [hP]))
    · rw [hstep] at ht0 ⊢; dsimp only at ht0 ⊢
      exact List.mem_cons.mpr (Or.inl ht0)
    · rw [hstep] at ht0; dsimp only at ht0
      set z := rule.choose _ hZ
      obtain ⟨hz_notP, _, hz_σ⟩ := mem_candSet.mp (rule.choose_mem _ hZ)
      have hzR : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1).R :=
        hvalid0.1 z (Or.inr (by simp [hτ]))
      have hzQ : z ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1).Q :=
        AlgoState.mem_Q.mpr ⟨hzR, hz_notP⟩
      have hwR : w ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨0, by omega⟩).1).R := by
        obtain ⟨y, hyQ, hm | hm⟩ := hvalid0.2 z hzQ
        · exact False.elim (Option.some_ne_none _ ((isAlgoMatch_iff.mp hm).2.1.symm.trans hz_σ))
        · exact (AlgoState.mem_Q.mp
            ((Option.some.inj ((isAlgoMatch_iff.mp hm).2.2.2.2.symm.trans hτ)) ▸ hyQ)).1
      exact Or.elim ht0
        (fun h1 ↦ False.elim (hv_notR (Eq.mp (congrArg (· ∈ _) h1.symm) hzR)))
        (fun h2 ↦ False.elim (hv_notR (Eq.mp (congrArg (· ∈ _) h2.symm) hwR)))
  have hpair_step : ∀ i : ℕ, (hi : 2 * i < m) →
      v ∈ (algoTrace (augGraph G V₁) .v₀ .v₁ rule ((emb ⟨2 * i, hi⟩).1 + 1)).revP := by
    intro i
    induction i with
    | zero => intro _; exact hs0_in_P
    | succ i ih =>
      intro hi
      have h0 : 2 * i < m := by omega
      have h1 : 2 * i + 1 < m := by omega
      have hlt01 : (emb ⟨2 * i, h0⟩).1 < (emb ⟨2 * i + 1, h1⟩).1 :=
        Fin.lt_def.mp (emb.lt_iff_lt.mpr (by simp [Fin.lt_def]))
      have hpres1 := interval_preserves_untouched (G := G) (V₁ := V₁) rule hlt01
        (fun t hge hlt ↦ hbetween ⟨2 * i, h0⟩ h1 t (Nat.lt_of_succ_le hge) hlt)
      have hv_in_P1 := hpres1.1.mpr (ih h0)
      obtain ⟨x, y, _, hvxy, _, hxQ, hyQ, hm⟩ :=
        touch_when_in_revP (G := G) (V₁ := V₁) rule hv_in_P1 (hemb_mem ⟨2 * i + 1, h1⟩)
      have hlt12 : (emb ⟨2 * i + 1, h1⟩).1 < (emb ⟨2 * i + 2, hi⟩).1 :=
        Fin.lt_def.mp (emb.lt_iff_lt.mpr (by simp [Fin.lt_def]))
      obtain ⟨hxQ2, hyQ2, hm2⟩ := interval_preserves_match (G := G) (V₁ := V₁) rule hlt12 hvxy
        hxQ hyQ hm (fun t hge hlt ↦ hbetween ⟨2 * i + 1, h1⟩ hi t (Nat.lt_of_succ_le hge) hlt)
      exact (touch_when_in_match (G := G) (V₁ := V₁) rule hvxy hxQ2 hyQ2 hm2
        (hemb_mem ⟨2 * i + 2, hi⟩)).2.1
  have hBip := augGraph_isBipartiteWith hG
  set k := (m - 1) / 2
  have hex_fresh : ∀ i : Fin k, ∃ t,
      (emb ⟨2 * i.1 + 1, by omega⟩).1 < t ∧ t < (emb ⟨2 * i.1 + 2, by omega⟩).1 ∧
      ∃ z : AugVertex V, z ≠ v ∧ transEvent (augGraph G V₁) .v₀ .v₁ rule t = .insSingle z := by
    intro i
    have h0 : 2 * i.1 < m := by omega
    have h1 : 2 * i.1 + 1 < m := by omega
    have h2 : 2 * i.1 + 2 < m := by omega
    have hlt01 : (emb ⟨2 * i.1, h0⟩).1 < (emb ⟨2 * i.1 + 1, h1⟩).1 :=
      Fin.lt_def.mp (emb.lt_iff_lt.mpr (by simp [Fin.lt_def]))
    have hpres1 := interval_preserves_untouched (G := G) (V₁ := V₁) rule hlt01
      (fun t hge hlt ↦ hbetween ⟨2 * i.1, h0⟩ h1 t (Nat.lt_of_succ_le hge) hlt)
    have hv_in_P1 := hpres1.1.mpr (hpair_step i.1 h0)
    obtain ⟨x, y, hdel, hvxy, hhead1, hxQ, hyQ, hm⟩ :=
      touch_when_in_revP (G := G) (V₁ := V₁) rule hv_in_P1 (hemb_mem ⟨2 * i.1 + 1, h1⟩)
    have hlt12 : (emb ⟨2 * i.1 + 1, h1⟩).1 < (emb ⟨2 * i.1 + 2, h2⟩).1 :=
      Fin.lt_def.mp (emb.lt_iff_lt.mpr (by simp [Fin.lt_def]))
    obtain ⟨hxQ2, hyQ2, hm2⟩ := interval_preserves_match (G := G) (V₁ := V₁) rule hlt12 hvxy
      hxQ hyQ hm (fun t hge hlt ↦ hbetween ⟨2 * i.1 + 1, h1⟩ h2 t (Nat.lt_of_succ_le hge) hlt)
    obtain ⟨_, _, head2, hhead2, hadj2⟩ :=
      touch_when_in_match (G := G) (V₁ := V₁) rule hvxy hxQ2 hyQ2 hm2 (hemb_mem ⟨2 * i.1 + 2, h2⟩)
    have hinv1 := algoInv_trace (G := G) (V₁ := V₁) rule (emb ⟨2 * i.1 + 1, h1⟩).1
    have hinv2 := algoInv_trace (G := G) (V₁ := V₁) rule (emb ⟨2 * i.1 + 2, h2⟩).1
    have hne1 : (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 1, h1⟩).1).revP ≠ [] := by
      intro hnil; simp [hnil] at hhead1
    have hne2 : (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 2, h2⟩).1).revP ≠ [] := by
      intro hnil; simp [hnil] at hhead2
    have hyA1 : y ∈ ({AugVertex.v₀} ∪ AugVertex.orig '' V₁ : Set (AugVertex V)) ↔
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 1, h1⟩).1).revP.length % 2 = 1 :=
      head_mem_side_iff_of_chain hBip (Or.inl rfl) hinv1.chain (hinv1.end_v₀ hne1) y hhead1
    have hhead2A : head2 ∈ ({AugVertex.v₀} ∪ AugVertex.orig '' V₁ : Set (AugVertex V)) ↔
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 2, h2⟩).1).revP.length % 2 = 1 :=
      head_mem_side_iff_of_chain hBip (Or.inl rfl) hinv2.chain (hinv2.end_v₀ hne2) head2 hhead2
    have hyA2 : y ∈ ({AugVertex.v₀} ∪ AugVertex.orig '' V₁ : Set (AugVertex V)) ↔
        head2 ∉ ({AugVertex.v₀} ∪ AugVertex.orig '' V₁ : Set (AugVertex V)) := by
      constructor
      · intro hy hh
        exact Set.disjoint_left.mp hBip.disjoint hh (hBip.mem_of_mem_adj hy hadj2)
      · intro hnh
        rcases hBip.mem_of_adj hadj2 with ⟨hy, _⟩ | ⟨_, hh⟩
        · exact hy
        · exact False.elim (hnh hh)
    have hlen_step := revP_length_step (G := G) (V₁ := V₁) rule (emb ⟨2 * i.1 + 1, h1⟩).1
    rw [hdel] at hlen_step
    have hpar_ne :
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule ((emb ⟨2 * i.1 + 1, h1⟩).1 + 1)).revP.length % 2 ≠
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 2, h2⟩).1).revP.length % 2 := by
      have h12 :
          (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 1, h1⟩).1).revP.length % 2 ≠
          (algoTrace (augGraph G V₁) .v₀ .v₁ rule (emb ⟨2 * i.1 + 2, h2⟩).1).revP.length % 2 := by
        intro heq
        have hcontr := hyA1.symm.trans hyA2
        rw [hhead2A, heq] at hcontr
        exact iff_not_self hcontr
      omega
    obtain ⟨t, ht1, ht2, z, hz⟩ :=
      exists_insSingle_of_parity_ne (G := G) (V₁ := V₁) rule hlt12 hpar_ne
    have hz_ne_v : z ≠ v := by
      intro heq
      subst heq
      exact hbetween ⟨2 * i.1 + 1, h1⟩ h2 t (Nat.lt_of_succ_le ht1) ht2
        (by rw [hz]; exact (StepEvent.touches_insSingle z z).mpr rfl)
    exact ⟨t, Nat.lt_of_succ_le ht1, ht2, z, hz_ne_v, hz⟩
  let Φ : Fin k → {u : AugVertex V // u ≠ v} := fun i ↦
    ⟨(hex_fresh i).choose_spec.2.2.choose, (hex_fresh i).choose_spec.2.2.choose_spec.1⟩
  have hΦ_inj : Function.Injective Φ := by
    intro i j hEq
    have hzEq : (hex_fresh i).choose_spec.2.2.choose = (hex_fresh j).choose_spec.2.2.choose :=
      Subtype.ext_iff.mp hEq
    have hti := (hex_fresh i).choose_spec.2.2.choose_spec.2
    have htj := (hex_fresh j).choose_spec.2.2.choose_spec.2
    rw [← hzEq] at htj
    have htEq : (hex_fresh i).choose = (hex_fresh j).choose :=
      insSingle_unique (G := G) (V₁ := V₁) rule hti htj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle_idx : 2 * i.1 + 2 ≤ 2 * j.1 + 1 := by omega
      have hle_emb : (emb ⟨2 * i.1 + 2, by omega⟩).1 ≤ (emb ⟨2 * j.1 + 1, by omega⟩).1 :=
        Fin.le_def.mp (emb.le_iff_le.mpr (by simpa [Fin.le_def] using hle_idx))
      have h1 := (hex_fresh i).choose_spec.2.1
      have h2 := (hex_fresh j).choose_spec.1
      omega
    · have hle_idx : 2 * j.1 + 2 ≤ 2 * i.1 + 1 := by omega
      have hle_emb : (emb ⟨2 * j.1 + 2, by omega⟩).1 ≤ (emb ⟨2 * i.1 + 1, by omega⟩).1 :=
        Fin.le_def.mp (emb.le_iff_le.mpr (by simpa [Fin.le_def] using hle_idx))
      have h1 := (hex_fresh j).choose_spec.2.1
      have h2 := (hex_fresh i).choose_spec.1
      omega
  have hk_le : k ≤ Fintype.card (AugVertex V) - 1 := by
    have hcard := Fintype.card_le_of_injective Φ hΦ_inj
    simpa [Fintype.card_subtype_compl] using hcard
  omega

/-- **Proposition 4 (Upper bound)** (`\label{prop4}`, `main.tex:230-233`): on a bipartite graph `G`
whose augmented graph `G'` has `n` vertices, Algorithm 1 terminates within at most `2n²`
iterations (so `|S| ≤ 2n² + 1`). -/
theorem prop4_upper (hG : G.IsBipartiteWith V₁ V₂) (rule : ChoiceRule (AugVertex V)) :
    (algoTrace (augGraph G V₁) .v₀ .v₁ rule
      (2 * Fintype.card (AugVertex V) ^ 2)).revP.length < 2 := by
  set n := Fintype.card (AugVertex V)
  by_contra hge
  push Not at hge
  set T := 2 * n ^ 2 + 1
  have hcover : (Finset.univ : Finset (Fin T)) ⊆
      Finset.univ.biUnion (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T) := by
    intro t _
    have ht_active : 2 ≤ (algoTrace (augGraph G V₁) .v₀ .v₁ rule t.1).revP.length := by
      by_contra hlt
      push Not at hlt
      have hle : t.1 ≤ 2 * n ^ 2 := by omega
      exact absurd (algoTrace_halted_mono (G := G) (V₁ := V₁) rule hle hlt) (by omega)
    have hne_halt : transEvent (augGraph G V₁) .v₀ .v₁ rule t.1 ≠ .halted := by
      rw [transEvent_eq]
      rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule
        (algoTrace (augGraph G V₁) .v₀ .v₁ rule t.1) with
        ⟨hlt, _⟩ | ⟨_, _, _, _, _, hstep⟩ | ⟨_, _, _, _, _, ⟨_, hstep⟩ | ⟨_, _, hstep⟩⟩
      · omega
      · rw [hstep]; simp
      · rw [hstep]; simp
      · rw [hstep]; simp
    cases he : transEvent (augGraph G V₁) .v₀ .v₁ rule t.1 with
    | halted => exact False.elim (hne_halt he)
    | del x y =>
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        mem_touchStepsUpTo.mpr (by rw [he]; exact Or.inl rfl)⟩
    | insSingle z =>
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
        mem_touchStepsUpTo.mpr (by rw [he]; exact (StepEvent.touches_insSingle z z).mpr rfl)⟩
    | insPair z w =>
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
        mem_touchStepsUpTo.mpr (by rw [he]; exact Or.inl rfl)⟩
  have h1 : T ≤ ∑ v : AugVertex V, (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card := by
    calc T = (Finset.univ : Finset (Fin T)).card := by simp
      _ ≤ (Finset.univ.biUnion (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T)).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ v : AugVertex V, (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card :=
        Finset.card_biUnion_le
  have h2 : ∑ v : AugVertex V, (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card ≤
      2 * n ^ 2 := by
    calc ∑ v : AugVertex V, (touchStepsUpTo (augGraph G V₁) .v₀ .v₁ rule T v).card
        ≤ ∑ _v : AugVertex V, 2 * n :=
          Finset.sum_le_sum fun v _ ↦ lem2 hG rule T v
      _ = n * (2 * n) := by simp [n]
      _ = 2 * n ^ 2 := by ring
  omega

end RunningTime

section TimedImplementation

/-- Scan `0, …, n - 1` for the smallest index `i` with `adj i vk = true`, `inP i = false`, and
`σ i = none`, charging `1` tick per inspected vertex in `TimeM ℕ` (`main.tex:238`). -/
def scanCandTimed {n : ℕ} (adj : Fin n → Fin n → Bool) (inP : Fin n → Bool)
    (σ : Fin n → Option (Fin n)) (vk : Fin n) : TimeM ℕ (Option (Fin n)) :=
  go 0
where
  go : ℕ → TimeM ℕ (Option (Fin n))
  | i =>
    if h : i < n then
      let idx : Fin n := ⟨i, h⟩
      if !inP idx && adj idx vk && (σ idx).isNone then
        TimeM.tick 1 >>= fun _ ↦ pure (some idx)
      else
        TimeM.tick 1 >>= fun _ ↦ go (i + 1)
    else
      pure none
  termination_by i => n - i

/-- Time bound for `scanCandTimed.go`: at most `n - i` ticks. -/
private theorem scanCandTimed_go_time_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (inP : Fin n → Bool) (σ : Fin n → Option (Fin n)) (vk : Fin n) (i : ℕ) :
    (scanCandTimed.go adj inP σ vk i).time ≤ n - i := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold scanCandTimed.go
    simp [hge]
  | succ d ih =>
    have hlt : i < n := by omega
    unfold scanCandTimed.go
    simp only [hlt, dite_true]
    split
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have hsub := ih (i + 1) (by omega)
      omega

/-- Time bound for `scanCandTimed`: at most `n` ticks. -/
theorem scanCandTimed_time_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (inP : Fin n → Bool) (σ : Fin n → Option (Fin n)) (vk : Fin n) :
    (scanCandTimed adj inP σ vk).time ≤ n := by
  unfold scanCandTimed
  simpa using scanCandTimed_go_time_le adj inP σ vk 0

/-- Correctness of `scanCandTimed.go`: finds the least index `≥ i` satisfying the candidate
predicate, or `none` if none exists. -/
private theorem scanCandTimed_go_ret {n : ℕ} (adj : Fin n → Fin n → Bool)
    (inP : Fin n → Bool) (σ : Fin n → Option (Fin n)) (vk : Fin n) (i : ℕ) :
    let P : Fin n → Prop := fun idx ↦ !inP idx && adj idx vk && (σ idx).isNone
    match (scanCandTimed.go adj inP σ vk i).ret with
    | none => ∀ idx : Fin n, i ≤ idx.1 → ¬ P idx
    | some j => i ≤ j.1 ∧ P j ∧ ∀ idx : Fin n, i ≤ idx.1 → P idx → j ≤ idx := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold scanCandTimed.go
    simp only [hge, dite_false, TimeM.ret_pure]
    intro idx hidx; omega
  | succ d ih =>
    have hlt : i < n := by omega
    unfold scanCandTimed.go
    simp only [hlt, dite_true]
    cases hcond : (!inP ⟨i, hlt⟩ && adj ⟨i, hlt⟩ vk && (σ ⟨i, hlt⟩).isNone)
    · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      have ih' := ih (i + 1) (by omega)
      cases hr : (scanCandTimed.go adj inP σ vk (i + 1)).ret with
      | none =>
        rw [hr] at ih'
        intro idx hidx hP
        by_cases heq : idx.1 = i
        · have hidx_eq : idx = ⟨i, hlt⟩ := Fin.ext heq
          rw [hidx_eq, hcond] at hP; cases hP
        · exact ih' idx (by omega) hP
      | some j =>
        rw [hr] at ih'
        refine ⟨by omega, ih'.2.1, fun idx hidx hP ↦ ?_⟩
        by_cases heq : idx.1 = i
        · have hidx_eq : idx = ⟨i, hlt⟩ := Fin.ext heq
          rw [hidx_eq, hcond] at hP; cases hP
        · exact ih'.2.2 idx (by omega) hP
    · simp only [↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨le_rfl, hcond, fun idx hidx _ ↦ hidx⟩

/-- Array-backed state of Algorithm 1 indexed by `Fin n` (`main.tex:238`). -/
structure ArrayAlgoState (n : ℕ) where
  /-- Reversed path stack of length `≤ n`. -/
  revP : List (Fin n)
  /-- Membership array for `V(P)`. -/
  inP : Fin n → Bool
  /-- Membership array for `R`. -/
  R : Fin n → Bool
  /-- Assignment array `σ`. -/
  σ : Fin n → Option (Fin n)
  /-- Inverse partner array `τ`. -/
  τ : Fin n → Option (Fin n)

/-- One timed iteration of Algorithm 1 using adjacency matrix `adj` and length-`n` arrays,
charging `scanCandTimed` (`≤ n` ticks) plus `4` ticks for `O(1)` array updates (`main.tex:238`). -/
def arrayStepTimed {n : ℕ} (adj : Fin n → Fin n → Bool) (st : ArrayAlgoState n) :
    TimeM ℕ (ArrayAlgoState n) :=
  match st.revP with
  | vk :: vkm1 :: rest =>
    scanCandTimed adj st.inP st.σ vk >>= fun cand ↦
    TimeM.tick 4 >>= fun _ ↦
    match cand with
    | none =>
      let σ' := Function.update (Function.update st.σ vkm1 (some vk)) vk none
      let τ' := Function.update (Function.update st.τ vk (some vkm1)) vkm1 none
      let inP' := Function.update (Function.update st.inP vk false) vkm1 false
      pure { revP := rest, inP := inP', R := st.R, σ := σ', τ := τ' }
    | some z =>
      let R' := Function.update st.R z true
      let inP1 := Function.update st.inP z true
      match st.τ z with
      | none =>
        pure { revP := z :: st.revP, inP := inP1, R := R', σ := st.σ, τ := st.τ }
      | some w =>
        let inP2 := Function.update inP1 w true
        pure { revP := w :: z :: st.revP, inP := inP2, R := R', σ := st.σ, τ := st.τ }
  | _ => pure st

/-- Loop running `arrayStepTimed` for at most `fuel` steps, exiting early when `revP.length < 2`. -/
def arrayLoopTimed {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ℕ → ArrayAlgoState n → TimeM ℕ (ArrayAlgoState n)
  | 0, st => pure st
  | fuel + 1, st =>
    if st.revP.length < 2 then
      pure st
    else
      arrayStepTimed adj st >>= fun st' ↦ arrayLoopTimed adj fuel st'

/-- Time bound for `arrayStepTimed`: at most `n + 4` ticks per iteration. -/
private theorem arrayStepTimed_time_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (st : ArrayAlgoState n) :
    (arrayStepTimed adj st).time ≤ n + 4 := by
  unfold arrayStepTimed
  cases st.revP with
  | nil => simp
  | cons vk tl =>
    cases tl with
    | nil => simp
    | cons vkm1 rest =>
      have hsc := scanCandTimed_time_le adj st.inP st.σ vk
      simp only [TimeM.time_bind, TimeM.time_tick]
      cases (scanCandTimed adj st.inP st.σ vk).ret with
      | none =>
        change (scanCandTimed adj st.inP st.σ vk).time + (4 + 0) ≤ n + 4
        omega
      | some z =>
        cases hτz : st.τ z with
        | none =>
          simp only [hτz]
          change (scanCandTimed adj st.inP st.σ vk).time + (4 + 0) ≤ n + 4
          omega
        | some w =>
          simp only [hτz]
          change (scanCandTimed adj st.inP st.σ vk).time + (4 + 0) ≤ n + 4
          omega

/-- Time bound for `arrayLoopTimed`: at most `fuel * (n + 4)` ticks. -/
private theorem arrayLoopTimed_time_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (fuel : ℕ) (st : ArrayAlgoState n) :
    (arrayLoopTimed adj fuel st).time ≤ fuel * (n + 4) := by
  induction fuel generalizing st with
  | zero => simp [arrayLoopTimed]
  | succ fuel ih =>
    unfold arrayLoopTimed
    split
    · simp
    · simp only [TimeM.time_bind]
      have h1 := arrayStepTimed_time_le adj st
      have h2 := ih (arrayStepTimed adj st).ret
      linarith

/-- Full `TimeM ℕ` implementation of Algorithm 1 on vertex indexing `e : Fin n ≃ AugVertex V`
(`main.tex:238`), charging `n` ticks for initialization and `≤ n + 4` ticks per loop iteration
for up to `2 * n ^ 2` iterations. -/
def computeAssignmentTimed {V : Type*} (G : SimpleGraph V) (V₁ : Set V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]
    {n : ℕ} (e : Fin n ≃ AugVertex V) :
    TimeM ℕ (Set (AugVertex V) × (AugVertex V → Option (AugVertex V))) :=
  let adj : Fin n → Fin n → Bool := fun i j ↦ decide ((augGraph G V₁).Adj (e i) (e j))
  let i₀ := e.symm .v₀
  let i₁ := e.symm .v₁
  let init : ArrayAlgoState n :=
    { revP := [i₁, i₀]
      inP := fun i ↦ decide (i = i₀ ∨ i = i₁)
      R := fun i ↦ decide (i = i₀ ∨ i = i₁)
      σ := fun _ ↦ none
      τ := fun _ ↦ none }
  let run : TimeM ℕ (ArrayAlgoState n) :=
    TimeM.tick n >>= fun _ ↦ arrayLoopTimed adj (2 * n ^ 2) init
  ⟨({v : AugVertex V | run.ret.R (e.symm v) = true},
    fun v ↦ (run.ret.σ (e.symm v)).map e),
   run.time⟩

/-- Choice rule on `AugVertex V` induced by `e : Fin n ≃ AugVertex V` (minimum `Fin n` index). -/
private def equivChoiceRule {V : Type*} {n : ℕ} (e : Fin n ≃ AugVertex V) :
    ChoiceRule (AugVertex V) where
  choose S hS := e ((S.image e.symm).min' (Finset.Nonempty.image hS _))
  choose_mem S hS := by
    have hmem := Finset.min'_mem (S.image e.symm) (Finset.Nonempty.image hS _)
    obtain ⟨u, huS, hue⟩ := Finset.mem_image.mp hmem
    simpa [← hue] using huS

/-- Simulation invariant connecting `ArrayAlgoState n` to `AlgoState (AugVertex V)` along `e`. -/
private def StateSim {V : Type*} {n : ℕ} (e : Fin n ≃ AugVertex V)
    (ast : ArrayAlgoState n) (st : AlgoState (AugVertex V)) : Prop :=
  ast.revP.map e = st.revP ∧
  (∀ i, ast.inP i = true ↔ e i ∈ st.revP) ∧
  (∀ i, ast.R i = true ↔ e i ∈ st.R) ∧
  (∀ i, (ast.σ i).map e = st.σ (e i)) ∧
  (∀ i, (ast.τ i).map e = st.τ (e i))

/-- One step of `arrayStepTimed` simulates one step of `algoStepWithEvent` under
`equivChoiceRule e`. -/
private theorem arrayStepTimed_sim {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {V₁ : Set V} [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]
    {n : ℕ} (e : Fin n ≃ AugVertex V)
    {ast : ArrayAlgoState n} {st : AlgoState (AugVertex V)}
    (hsim : StateSim e ast st) (hnd : st.revP.Nodup) :
    let adj : Fin n → Fin n → Bool := fun i j ↦ decide ((augGraph G V₁).Adj (e i) (e j))
    StateSim e (arrayStepTimed adj ast).ret
      (algoStepWithEvent (augGraph G V₁) (equivChoiceRule e) st).1 := by
  dsimp only
  set adj : Fin n → Fin n → Bool := fun i j ↦ decide ((augGraph G V₁).Adj (e i) (e j))
  rcases hsim with ⟨hP, hinP, hR, hσ, hτ⟩
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) (equivChoiceRule e) st with
    ⟨hlt, hstep⟩ | ⟨vk, vkm1, rest_st, hstP, hZempty, hstep⟩ |
      ⟨vk, vkm1, rest_st, hstP, hZne, hcase⟩
  · rw [hstep]
    have hlt_ast : ast.revP.length < 2 := by rw [← List.length_map e, hP]; exact hlt
    unfold arrayStepTimed
    cases hrev : ast.revP with
    | nil => simp [StateSim, hP, hinP, hR, hσ, hτ]
    | cons ik tl =>
      cases tl with
      | nil => simp [StateSim, hP, hinP, hR, hσ, hτ]
      | cons ikm1 rest => rw [hrev] at hlt_ast; simp at hlt_ast
  · rw [hstep]
    cases hrev : ast.revP with
    | nil => rw [hrev] at hP; simp [hstP] at hP
    | cons ik tl =>
      cases tl with
      | nil => rw [hrev] at hP; simp [hstP] at hP
      | cons ikm1 rest =>
        rw [hrev] at hP
        have hcons : e ik :: e ikm1 :: rest.map e = vk :: vkm1 :: rest_st := by
          simpa using hP.trans hstP
        obtain ⟨heik, heikm1, hrest_map⟩ : e ik = vk ∧ e ikm1 = vkm1 ∧ rest.map e = rest_st := by
          simpa using hcons
        have hP_iff : ∀ idx : Fin n,
            (!ast.inP idx && adj idx ik && (ast.σ idx).isNone) = true ↔
            e idx ∈ candSet (augGraph G V₁) st (e ik) := by
          intro idx
          simp only [Bool.and_eq_true, Bool.not_eq_true', adj, decide_eq_true_eq,
            Option.isNone_iff_eq_none, mem_candSet]
          have h1 : ast.inP idx = false ↔ e idx ∉ st.revP := by
            rw [← Bool.not_eq_true, hinP]
          have h2 : ast.σ idx = none ↔ st.σ (e idx) = none := by
            rw [← hσ idx, Option.map_eq_none_iff]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨h1.mp a, b, h2.mp c⟩,
            fun ⟨a, b, c⟩ ↦ ⟨⟨h1.mpr a, b⟩, h2.mpr c⟩⟩
        have hscan := scanCandTimed_go_ret adj ast.inP ast.σ ik 0
        have hret_none : (scanCandTimed adj ast.inP ast.σ ik).ret = none := by
          cases hret : (scanCandTimed adj ast.inP ast.σ ik).ret with
          | none => rfl
          | some j =>
            change (scanCandTimed.go adj ast.inP ast.σ ik 0).ret = some j at hret
            rw [hret] at hscan
            exact False.elim (hZempty ⟨e j, heik ▸ (hP_iff j).mp hscan.2.1⟩)
        unfold arrayStepTimed
        rw [hrev]
        simp only [TimeM.ret_bind, hret_none, TimeM.ret_pure]
        have hnd' : (vk :: vkm1 :: rest_st).Nodup := hstP ▸ hnd
        have hne : vk ≠ vkm1 := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
        have hne_i : ik ≠ ikm1 := fun h ↦ hne (heik ▸ heikm1 ▸ congrArg e h)
        have hnot1 : vk ∉ rest_st := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
        have hnot2 : vkm1 ∉ rest_st := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
        refine ⟨hrest_map, fun i ↦ ?_, hR, fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases h1 : i = ikm1
          · subst h1; simp [heikm1, hnot2]
          · by_cases h2 : i = ik
            · subst h2; simp [h1, heik, hnot1]
            · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
              rw [hinP i, hstP]
              have he1 : e i ≠ vk := fun h ↦ h2 (e.injective (h.trans heik.symm))
              have he2 : e i ≠ vkm1 := fun h ↦ h1 (e.injective (h.trans heikm1.symm))
              simp [he1, he2]
        · by_cases h1 : i = ik
          · subst h1; simp [heik]
          · by_cases h2 : i = ikm1
            · subst h2; simp [heik, heikm1, hne.symm, hne_i.symm]
            · have he1 : e i ≠ vk := fun h ↦ h1 (e.injective (h.trans heik.symm))
              have he2 : e i ≠ vkm1 := fun h ↦ h2 (e.injective (h.trans heikm1.symm))
              simp [Function.update_of_ne h1, Function.update_of_ne h2,
                Function.update_of_ne he1, Function.update_of_ne he2, hσ i]
        · by_cases h1 : i = ikm1
          · subst h1; simp [heikm1]
          · by_cases h2 : i = ik
            · subst h2; simp [heik, heikm1, hne, hne_i]
            · have he1 : e i ≠ vk := fun h ↦ h2 (e.injective (h.trans heik.symm))
              have he2 : e i ≠ vkm1 := fun h ↦ h1 (e.injective (h.trans heikm1.symm))
              simp [Function.update_of_ne h1, Function.update_of_ne h2,
                Function.update_of_ne he1, Function.update_of_ne he2, hτ i]
  · cases hrev : ast.revP with
    | nil => rw [hrev] at hP; simp [hstP] at hP
    | cons ik tl =>
      cases tl with
      | nil => rw [hrev] at hP; simp [hstP] at hP
      | cons ikm1 rest =>
        rw [hrev] at hP
        have hcons : e ik :: e ikm1 :: rest.map e = vk :: vkm1 :: rest_st := by
          simpa using hP.trans hstP
        obtain ⟨heik, _, _⟩ : e ik = vk ∧ e ikm1 = vkm1 ∧ rest.map e = rest_st := by
          simpa using hcons
        have hP_iff : ∀ idx : Fin n,
            (!ast.inP idx && adj idx ik && (ast.σ idx).isNone) = true ↔
            e idx ∈ candSet (augGraph G V₁) st (e ik) := by
          intro idx
          simp only [Bool.and_eq_true, Bool.not_eq_true', adj, decide_eq_true_eq,
            Option.isNone_iff_eq_none, mem_candSet]
          have h1 : ast.inP idx = false ↔ e idx ∉ st.revP := by
            rw [← Bool.not_eq_true, hinP]
          have h2 : ast.σ idx = none ↔ st.σ (e idx) = none := by
            rw [← hσ idx, Option.map_eq_none_iff]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨h1.mp a, b, h2.mp c⟩,
            fun ⟨a, b, c⟩ ↦ ⟨⟨h1.mpr a, b⟩, h2.mpr c⟩⟩
        have hscan := scanCandTimed_go_ret adj ast.inP ast.σ ik 0
        have hret_some : ∃ z : Fin n,
            (scanCandTimed adj ast.inP ast.σ ik).ret = some z ∧
            e z = (equivChoiceRule e).choose (candSet (augGraph G V₁) st vk) hZne := by
          cases hret : (scanCandTimed adj ast.inP ast.σ ik).ret with
          | none =>
            change (scanCandTimed.go adj ast.inP ast.σ ik 0).ret = none at hret
            rw [hret] at hscan
            obtain ⟨u, hu⟩ := hZne
            exact False.elim (hscan (e.symm u) (Nat.zero_le _)
              ((hP_iff (e.symm u)).mpr (by simpa [heik] using hu)))
          | some z =>
            change (scanCandTimed.go adj ast.inP ast.σ ik 0).ret = some z at hret
            rw [hret] at hscan
            have hzZ : e z ∈ candSet (augGraph G V₁) st vk := heik ▸ (hP_iff z).mp hscan.2.1
            refine ⟨z, rfl, ?_⟩
            unfold equivChoiceRule; dsimp only; congr 1
            apply le_antisymm
            · apply Finset.le_min'
              intro y hy
              obtain ⟨u, huZ, rfl⟩ := Finset.mem_image.mp hy
              exact hscan.2.2 (e.symm u) (Nat.zero_le _)
                ((hP_iff (e.symm u)).mpr (by simpa [heik] using huZ))
            · exact Finset.min'_le _ z (Finset.mem_image.mpr ⟨e z, hzZ, e.symm_apply_apply z⟩)
        obtain ⟨z, hret_z, hez⟩ := hret_some
        unfold arrayStepTimed
        rw [hrev]
        simp only [TimeM.ret_bind, hret_z]
        rcases hcase with ⟨hτst, hstep⟩ | ⟨w_st, hτst, hstep⟩
        · rw [hstep]
          have hτz : ast.τ z = none := by
            have := hτ z; rw [hez, hτst, Option.map_eq_none_iff] at this; exact this
          simp only [hτz, TimeM.ret_pure]
          refine ⟨by simp [← hez, hP], fun i ↦ ?_, fun i ↦ ?_, hσ, hτ⟩
          · by_cases hi : i = z
            · subst hi; simp [hez]
            · have hei : e i ≠ (equivChoiceRule e).choose _ hZne :=
                fun h ↦ hi (e.injective (h.trans hez.symm))
              simp [Function.update_of_ne hi, hinP i, hei]
          · by_cases hi : i = z
            · subst hi; simp [hez]
            · have hei : e i ≠ (equivChoiceRule e).choose _ hZne :=
                fun h ↦ hi (e.injective (h.trans hez.symm))
              simp [Function.update_of_ne hi, hR i, hei]
        · rw [hstep]
          have hτz : ast.τ z = some (e.symm w_st) := by
            have := hτ z; rw [hez, hτst] at this
            cases htz : ast.τ z with
            | none => rw [htz] at this; simp at this
            | some w =>
              rw [htz] at this; simp only [Option.map_some, Option.some.injEq] at this
              simp [← this]
          simp only [hτz, TimeM.ret_pure]
          refine ⟨by simp [← hez, hP], fun i ↦ ?_, fun i ↦ ?_, hσ, hτ⟩
          · by_cases hiw : i = e.symm w_st
            · subst hiw; simp
            · by_cases hiz : i = z
              · subst hiz; simp [hiw, hez]
              · have hew : e i ≠ w_st := fun h ↦ hiw (e.injective (by simpa using h))
                have hez' : e i ≠ (equivChoiceRule e).choose _ hZne :=
                  fun h ↦ hiz (e.injective (h.trans hez.symm))
                simp [Function.update_of_ne hiw, Function.update_of_ne hiz, hinP i, hew, hez']
          · by_cases hi : i = z
            · subst hi; simp [hez]
            · have hei : e i ≠ (equivChoiceRule e).choose _ hZne :=
                fun h ↦ hi (e.injective (h.trans hez.symm))
              simp [Function.update_of_ne hi, hR i, hei]

/-- **Theorem 2** (`\label{thm2}`, `main.tex:111-112`): given a bipartite graph `G` whose
augmented graph `G'` has `n` vertices (indexed via `e : Fin n ≃ AugVertex V`), Algorithm 1
implemented in `Cslib.Algorithms.Lean.TimeM ℕ` computes a valid assignment `(R, σ)` for
`(G', v₀)` in `O(n³)` time (explicitly at most `7 * n ^ 3` elementary operations). -/
theorem thm2 {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]
    (hG : G.IsBipartiteWith V₁ V₂) {n : ℕ} (e : Fin n ≃ AugVertex V) :
    let res := computeAssignmentTimed G V₁ e
    (∃ A : GraphAssignment (augGraph G V₁) .v₀, A.R = res.ret.1 ∧ A.σ = res.ret.2) ∧
    res.time ≤ 7 * n ^ 3 := by
  classical
  dsimp only
  have hfinAug : Finite (AugVertex V) := Finite.of_equiv (Fin n) e
  have hfinV : Finite V := Finite.of_injective AugVertex.orig (fun _ _ h ↦ AugVertex.orig.inj h)
  have _ : Fintype V := Fintype.ofFinite V
  have hn_eq : n = Fintype.card (AugVertex V) := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  have hn2 : 2 ≤ n := by rw [hn_eq, card_augVertex]; omega
  set adj : Fin n → Fin n → Bool := fun i j ↦ decide ((augGraph G V₁).Adj (e i) (e j))
  set i₀ := e.symm .v₀
  set i₁ := e.symm .v₁
  set init : ArrayAlgoState n :=
    { revP := [i₁, i₀]
      inP := fun i ↦ decide (i = i₀ ∨ i = i₁)
      R := fun i ↦ decide (i = i₀ ∨ i = i₁)
      σ := fun _ ↦ none
      τ := fun _ ↦ none }
  have hloop_sim : ∀ (fuel s : ℕ) (ast : ArrayAlgoState n),
      StateSim e ast (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) s) →
      ∃ t ≤ s + fuel,
        StateSim e (arrayLoopTimed adj fuel ast).ret
          (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) t) ∧
        (t < s + fuel →
          (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) t).revP.length < 2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro s ast hsim
      exact ⟨s, le_rfl, by simpa [arrayLoopTimed] using hsim, fun hlt ↦ by omega⟩
    | succ fuel ih =>
      intro s ast hsim
      unfold arrayLoopTimed
      split
      · rename_i hlt
        have hst_lt :
            (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) s).revP.length < 2 := by
          rw [← hsim.1, List.length_map]; exact hlt
        exact ⟨s, by omega, by simpa using hsim, fun _ ↦ hst_lt⟩
      · simp only [TimeM.ret_bind]
        have hinv := algoInv_trace (G := G) (V₁ := V₁) (equivChoiceRule e) s
        have hstep := arrayStepTimed_sim (G := G) (V₁ := V₁) e hsim hinv.nodup
        rw [← algoTrace_succ] at hstep
        obtain ⟨t, ht_le, hsim', hlt'⟩ := ih (s + 1) (arrayStepTimed adj ast).ret hstep
        exact ⟨t, by omega, hsim', fun hlt ↦ hlt' (by omega)⟩
  have hinit_sim : StateSim e init (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) 0) := by
    refine ⟨by simp [init, i₀, i₁], fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ by simp [init], fun i ↦ by simp [init]⟩
    · simp [init, i₀, i₁, Equiv.eq_symm_apply]; tauto
    · simp [init, i₀, i₁, Equiv.eq_symm_apply]
  obtain ⟨t, ht_le, hsim_final, hlt_done⟩ := hloop_sim (2 * n ^ 2) 0 init hinit_sim
  have hdone : (algoTrace (augGraph G V₁) .v₀ .v₁ (equivChoiceRule e) t).revP.length < 2 := by
    by_cases heq : t = 2 * n ^ 2
    · subst heq
      have hup := prop4_upper hG (equivChoiceRule e)
      rwa [← hn_eq] at hup
    · exact hlt_done (by omega)
  obtain ⟨A, hAR, hAσ⟩ := prop3 (G := G) (V₁ := V₁) (equivChoiceRule e) hdone
  refine ⟨⟨A, ?_, ?_⟩, ?_⟩
  · unfold computeAssignmentTimed
    simp only [TimeM.ret_bind]
    ext v
    rw [hAR]
    simpa [adj, i₀, i₁, init] using (hsim_final.2.2.1 (e.symm v)).symm
  · unfold computeAssignmentTimed
    simp only [TimeM.ret_bind]
    funext v
    rw [hAσ]
    simpa [adj, i₀, i₁, init] using (hsim_final.2.2.2.1 (e.symm v)).symm
  · unfold computeAssignmentTimed
    change (TimeM.tick n >>= fun _ ↦ arrayLoopTimed adj (2 * n ^ 2) init).time ≤ 7 * n ^ 3
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hloop_t := arrayLoopTimed_time_le adj (2 * n ^ 2) init
    have hcube : n + 2 * n ^ 2 * (n + 4) ≤ 7 * n ^ 3 := by nlinarith
    omega

end TimedImplementation

section HallTheorem

variable {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}

/-- **Theorem 1** (`\label{thm1}`, Hall's Marriage Theorem, `main.tex:55-56`), proved
algorithmically via Theorem 2 and Proposition 2 as in `main.tex:114`: if `G` is a finite
bipartite graph with bipartition `(V₁, V₂)` such that `|S| ≤ |N_G(S)|` for every `S ⊆ V₁`,
then `G` has a matching covering `V₁`. -/
theorem thm1 [Finite V] (hG : G.IsBipartiteWith V₁ V₂)
    (hHall : ∀ S ⊆ V₁, S.ncard ≤ (graphNeighborSet G S).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ V₁ ⊆ M.verts := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let e : Fin (Fintype.card (AugVertex V)) ≃ AugVertex V := (Fintype.equivFin (AugVertex V)).symm
  obtain ⟨⟨A, _, _⟩, _⟩ := thm2 hG e
  by_cases h₀ : A.σ .v₀ = none
  · obtain ⟨S, hSV₁, hlt⟩ := prop2_obstruction hG A h₀
    exact False.elim ((not_lt_of_ge (hHall S hSV₁)) hlt)
  · exact prop2_matching hG A h₀

/-- Game-theoretic characterization noted in Section 2.2 (`main.tex:62`): Player 1 has a winning
strategy in `𝒢(G', v₀)` iff `G` has a matching covering `V₁`. -/
theorem player1Winning_iff_exists_matching [Finite V] (hG : G.IsBipartiteWith V₁ V₂) :
    Player1HasWinningStrategy (augGraph G V₁) .v₀ ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ V₁ ⊆ M.verts := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let e : Fin (Fintype.card (AugVertex V)) ≃ AugVertex V := (Fintype.equivFin (AugVertex V)).symm
  obtain ⟨⟨A, _, _⟩, _⟩ := thm2 hG e
  constructor
  · intro hP1
    by_cases h₀ : A.σ .v₀ = none
    · exact False.elim (not_both_winning_strategies ⟨hP1, prop1_player2 A h₀⟩)
    · exact prop2_matching hG A h₀
  · rintro ⟨M, hM, hcov⟩
    by_cases h₀ : A.σ .v₀ = none
    · obtain ⟨S, hSV₁, hlt⟩ := prop2_obstruction hG A h₀
      let φ : S → graphNeighborSet G S := fun u ↦
        let w := (hM (hcov (hSV₁ u.2))).choose
        have hw : M.Adj u.1 w := (hM (hcov (hSV₁ u.2))).choose_spec.1
        ⟨w, (mem_graphNeighborSet_of_bipartite hG hSV₁).mpr ⟨u.1, u.2, M.adj_sub hw⟩⟩
      have hφ_inj : Function.Injective φ := by
        intro u₁ u₂ hEq
        have hw₁ : M.Adj u₁.1 (φ u₁).1 := (hM (hcov (hSV₁ u₁.2))).choose_spec.1
        have hw₂ : M.Adj u₂.1 (φ u₂).1 := (hM (hcov (hSV₁ u₂.2))).choose_spec.1
        have hval : (φ u₁).1 = (φ u₂).1 := Subtype.ext_iff.mp hEq
        rw [← hval] at hw₂
        exact Subtype.ext (hM.eq_of_adj_right hw₁ hw₂)
      have hle : S.ncard ≤ (graphNeighborSet G S).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        have _ : Finite S := (Set.toFinite S).to_subtype
        have _ : Finite (graphNeighborSet G S) := (Set.toFinite _).to_subtype
        exact Nat.card_le_card_of_injective φ hφ_inj
      exact False.elim ((not_lt_of_ge hle) hlt)
    · exact prop1_player1 A h₀

end HallTheorem

end Papers.arxiv_2211_00711
