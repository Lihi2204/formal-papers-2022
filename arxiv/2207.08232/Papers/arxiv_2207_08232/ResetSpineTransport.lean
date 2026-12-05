module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.ResetSpineDigraph

/-!
# Symbolic Single-Packet Transport Along the Reset-Spine Digraph

This module defines the single-packet invariant `SinglePacketAt` on `resetSpineDigraph L` and proves
the inductive packet-transport lemmas (`singlePacketAt_step`, `singlePacketAt_reset_two`,
`singlePacketAt_advance_one`, `spineFromZeroSteps_transport`, `reachSpineSteps_from_10`) showing
that moving the dominant packet from spine node `2` to target node `L` takes at least
`reachSpineSteps (L - 2)` steps without modifying `zState L` or `yState L`. This supports the
exponential lower bound counterexample to Theorem 1 and Theorem 2 of Apostolos I. Rikos,
Gabriele Oliva, Christoforos N.
Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with Quantized
Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08232.SinglePacketAt`, `Papers.arxiv_2207_08232.singlePacketAt_def`,
  `Papers.arxiv_2207_08232.singlePacketAt_iff`: single dominant packet invariant on
  `resetSpineDigraph L`.
- `Papers.arxiv_2207_08232.singlePacketAt_step`,
  `Papers.arxiv_2207_08232.singlePacketAt_reset_two`,
  `Papers.arxiv_2207_08232.singlePacketAt_advance_one`: atomic single-step, two-step reset, and
  one-step spine-advance packet transitions.
- `Papers.arxiv_2207_08232.spineFromZeroSteps_transport`,
  `Papers.arxiv_2207_08232.reachSpineSteps_from_10`: inductive exponential packet transport
  recurrences from spine node `0` and from step `10`.

## Source correspondence

- `Paper.tex`:
  - Section V-A, Theorem 1: inductive transport machinery for
    the exponential lower bound.

## Formalization Notes

See `Papers.arxiv_2207_08232.ExponentialLowerBound` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function Relation

section PacketTransport

/-- Concatenate invariance of `(zState v, yState v)` across `n` followed by `m` steps of `f`. -/
theorem iter_unchanged_add {V : Type*} {d : ℕ}
    (f : QuantizedConsensusState V d → QuantizedConsensusState V d) (v : V)
    {n m : ℕ} {x : QuantizedConsensusState V d}
    (hn : ∀ t ≤ n, (f^[t] x).zState v = x.zState v ∧ (f^[t] x).yState v = x.yState v)
    (hm : ∀ t ≤ m, (f^[t] (f^[n] x)).zState v = (f^[n] x).zState v ∧
      (f^[t] (f^[n] x)).yState v = (f^[n] x).yState v) :
    ∀ t ≤ m + n, (f^[t] x).zState v = x.zState v ∧ (f^[t] x).yState v = x.yState v := by
  intro t ht
  by_cases htn : t ≤ n
  · exact hn t htn
  · rw [show t = (t - n) + n by omega, Function.iterate_add_apply]
    have h1 := hm (t - n) (by omega); have h2 := hn n le_rfl
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Invariant describing a single dominant packet `(M, yM)` with `0 < M` in transit along edge
`(u, v)` of `resetSpineDigraph L`, with all node buffers empty and every node's stored state either
strictly below `M` or equal to `(M, yM)`. -/
def SinglePacketAt (L : ℕ) (M : ℤ) (yM : Fin 1 → ℤ)
    (st : QuantizedConsensusState (Fin (L + 3)) 1) (u v : Fin (L + 3)) : Prop :=
  0 < M ∧
    (resetSpineDigraph L).Adj u v ∧
    (∀ j, st.yBuf j = 0) ∧
    (∀ j, st.zBuf j = 0) ∧
    (∀ j i, st.yMsg j i = if j = v ∧ i = u then yM else 0) ∧
    (∀ j i, st.zMsg j i = if j = v ∧ i = u then M else 0) ∧
    (∀ j, st.zState j < M ∨ (st.zState j = M ∧ st.yState j = yM))

/-- Definitional unfolding of `SinglePacketAt`. -/
lemma singlePacketAt_def (L : ℕ) (M : ℤ) (yM : Fin 1 → ℤ)
    (st : QuantizedConsensusState (Fin (L + 3)) 1) (u v : Fin (L + 3)) :
    SinglePacketAt L M yM st u v =
      (0 < M ∧ (resetSpineDigraph L).Adj u v ∧ (∀ j, st.yBuf j = 0) ∧ (∀ j, st.zBuf j = 0) ∧
        (∀ j i, st.yMsg j i = if j = v ∧ i = u then yM else 0) ∧
        (∀ j i, st.zMsg j i = if j = v ∧ i = u then M else 0) ∧
        (∀ j, st.zState j < M ∨ (st.zState j = M ∧ st.yState j = yM))) := by rfl

/-- Characterization of `SinglePacketAt`. -/
@[simp, grind =] theorem singlePacketAt_iff (L : ℕ) (M : ℤ) (yM : Fin 1 → ℤ)
    (st : QuantizedConsensusState (Fin (L + 3)) 1) (u v : Fin (L + 3)) :
    SinglePacketAt L M yM st u v ↔
      0 < M ∧ (resetSpineDigraph L).Adj u v ∧ (∀ j, st.yBuf j = 0) ∧ (∀ j, st.zBuf j = 0) ∧
        (∀ j i, st.yMsg j i = if j = v ∧ i = u then yM else 0) ∧
        (∀ j i, st.zMsg j i = if j = v ∧ i = u then M else 0) ∧
        (∀ j, st.zState j < M ∨ (st.zState j = M ∧ st.yState j = yM)) := by rfl

private lemma singlePacketAt_postReceiveZ {L : ℕ} {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) (j : Fin (L + 3)) :
    alg1PostReceiveZ (resetSpineDigraph L) st j = if j = v then M else 0 := by
  classical
  rw [singlePacketAt_iff] at h
  rcases h with ⟨_, hadj, _, hzBuf, _, hzMsg, _⟩
  rw [alg1PostReceiveZ_def, hzBuf j, zero_add]
  rw [sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j (fun i ↦ st.zMsg j i)
    (fun i hi ↦ by
      rw [hzMsg j i] at hi; split_ifs at hi with hji
      exacts [hji.1 ▸ hji.2 ▸ hadj, absurd rfl hi])]
  simp_rw [hzMsg]; exact sum_ite_one_msg j v u M

private lemma singlePacketAt_postReceiveY {L : ℕ} {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) (j : Fin (L + 3)) :
    alg1PostReceiveY (resetSpineDigraph L) st j = if j = v then yM else 0 := by
  classical
  rw [singlePacketAt_iff] at h
  rcases h with ⟨_, hadj, hyBuf, _, hyMsg, _, _⟩
  rw [alg1PostReceiveY_def, hyBuf j, zero_add]
  rw [sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j (fun i ↦ st.yMsg j i)
    (fun i hi ↦ by
      rw [hyMsg j i] at hi; split_ifs at hi with hji
      exacts [hji.1 ▸ hji.2 ▸ hadj, absurd rfl hi])]
  simp_rw [hyMsg]; exact sum_ite_one_msg j v u yM

private lemma singlePacketAt_fires_iff {L : ℕ} {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) (j : Fin (L + 3)) :
    alg1Fires (resetSpineDigraph L) st j ↔ j = v := by
  have h' := (singlePacketAt_iff L M yM st u v).mp h
  rw [alg1Fires_iff, singlePacketAt_postReceiveZ h j, singlePacketAt_postReceiveY h j]
  by_cases hj : j = v
  · subst hj; simp only [↓reduceIte, iff_true]; refine ⟨h'.1, ?_⟩
    rcases h'.2.2.2.2.2.2 j with hlt | ⟨heq, hy⟩
    · exact eventTriggerPass_of_z_lt _ _ hlt
    · rw [heq, hy]; exact eventTriggerPass_refl _ _
  · simp [hj]

/-- Single step evolution of `SinglePacketAt`: only receiver `v` fires, advancing the packet to
`(v, rr v (st.tr v))` and incrementing `tr v` while preserving all other counters and stored states.
-/
theorem singlePacketAt_step {L : ℕ} (hL : 1 ≤ L) {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let st' := alg1Step G rr st
    let v' := rr v (st.tr v)
    SinglePacketAt L M yM st' v v' ∧
      st'.tr v = st.tr v + 1 ∧
      (∀ j ≠ v, st'.tr j = st.tr j) ∧
      (∀ j ≠ v, st'.zState j = st.zState j ∧ st'.yState j = st.yState j) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  let v' := rr v (st.tr v)
  have h' := (singlePacketAt_iff L M yM st u v).mp h
  have hadj' : G.Adj v v' := (resetSpineOrder L).adj_target
    (outDegree_pos_of_isStronglyConnected (isStronglyConnected_resetSpineDigraph hL) v) _
  obtain ⟨hyB, hzB, hyM, hzM, hzS, hyS, htr⟩ :=
    alg1Step_fields_of_fires_iff G rr st (fun j ↦ j = v) (singlePacketAt_fires_iff h)
  refine ⟨(singlePacketAt_iff L M yM _ v v').mpr
      ⟨h'.1, hadj', fun j ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_, fun j i ↦ ?_, fun j ↦ ?_⟩,
    ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hyB j, singlePacketAt_postReceiveY h j]; split_ifs <;> rfl
  · rw [hzB j, singlePacketAt_postReceiveZ h j]; split_ifs <;> rfl
  · rw [hyM j i]; by_cases hi : i = v
    · subst hi; rw [singlePacketAt_postReceiveY h i]; dsimp [v', rr]; simp
    · simp [hi]
  · rw [hzM j i]; by_cases hi : i = v
    · subst hi; rw [singlePacketAt_postReceiveZ h i]; dsimp [v', rr]; simp
    · simp [hi]
  · rw [hzS j, hyS j]; by_cases hj : j = v
    · subst hj; right; rw [singlePacketAt_postReceiveZ h j, singlePacketAt_postReceiveY h j]; simp
    · simp only [hj, ↓reduceIte]; exact h'.2.2.2.2.2.2 j
  · rw [htr v]; simp
  · rw [htr j]; simp [hj]
  · rw [hzS j, hyS j]; simp [hj]

/-- Two-step reset transition when the dominant packet arrives at spine node `v.1 < L` with
`st.tr v % 3 = 0` or `1`: the packet routes via `L + 1` or `L + 2` back to `0` while keeping
`zState L` and `yState L` unchanged. -/
theorem singlePacketAt_reset_two {L : ℕ} (hL : 1 ≤ L) {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) (hv : v.1 < L)
    (htr : st.tr v % 3 = 0 ∨ st.tr v % 3 = 1) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let st₂ := (alg1Step G rr)^[2] st
    (∃ w, SinglePacketAt L M yM st₂ w 0) ∧
      st₂.tr v = st.tr v + 1 ∧
      (∀ j : Fin (L + 3), j ≠ v → j.1 < L → st₂.tr j = st.tr j) ∧
      (∀ t ≤ 2,
        ((alg1Step G rr)^[t] st).zState ⟨L, by omega⟩ = st.zState ⟨L, by omega⟩ ∧
        ((alg1Step G rr)^[t] st).yState ⟨L, by omega⟩ = st.yState ⟨L, by omega⟩) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  obtain ⟨h1, htr1v, htr1ne, hst1ne⟩ := singlePacketAt_step hL h
  let w := rr v (st.tr v)
  have hw_val : w.1 = L + 1 ∨ w.1 = L + 2 := by
    dsimp [w, rr]; rw [resetSpineOrder_target_spine hv]
    rcases htr with h0 | h1m
    · left; simp [h0]
    · right; simp [h1m]
  have hw_ge : L ≤ w.1 := by omega
  have hw_ne_v : w ≠ v := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hw_ne_L : w ≠ ⟨L, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this; omega
  have hv_ne_L : v ≠ ⟨L, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this; omega
  obtain ⟨h2, _, htr2ne, hst2ne⟩ := singlePacketAt_step hL h1
  have hrrw : rr w ((alg1Step G rr st).tr w) = 0 := resetSpineOrder_target_tail hw_ge _
  change SinglePacketAt L M yM (alg1Step G rr (alg1Step G rr st)) w (rr w _) at h2
  rw [hrrw] at h2
  have hstep2 : (alg1Step G rr)^[2] st = alg1Step G rr (alg1Step G rr st) := rfl
  refine ⟨⟨w, h2⟩, ?_, ?_, ?_⟩
  · rw [hstep2, htr2ne v hw_ne_v.symm, htr1v]
  · intro j hjv hjL
    have hjw : j ≠ w := fun heq ↦ by have := congrArg Fin.val heq; omega
    rw [hstep2, htr2ne j hjw, htr1ne j hjv]
  · intro t ht
    have hst1L := hst1ne ⟨L, by omega⟩ hv_ne_L.symm
    have hst2L := hst2ne ⟨L, by omega⟩ hw_ne_L.symm
    rcases Nat.le_succ_iff.mp ht with ht1 | rfl
    · rcases Nat.le_succ_iff.mp ht1 with ht0 | rfl
      · obtain rfl : t = 0 := by omega
        exact ⟨rfl, rfl⟩
      · exact hst1L
    · rw [hstep2]; exact ⟨hst2L.1.trans hst1L.1, hst2L.2.trans hst1L.2⟩

/-- One-step spine advance when the dominant packet arrives at spine node `v.1 < L` with
`st.tr v % 3 = 2`: the packet advances to `⟨v.1 + 1, _⟩` while keeping `zState L` and `yState L`
unchanged. -/
theorem singlePacketAt_advance_one {L : ℕ} (hL : 1 ≤ L) {M : ℤ} {yM : Fin 1 → ℤ}
    {st : QuantizedConsensusState (Fin (L + 3)) 1} {u v : Fin (L + 3)}
    (h : SinglePacketAt L M yM st u v) (hv : v.1 < L) (htr : st.tr v % 3 = 2) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let st₁ := alg1Step G rr st
    SinglePacketAt L M yM st₁ v ⟨v.1 + 1, by omega⟩ ∧
      st₁.tr v = st.tr v + 1 ∧
      (∀ j ≠ v, st₁.tr j = st.tr j) ∧
      (∀ t ≤ 1,
        ((alg1Step G rr)^[t] st).zState ⟨L, by omega⟩ = st.zState ⟨L, by omega⟩ ∧
        ((alg1Step G rr)^[t] st).yState ⟨L, by omega⟩ = st.yState ⟨L, by omega⟩) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  obtain ⟨h1, htr1v, htr1ne, hst1ne⟩ := singlePacketAt_step hL h
  have hrrv : rr v (st.tr v) = ⟨v.1 + 1, by omega⟩ := by
    dsimp [rr]; rw [resetSpineOrder_target_spine hv]; simp [htr]
  change SinglePacketAt L M yM (alg1Step G rr st) v (rr v (st.tr v)) at h1
  rw [hrrv] at h1
  have hv_ne_L : v ≠ ⟨L, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this; omega
  refine ⟨h1, htr1v, htr1ne, fun t ht ↦ ?_⟩
  rcases Nat.le_succ_iff.mp ht with ht0 | rfl
  · obtain rfl : t = 0 := by omega
    exact ⟨rfl, rfl⟩
  · exact hst1ne ⟨L, by omega⟩ hv_ne_L.symm

/-- Inductive exponential transport from spine node `0` to `k + 1` in `spineFromZeroSteps k`
steps, keeping `zState L` and `yState L` unchanged throughout. -/
theorem spineFromZeroSteps_transport {L : ℕ} (hL : 1 ≤ L) (M : ℤ) (yM : Fin 1 → ℤ) :
    ∀ k : ℕ, (hk : k < L) →
      ∀ (st : QuantizedConsensusState (Fin (L + 3)) 1) (u : Fin (L + 3)),
        SinglePacketAt L M yM st u 0 →
        (∀ j : Fin (L + 3), j.1 ≤ k → st.tr j % 3 = 0) →
        let G := resetSpineDigraph L
        let rr := (resetSpineOrder L).target
        let N := spineFromZeroSteps k
        let st' := (alg1Step G rr)^[N] st
        (∃ u', SinglePacketAt L M yM st' u' ⟨k + 1, by omega⟩) ∧
          (∀ j : Fin (L + 3), j.1 ≤ k → st'.tr j % 3 = 0) ∧
          (∀ j : Fin (L + 3), k < j.1 → j.1 < L → st'.tr j = st.tr j) ∧
          (∀ t ≤ N,
            ((alg1Step G rr)^[t] st).zState ⟨L, by omega⟩ = st.zState ⟨L, by omega⟩ ∧
            ((alg1Step G rr)^[t] st).yState ⟨L, by omega⟩ = st.yState ⟨L, by omega⟩)
  | 0, hk, st, u, h, htr => by
    dsimp only
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    have h0lt : (0 : Fin (L + 3)).1 < L := by simp only [Fin.val_zero]; omega
    obtain ⟨⟨w2, h2⟩, htr20, htr2ne, hL2⟩ :=
      singlePacketAt_reset_two hL h h0lt (.inl (htr 0 (by simp)))
    let st2 := (alg1Step G rr)^[2] st
    have htr20' : st2.tr 0 = st.tr 0 + 1 := htr20
    have h2mod : st2.tr 0 % 3 = 1 := by have := htr 0 (by simp); rw [htr20']; omega
    obtain ⟨⟨w4, h4⟩, htr40, htr4ne, hL4⟩ := singlePacketAt_reset_two hL h2 h0lt (.inr h2mod)
    let st4 := (alg1Step G rr)^[2] st2
    have htr40' : st4.tr 0 = st2.tr 0 + 1 := htr40
    have h4mod : st4.tr 0 % 3 = 2 := by have := htr 0 (by simp); rw [htr40', htr20']; omega
    obtain ⟨h5, htr50, htr5ne, hL5⟩ := singlePacketAt_advance_one hL h4 h0lt h4mod
    have hN : spineFromZeroSteps 0 = 5 := spineFromZeroSteps_zero
    rw [hN]
    have hst5_eq : (alg1Step G rr)^[5] st = alg1Step G rr st4 := by
      change (alg1Step G rr)^[1 + (2 + 2)] st = _
      rw [Function.iterate_add_apply, Function.iterate_add_apply]; rfl
    have h01 : (⟨(0 : Fin (L + 3)).1 + 1, by simp only [Fin.val_zero]; omega⟩ : Fin (L + 3)) =
        ⟨1, by omega⟩ := Fin.ext (by simp)
    rw [h01] at h5
    refine ⟨⟨0, by rw [hst5_eq]; exact h5⟩, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have := htr 0 (by simp)
      rw [hj0, hst5_eq, htr50, htr40', htr20']; omega
    · intro j hj0 hjL
      have hjne : j ≠ 0 := fun heq ↦ by
        have := congrArg Fin.val heq; simp only [Fin.val_zero] at this; omega
      rw [hst5_eq, htr5ne j hjne, htr4ne j hjne hjL, htr2ne j hjne hjL]
    · have h04 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ hL2 hL4
      have h05 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h04 (by
        rw [Function.iterate_add_apply]; exact hL5)
      simpa using h05
  | k + 1, hk, st, u, h, htr => by
    dsimp only
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let S := spineFromZeroSteps k
    let v1 : Fin (L + 3) := ⟨k + 1, by omega⟩
    have hv1_lt : v1.1 < L := by simp only [v1]; omega
    have htr_v1_0 : st.tr v1 % 3 = 0 := htr v1 (by simp [v1])
    obtain ⟨⟨u1, h1⟩, htr1_le, htr1_gt, hL1⟩ :=
      spineFromZeroSteps_transport hL M yM k (by omega) st u h (fun j hj ↦ htr j (by omega))
    let st1 := (alg1Step G rr)^[S] st
    have htr1_v1 : st1.tr v1 % 3 = 0 := by
      have heq := htr1_gt v1 (by simp [v1]) hv1_lt
      change st1.tr v1 = st.tr v1 at heq; rw [heq, htr_v1_0]
    obtain ⟨⟨u2, h2⟩, htr2_v1, htr2_ne, hL2⟩ :=
      singlePacketAt_reset_two hL h1 hv1_lt (.inl htr1_v1)
    let st2 := (alg1Step G rr)^[2] st1
    have htr2_le : ∀ j : Fin (L + 3), j.1 ≤ k → st2.tr j % 3 = 0 := fun j hj ↦ by
      have hjne : j ≠ v1 := fun heq ↦ by have := congrArg Fin.val heq; simp [v1] at this; omega
      rw [htr2_ne j hjne (by omega)]; exact htr1_le j hj
    obtain ⟨⟨u3, h3⟩, htr3_le, htr3_gt, hL3⟩ :=
      spineFromZeroSteps_transport hL M yM k (by omega) st2 u2 h2 htr2_le
    let st3 := (alg1Step G rr)^[S] st2
    have htr3_v1 : st3.tr v1 % 3 = 1 := by
      have heq := htr3_gt v1 (by simp [v1]) hv1_lt
      change st3.tr v1 = st2.tr v1 at heq
      have h2eq : st2.tr v1 = st1.tr v1 + 1 := htr2_v1
      rw [heq, h2eq]; omega
    obtain ⟨⟨u4, h4⟩, htr4_v1, htr4_ne, hL4⟩ :=
      singlePacketAt_reset_two hL h3 hv1_lt (.inr htr3_v1)
    let st4 := (alg1Step G rr)^[2] st3
    have htr4_le : ∀ j : Fin (L + 3), j.1 ≤ k → st4.tr j % 3 = 0 := fun j hj ↦ by
      have hjne : j ≠ v1 := fun heq ↦ by have := congrArg Fin.val heq; simp [v1] at this; omega
      rw [htr4_ne j hjne (by omega)]; exact htr3_le j hj
    obtain ⟨⟨u5, h5⟩, htr5_le, htr5_gt, hL5⟩ :=
      spineFromZeroSteps_transport hL M yM k (by omega) st4 u4 h4 htr4_le
    let st5 := (alg1Step G rr)^[S] st4
    have htr5_v1 : st5.tr v1 % 3 = 2 := by
      have heq := htr5_gt v1 (by simp [v1]) hv1_lt
      change st5.tr v1 = st4.tr v1 at heq
      have h4eq : st4.tr v1 = st3.tr v1 + 1 := htr4_v1
      rw [heq, h4eq]; omega
    obtain ⟨h6, htr6_v1, htr6_ne, hL6⟩ := singlePacketAt_advance_one hL h5 hv1_lt htr5_v1
    let st6 := alg1Step G rr st5
    have hN : spineFromZeroSteps (k + 1) = 3 * S + 5 := spineFromZeroSteps_succ k
    have hst6_eq : (alg1Step G rr)^[3 * S + 5] st = st6 := by
      have hsum : 3 * S + 5 = 1 + (S + (2 + (S + (2 + S)))) := by omega
      rw [hsum, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]; rfl
    rw [hN]
    have h6_eq : (⟨v1.1 + 1, by simp only [v1]; omega⟩ : Fin (L + 3)) =
        ⟨k + 1 + 1, by omega⟩ := Fin.ext (by simp [v1])
    rw [h6_eq] at h6
    refine ⟨⟨v1, by rw [hst6_eq]; exact h6⟩, ?_, ?_, ?_⟩
    · intro j hj
      rw [hst6_eq]
      by_cases hjv : j = v1
      · rw [hjv]; have h6eq : st6.tr v1 = st5.tr v1 + 1 := htr6_v1
        rw [h6eq]; omega
      · have hjk : j.1 ≤ k := by have hne : j.1 ≠ k + 1 := fun h ↦ hjv (Fin.ext h); omega
        change st6.tr j % 3 = 0; rw [htr6_ne j hjv]; exact htr5_le j hjk
    · intro j hjgt hjL
      have hjne : j ≠ v1 := fun heq ↦ by have := congrArg Fin.val heq; simp [v1] at this; omega
      have hjk : k < j.1 := by omega
      rw [hst6_eq]; change st6.tr j = st.tr j
      rw [htr6_ne j hjne, htr5_gt j hjk hjL, htr4_ne j hjne hjL,
        htr3_gt j hjk hjL, htr2_ne j hjne hjL, htr1_gt j hjk hjL]
    · have h02 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ hL1 hL2
      have h03 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h02 (by
        rw [Function.iterate_add_apply]; exact hL3)
      have h04 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h03 (by
        simp only [Function.iterate_add_apply]; exact hL4)
      have h05 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h04 (by
        simp only [Function.iterate_add_apply]; exact hL5)
      have h06 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h05 (by
        simp only [Function.iterate_add_apply]; exact hL6)
      intro t ht; exact h06 t (by omega)

/-- Inductive spine traversal from step `10` (dominant packet at spine node `2`) to node `2 + m`
at step `reachSpineSteps m`, keeping `zState L` and `yState L` unchanged throughout. -/
theorem reachSpineSteps_from_10 {L : ℕ} (hL : 4 ≤ L) (M : ℤ) (yM : Fin 1 → ℤ)
    (st10 : QuantizedConsensusState (Fin (L + 3)) 1) (u10 : Fin (L + 3))
    (h10 : SinglePacketAt L M yM st10 u10 ⟨2, by omega⟩)
    (htr_lt : ∀ j : Fin (L + 3), j.1 < 2 → st10.tr j % 3 = 0)
    (htr_ge : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st10.tr j % 3 = 1) :
    ∀ m : ℕ, (hm : m ≤ L - 2) →
      let G := resetSpineDigraph L
      let rr := (resetSpineOrder L).target
      let st' := (alg1Step G rr)^[reachSpineSteps m - 10] st10
      (∃ u', SinglePacketAt L M yM st' u' ⟨2 + m, by omega⟩) ∧
        (∀ j : Fin (L + 3), j.1 < 2 + m → st'.tr j % 3 = 0) ∧
        (∀ j : Fin (L + 3), 2 + m ≤ j.1 → j.1 < L → st'.tr j % 3 = 1) ∧
        (∀ t ≤ reachSpineSteps m - 10,
          ((alg1Step G rr)^[t] st10).zState ⟨L, by omega⟩ = st10.zState ⟨L, by omega⟩ ∧
          ((alg1Step G rr)^[t] st10).yState ⟨L, by omega⟩ = st10.yState ⟨L, by omega⟩)
  | 0, _ => by
    dsimp only
    rw [reachSpineSteps_zero, show (10 : ℕ) - 10 = 0 from rfl, Function.iterate_zero_apply]
    refine ⟨⟨u10, h10⟩, htr_lt, htr_ge, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := by omega
    exact ⟨rfl, rfl⟩
  | m + 1, hm => by
    dsimp only
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    have h10le : ∀ n, 10 ≤ reachSpineSteps n := fun n ↦ by
      induction n with
      | zero => rw [reachSpineSteps_zero]
      | succ n ih => rw [reachSpineSteps_succ]; omega
    obtain ⟨⟨um, hmP⟩, htrm_lt, htrm_ge, hLm⟩ :=
      reachSpineSteps_from_10 hL M yM st10 u10 h10 htr_lt htr_ge m (by omega)
    let stm := (alg1Step G rr)^[reachSpineSteps m - 10] st10
    let vm : Fin (L + 3) := ⟨2 + m, by omega⟩
    have hvm_lt : vm.1 < L := by simp only [vm]; omega
    have htrm_vm : stm.tr vm % 3 = 1 := htrm_ge vm (by simp [vm]) hvm_lt
    obtain ⟨⟨ur, hr⟩, htrr_vm, htrr_ne, hLr⟩ :=
      singlePacketAt_reset_two (by omega) hmP hvm_lt (.inr htrm_vm)
    let str := (alg1Step G rr)^[2] stm
    have htrr_le : ∀ j : Fin (L + 3), j.1 ≤ m + 1 → str.tr j % 3 = 0 := fun j hj ↦ by
      have hjne : j ≠ vm := fun heq ↦ by have := congrArg Fin.val heq; simp [vm] at this; omega
      rw [htrr_ne j hjne (by omega)]; exact htrm_lt j (by omega)
    obtain ⟨⟨us, hs⟩, htrs_le, htrs_gt, hLs⟩ :=
      spineFromZeroSteps_transport (by omega) M yM (m + 1) (by omega) str ur hr htrr_le
    let sts := (alg1Step G rr)^[spineFromZeroSteps (m + 1)] str
    have htrs_vm : sts.tr vm % 3 = 2 := by
      have heq := htrs_gt vm (by simp only [vm]; omega) hvm_lt
      change sts.tr vm = str.tr vm at heq
      have hreq : str.tr vm = stm.tr vm + 1 := htrr_vm
      rw [heq, hreq]; omega
    have hvm_eq : (⟨m + 1 + 1, by omega⟩ : Fin (L + 3)) = vm := Fin.ext (by simp [vm]; omega)
    rw [hvm_eq] at hs
    obtain ⟨ha, htra_vm, htra_ne, hLa⟩ :=
      singlePacketAt_advance_one (by omega) hs hvm_lt htrs_vm
    let sta := alg1Step G rr sts
    have hstep_diff : reachSpineSteps (m + 1) - 10 =
        1 + (spineFromZeroSteps (m + 1) + (2 + (reachSpineSteps m - 10))) := by
      have h10m := h10le m; rw [reachSpineSteps_succ]; omega
    have hsta_eq : (alg1Step G rr)^[reachSpineSteps (m + 1) - 10] st10 = sta := by
      rw [hstep_diff]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]; rfl
    have ha_eq : (⟨vm.1 + 1, by simp only [vm]; omega⟩ : Fin (L + 3)) =
        ⟨2 + (m + 1), by omega⟩ := Fin.ext (by simp [vm]; omega)
    rw [ha_eq] at ha
    refine ⟨⟨vm, by rw [hsta_eq]; exact ha⟩, ?_, ?_, ?_⟩
    · intro j hj
      rw [hsta_eq]
      by_cases hjv : j = vm
      · rw [hjv]; have haeq : sta.tr vm = sts.tr vm + 1 := htra_vm
        rw [haeq]; omega
      · have hjlt : j.1 < 2 + m := by
          have hne : j.1 ≠ 2 + m := fun heq ↦ hjv (Fin.ext heq); omega
        change sta.tr j % 3 = 0; rw [htra_ne j hjv]; exact htrs_le j (by omega)
    · intro j hjge hjL
      have hjne : j ≠ vm := fun heq ↦ by have := congrArg Fin.val heq; simp [vm] at this; omega
      have hjm : m + 1 < j.1 := by omega
      rw [hsta_eq]; change sta.tr j % 3 = 1
      rw [htra_ne j hjne, htrs_gt j hjm hjL, htrr_ne j hjne hjL]
      exact htrm_ge j (by omega) hjL
    · have h02 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ hLm hLr
      have h03 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h02 (by
        rw [Function.iterate_add_apply]; exact hLs)
      have h04 := iter_unchanged_add (alg1Step G rr) ⟨L, by omega⟩ h03 (by
        simp only [Function.iterate_add_apply]; exact hLa)
      intro t ht; exact h04 t (by rw [← hstep_diff]; exact ht)

end PacketTransport

end Papers.arxiv_2207_08232
