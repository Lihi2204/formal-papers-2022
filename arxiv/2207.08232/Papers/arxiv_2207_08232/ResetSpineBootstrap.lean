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

public import Papers.arxiv_2207_08232.ResetSpineTransport

/-!
# Bootstrap Phase Analysis on the Reset-Spine Digraph

This module analyzes the first `10` synchronization steps (`bootstrap_weighted_phase0_to_10`,
factored through phases `0 → 2`, `2 → 5`, and `5 → 10`) and combines them with
`reachSpineSteps_from_10` to prove `weighted_zState_final_unchanged_le_reachSpineSteps` on
`resetSpineDigraph L` (`4 ≤ L`) under standard Lean axioms, supporting the exponential lower
bound counterexample to Theorem 1 and Theorem 2 of Apostolos I. Rikos, Gabriele Oliva,
Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering
with Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`).

## Main declarations

- `Papers.arxiv_2207_08232.weighted_zState_final_unchanged_le_reachSpineSteps`: invariance of
  `(zState L, yState L)` across all steps `t ≤ reachSpineSteps (L - 2)` for weighted Algorithm 1
  runs on `resetSpineDigraph L` (`4 ≤ L`).

## Source correspondence

- `Paper.tex`:
  - Section V-A, Theorem 1 and Section V-B, Theorem 2: bootstrap phase and target-node
    invariance up to
    `reachSpineSteps (L - 2)`.

## Formalization Notes

See `Papers.arxiv_2207_08232.ExponentialLowerBound` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function Relation

section BootstrapHelpers

private lemma sum_fin_add_three {M : Type*} [AddCommMonoid M] (L : ℕ) (f : Fin (L + 3) → M) :
    ∑ i : Fin (L + 3), f i =
      (∑ i : Fin L, f (Fin.castAdd 3 i)) +
        (f ⟨L, by omega⟩ + f ⟨L + 1, by omega⟩ + f ⟨L + 2, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_three]; simp [Fin.natAdd]

private lemma sum_ite_two_msg {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    {a b : V} (hab : a ≠ b) (j u1 u2 : V) (c1 c2 : M) :
    (∑ i : V, if j = a ∧ i = u1 then c1 else if j = b ∧ i = u2 then c2 else 0) =
      if j = a then c1 else if j = b then c2 else 0 := by
  have hsplit : ∀ i : V,
      (if j = a ∧ i = u1 then c1 else if j = b ∧ i = u2 then c2 else 0) =
        (if j = a ∧ i = u1 then c1 else 0) + (if j = b ∧ i = u2 then c2 else 0) := fun i ↦ by
    by_cases ha : j = a
    · subst ha; simp [hab]
    · by_cases hb : j = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ite_one_msg]
  by_cases ha : j = a
  · subst ha; simp [hab]
  · by_cases hb : j = b
    · subst hb; simp [hab.symm]
    · simp [ha, hb]

private lemma postReceiveZ_two_msg {L : ℕ} (st : QuantizedConsensusState (Fin (L + 3)) 1)
    {a b u1 u2 : Fin (L + 3)} (hab : a ≠ b) (c1 c2 : ℤ) (hzBuf : ∀ j, st.zBuf j = 0)
    (h1 : (resetSpineDigraph L).Adj u1 a) (h2 : (resetSpineDigraph L).Adj u2 b)
    (hmsg : ∀ j i, st.zMsg j i =
      if j = a ∧ i = u1 then c1 else if j = b ∧ i = u2 then c2 else 0)
    (j : Fin (L + 3)) :
    alg1PostReceiveZ (resetSpineDigraph L) st j =
      if j = a then c1 else if j = b then c2 else 0 := by
  classical
  rw [alg1PostReceiveZ_def, hzBuf j, zero_add,
    sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j _ (fun i hi ↦ by
      rw [hmsg j i] at hi; split_ifs at hi with hc1 hc2
      exacts [hc1.1 ▸ hc1.2 ▸ h1, hc2.1 ▸ hc2.2 ▸ h2, absurd rfl hi])]
  simp_rw [hmsg]; exact sum_ite_two_msg hab j u1 u2 c1 c2

private lemma postReceiveY_two_msg {L : ℕ} (st : QuantizedConsensusState (Fin (L + 3)) 1)
    {a b u1 u2 : Fin (L + 3)} (hab : a ≠ b) (y1 y2 : Fin 1 → ℤ) (hyBuf : ∀ j, st.yBuf j = 0)
    (h1 : (resetSpineDigraph L).Adj u1 a) (h2 : (resetSpineDigraph L).Adj u2 b)
    (hmsg : ∀ j i, st.yMsg j i =
      if j = a ∧ i = u1 then y1 else if j = b ∧ i = u2 then y2 else 0)
    (j : Fin (L + 3)) :
    alg1PostReceiveY (resetSpineDigraph L) st j =
      if j = a then y1 else if j = b then y2 else 0 := by
  classical
  rw [alg1PostReceiveY_def, hyBuf j, zero_add,
    sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j _ (fun i hi ↦ by
      rw [hmsg j i] at hi; split_ifs at hi with hc1 hc2
      exacts [hc1.1 ▸ hc1.2 ▸ h1, hc2.1 ▸ hc2.2 ▸ h2, absurd rfl hi])]
  simp_rw [hmsg]; exact sum_ite_two_msg hab j u1 u2 y1 y2

private lemma postReceiveZ_one_buf_msg {L : ℕ} (st : QuantizedConsensusState (Fin (L + 3)) 1)
    {b a u : Fin (L + 3)} (cb ca : ℤ) (hzBuf : ∀ j, st.zBuf j = if j = b then cb else 0)
    (h : (resetSpineDigraph L).Adj u a)
    (hmsg : ∀ j i, st.zMsg j i = if j = a ∧ i = u then ca else 0) (j : Fin (L + 3)) :
    alg1PostReceiveZ (resetSpineDigraph L) st j =
      (if j = b then cb else 0) + (if j = a then ca else 0) := by
  classical
  rw [alg1PostReceiveZ_def, hzBuf j,
    sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j _ (fun i hi ↦ by
      rw [hmsg j i] at hi; split_ifs at hi with hc
      exacts [hc.1 ▸ hc.2 ▸ h, absurd rfl hi])]
  simp_rw [hmsg, sum_ite_one_msg]

private lemma postReceiveY_one_buf_msg {L : ℕ} (st : QuantizedConsensusState (Fin (L + 3)) 1)
    {b a u : Fin (L + 3)} (yb ya : Fin 1 → ℤ)
    (hyBuf : ∀ j, st.yBuf j = if j = b then yb else 0) (h : (resetSpineDigraph L).Adj u a)
    (hmsg : ∀ j i, st.yMsg j i = if j = a ∧ i = u then ya else 0) (j : Fin (L + 3)) :
    alg1PostReceiveY (resetSpineDigraph L) st j =
      (if j = b then yb else 0) + (if j = a then ya else 0) := by
  classical
  rw [alg1PostReceiveY_def, hyBuf j,
    sum_inNeighborSet_eq_sum_univ_of_adj (resetSpineDigraph L) j _ (fun i hi ↦ by
      rw [hmsg j i] at hi; split_ifs at hi with hc
      exacts [hc.1 ▸ hc.2 ▸ h, absurd rfl hi])]
  simp_rw [hmsg, sum_ite_one_msg]

private lemma two_sender_step_fields {L : ℕ} (rr : Fin (L + 3) → ℕ → Fin (L + 3))
    (st : QuantizedConsensusState (Fin (L + 3)) 1) {a b ta tb : Fin (L + 3)}
    (hab : a ≠ b) (ca cb : ℤ) (ya yb : Fin 1 → ℤ)
    (hsumZ : ∀ j, alg1PostReceiveZ (resetSpineDigraph L) st j =
      if j = a then ca else if j = b then cb else 0)
    (hsumY : ∀ j, alg1PostReceiveY (resetSpineDigraph L) st j =
      if j = a then ya else if j = b then yb else 0)
    (hf : ∀ j, alg1Fires (resetSpineDigraph L) st j ↔ j = a ∨ j = b)
    (hta : rr a (st.tr a) = ta) (htb : rr b (st.tr b) = tb) :
    let st' := alg1Step (resetSpineDigraph L) rr st
    (∀ j, st'.yBuf j = 0) ∧ (∀ j, st'.zBuf j = 0) ∧
      (∀ j i, st'.yMsg j i =
        if j = ta ∧ i = a then ya else if j = tb ∧ i = b then yb else 0) ∧
      (∀ j i, st'.zMsg j i =
        if j = ta ∧ i = a then ca else if j = tb ∧ i = b then cb else 0) ∧
      st'.zState a = ca ∧ st'.zState b = cb ∧
      (∀ j, j ≠ a → j ≠ b → st'.zState j = st.zState j ∧ st'.yState j = st.yState j) ∧
      st'.tr a = st.tr a + 1 ∧ st'.tr b = st.tr b + 1 ∧
      (∀ j, j ≠ a → j ≠ b → st'.tr j = st.tr j) := by
  dsimp only
  obtain ⟨hyB, hzB, hyM, hzM, hzS, hyS, htr⟩ :=
    alg1Step_fields_of_fires_iff (resetSpineDigraph L) rr st (fun j ↦ j = a ∨ j = b) hf
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_, fun j i ↦ ?_, ?_, ?_, fun j hja hjb ↦ ?_,
    ?_, ?_, fun j hja hjb ↦ ?_⟩
  · rw [hyB j, hsumY j]; by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb]
  · rw [hzB j, hsumZ j]; by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb]
  · rw [hyM j i]; by_cases ha : i = a
    · subst ha; rw [hsumY i, hta]; by_cases hj : j = ta <;> simp [hj, hab]
    · by_cases hb : i = b
      · subst hb; rw [hsumY i, htb]; by_cases hj : j = tb <;> simp [hj, ha]
      · simp [ha, hb]
  · rw [hzM j i]; by_cases ha : i = a
    · subst ha; rw [hsumZ i, hta]; by_cases hj : j = ta <;> simp [hj, hab]
    · by_cases hb : i = b
      · subst hb; rw [hsumZ i, htb]; by_cases hj : j = tb <;> simp [hj, ha]
      · simp [ha, hb]
  · rw [hzS a, hsumZ a]; simp
  · rw [hzS b, hsumZ b]; simp [hab.symm]
  · rw [hzS j, hyS j]; simp [hja, hjb]
  · rw [htr a]; simp
  · rw [htr b]; simp
  · rw [htr j]; simp [hja, hjb]

private lemma one_sender_step_fields {L : ℕ} (rr : Fin (L + 3) → ℕ → Fin (L + 3))
    (st : QuantizedConsensusState (Fin (L + 3)) 1) {v b tv : Fin (L + 3)}
    (hbv : b ≠ v) (cv cb : ℤ) (yv yb : Fin 1 → ℤ)
    (hsumZ : ∀ j, alg1PostReceiveZ (resetSpineDigraph L) st j =
      if j = v then cv else if j = b then cb else 0)
    (hsumY : ∀ j, alg1PostReceiveY (resetSpineDigraph L) st j =
      if j = v then yv else if j = b then yb else 0)
    (hf : ∀ j, alg1Fires (resetSpineDigraph L) st j ↔ j = v) (htv : rr v (st.tr v) = tv) :
    let st' := alg1Step (resetSpineDigraph L) rr st
    (∀ j, st'.yBuf j = if j = b then yb else 0) ∧
      (∀ j, st'.zBuf j = if j = b then cb else 0) ∧
      (∀ j i, st'.yMsg j i = if j = tv ∧ i = v then yv else 0) ∧
      (∀ j i, st'.zMsg j i = if j = tv ∧ i = v then cv else 0) ∧
      st'.zState v = cv ∧ st'.yState v = yv ∧
      (∀ j ≠ v, st'.zState j = st.zState j ∧ st'.yState j = st.yState j) ∧
      st'.tr v = st.tr v + 1 ∧ (∀ j ≠ v, st'.tr j = st.tr j) := by
  dsimp only
  obtain ⟨hyB, hzB, hyM, hzM, hzS, hyS, htr⟩ :=
    alg1Step_fields_of_fires_iff (resetSpineDigraph L) rr st (fun j ↦ j = v) hf
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_, fun j i ↦ ?_, ?_, ?_, fun j hj ↦ ?_,
    ?_, fun j hj ↦ ?_⟩
  · rw [hyB j, hsumY j]; by_cases hjv : j = v
    · subst hjv; simp [hbv.symm]
    · simp [hjv]
  · rw [hzB j, hsumZ j]; by_cases hjv : j = v
    · subst hjv; simp [hbv.symm]
    · simp [hjv]
  · rw [hyM j i]; by_cases hi : i = v
    · subst hi; rw [hsumY i, htv]; simp
    · simp [hi]
  · rw [hzM j i]; by_cases hi : i = v
    · subst hi; rw [hsumZ i, htv]; simp
    · simp [hi]
  · rw [hzS v, hsumZ v]; simp
  · rw [hyS v, hsumY v]; simp
  · rw [hzS j, hyS j]; simp [hj]
  · rw [htr v]; simp
  · rw [htr j]; simp [hj]

end BootstrapHelpers

section BootstrapPhases

private lemma bootstrap_phase0_to_2 {L : ℕ} (hL : 4 ≤ L)
    (y₀ : Fin (L + 3) → Fin 1 → ℤ) (z₀ : Fin (L + 3) → ℤ)
    (hz_spine : ∀ j : Fin (L + 3), j.1 ≠ L → z₀ j = 1)
    (hzL_nn : 0 ≤ z₀ ⟨L, by omega⟩) (hzL_le : z₀ ⟨L, by omega⟩ ≤ 1)
    (hy_spine : ∀ j : Fin (L + 3), j.1 < L → y₀ j = y₀ 0) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let vL : Fin (L + 3) := ⟨L, by omega⟩
    let r0 : Fin (L + 3) := ⟨L + 1, by omega⟩
    let r1 : Fin (L + 3) := ⟨L + 2, by omega⟩
    let v1 : Fin (L + 3) := ⟨1, by omega⟩
    let zA : ℤ := z₀ vL + 2
    let yA : Fin 1 → ℤ := (if 0 < z₀ vL then y₀ vL else 0) + y₀ r0 + y₀ r1
    let yB : Fin 1 → ℤ := (L : ℤ) • y₀ 0
    let st1 := alg1WeightedRun G rr y₀ z₀ 1
    let st2 := alg1WeightedRun G rr y₀ z₀ 2
    (∀ j, st2.yBuf j = 0) ∧ (∀ j, st2.zBuf j = 0) ∧
      (∀ j i, st2.yMsg j i = if j = 0 ∧ i = r1 then yA else if j = v1 ∧ i = 0 then yB else 0) ∧
      (∀ j i, st2.zMsg j i =
        if j = 0 ∧ i = r1 then zA else if j = v1 ∧ i = 0 then (L : ℤ) else 0) ∧
      st2.zState r1 = zA ∧ st2.zState 0 = (L : ℤ) ∧ st2.zState r0 = (L : ℤ) ∧
      st2.zState v1 = 1 ∧ (∀ j, j ≠ 0 → j ≠ r0 → j ≠ r1 → st2.zState j ≤ 1) ∧
      st2.tr 0 = 3 ∧ st2.tr v1 = 1 ∧ st2.tr r0 = 2 ∧ st2.tr r1 = 2 ∧
      (∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st2.tr j = 1) ∧
      (st1.zState vL = z₀ vL ∧ st1.yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (st2.zState vL = z₀ vL ∧ st2.yState vL = if 0 < z₀ vL then y₀ vL else 0) := by
  classical
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  let vL : Fin (L + 3) := ⟨L, by omega⟩
  let r0 : Fin (L + 3) := ⟨L + 1, by omega⟩
  let r1 : Fin (L + 3) := ⟨L + 2, by omega⟩
  let v1 : Fin (L + 3) := ⟨1, by omega⟩
  let st0 := alg1WeightedInit rr y₀ z₀
  let zA : ℤ := z₀ vL + 2
  let yA : Fin 1 → ℤ := (if 0 < z₀ vL then y₀ vL else 0) + y₀ r0 + y₀ r1
  let yB : Fin 1 → ℤ := (L : ℤ) • y₀ 0
  have hzL_nn : 0 ≤ z₀ vL := hzL_nn
  have hzL_le : z₀ vL ≤ 1 := hzL_le
  have hz_r0 : z₀ r0 = 1 := hz_spine r0 (by simp [r0])
  have hz_r1 : z₀ r1 = 1 := hz_spine r1 (by simp [r1])
  have hz_0 : z₀ 0 = 1 := hz_spine 0 (by simp only [Fin.val_zero]; omega)
  have hz_1 : z₀ v1 = 1 := hz_spine v1 (by simp only [v1]; omega)
  have hAdj_0_r1 : G.Adj 0 r1 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff (by simp only [Fin.val_zero]; omega)]
    exact .inr (.inl rfl)
  have hAdj_r0_0 : G.Adj r0 0 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_tail_iff (by simp [r0])]; rfl
  have h0_ne_r0 : (0 : Fin (L + 3)) ≠ r0 := fun h ↦ by
    have := congrArg Fin.val h; simp [r0] at this
  have h0_ne_r1 : (0 : Fin (L + 3)) ≠ r1 := fun h ↦ by
    have := congrArg Fin.val h; simp [r1] at this
  have h1_ne_0 : v1 ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [v1] at this
  have h1_ne_r0 : v1 ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [v1, r0] at this; omega
  have h1_ne_r1 : v1 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [v1, r1] at this
  have hr1_ne_r0 : r1 ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r0] at this
  have hL_ne_0 : vL ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [vL] at this; omega
  have hL_ne_r0 : vL ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [vL, r0] at this
  have hL_ne_r1 : vL ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [vL, r1] at this
  -- Step 0 -> 1
  have hsum_z0 : ∀ j, alg1PostReceiveZ G st0 j =
      if j = r0 then (L : ℤ) else if j = 0 then zA else 0 := fun j ↦ by
    rw [alg1PostReceiveZ_def, alg1WeightedInit_zBuf, zero_add,
      sum_inNeighborSet_eq_sum_univ_of_adj G j _ (fun i hi ↦ by
        simp only [st0, alg1WeightedInit_zMsg] at hi; split_ifs at hi with hc
        · exact hc.2 ▸ (resetSpineOrder L).adj_target
            (outDegree_pos_of_isStronglyConnected
              (isStronglyConnected_resetSpineDigraph (by omega)) i) 0
        · exact absurd rfl hi)]
    simp only [st0, alg1WeightedInit_zMsg]; rw [sum_fin_add_three]
    have hsp : ∀ i : Fin L,
        (if 0 < z₀ (Fin.castAdd 3 i) ∧ rr (Fin.castAdd 3 i) 0 = j
          then z₀ (Fin.castAdd 3 i) else 0) = if j = r0 then 1 else 0 := fun i ↦ by
      have hiL : (Fin.castAdd 3 i).1 < L := by simp
      have hrr : rr (Fin.castAdd 3 i) 0 = r0 := by
        dsimp [rr]; rw [resetSpineOrder_target_spine hiL]; rfl
      rw [hz_spine _ (by simp only [Fin.val_castAdd]; omega), hrr]
      by_cases hj : j = r0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have htL : (if 0 < z₀ vL ∧ rr vL 0 = j then z₀ vL else 0) =
        if j = 0 then z₀ vL else 0 := by
      have hrr : rr vL 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [vL]) 0
      rw [hrr]; by_cases hj : j = 0
      · subst hj; simp only [and_true, ↓reduceIte]; split_ifs with hp
        · rfl
        · omega
      · simp [hj, Ne.symm hj]
    have htr0 : (if 0 < z₀ r0 ∧ rr r0 0 = j then z₀ r0 else 0) = if j = 0 then 1 else 0 := by
      have hrr : rr r0 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r0]) 0
      rw [hz_r0, hrr]; by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have htr1 : (if 0 < z₀ r1 ∧ rr r1 0 = j then z₀ r1 else 0) = if j = 0 then 1 else 0 := by
      have hrr : rr r1 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r1]) 0
      rw [hz_r1, hrr]; by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    simp_rw [hsp]
    change _ + ((if 0 < z₀ vL ∧ rr vL 0 = j then z₀ vL else 0) +
        (if 0 < z₀ r0 ∧ rr r0 0 = j then z₀ r0 else 0) +
        (if 0 < z₀ r1 ∧ rr r1 0 = j then z₀ r1 else 0)) = _
    rw [htL, htr0, htr1]
    by_cases hjr0 : j = r0
    · subst hjr0; simp [h0_ne_r0.symm]
    · by_cases hj0 : j = 0
      · subst hj0; simp [hjr0, zA]; ring
      · simp [hjr0, hj0]
  have hsum_y0 : ∀ j, alg1PostReceiveY G st0 j =
      if j = r0 then yB else if j = 0 then yA else 0 := fun j ↦ by
    rw [alg1PostReceiveY_def, alg1WeightedInit_yBuf, zero_add,
      sum_inNeighborSet_eq_sum_univ_of_adj G j _ (fun i hi ↦ by
        simp only [st0, alg1WeightedInit_yMsg] at hi; split_ifs at hi with hc
        · exact hc.2 ▸ (resetSpineOrder L).adj_target
            (outDegree_pos_of_isStronglyConnected
              (isStronglyConnected_resetSpineDigraph (by omega)) i) 0
        · exact absurd rfl hi)]
    simp only [st0, alg1WeightedInit_yMsg]; rw [sum_fin_add_three]
    have hsp : ∀ i : Fin L,
        (if 0 < z₀ (Fin.castAdd 3 i) ∧ rr (Fin.castAdd 3 i) 0 = j
          then y₀ (Fin.castAdd 3 i) else 0) = if j = r0 then y₀ 0 else 0 := fun i ↦ by
      have hiL : (Fin.castAdd 3 i).1 < L := by simp
      have hrr : rr (Fin.castAdd 3 i) 0 = r0 := by
        dsimp [rr]; rw [resetSpineOrder_target_spine hiL]; rfl
      rw [hz_spine _ (by simp only [Fin.val_castAdd]; omega), hrr, hy_spine _ hiL]
      by_cases hj : j = r0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have htL : (if 0 < z₀ vL ∧ rr vL 0 = j then y₀ vL else 0) =
        if j = 0 then (if 0 < z₀ vL then y₀ vL else 0) else 0 := by
      have hrr : rr vL 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [vL]) 0
      rw [hrr]; by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have htr0 : (if 0 < z₀ r0 ∧ rr r0 0 = j then y₀ r0 else 0) =
        if j = 0 then y₀ r0 else 0 := by
      have hrr : rr r0 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r0]) 0
      rw [hz_r0, hrr]; by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have htr1 : (if 0 < z₀ r1 ∧ rr r1 0 = j then y₀ r1 else 0) =
        if j = 0 then y₀ r1 else 0 := by
      have hrr : rr r1 0 = 0 := by dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r1]) 0
      rw [hz_r1, hrr]; by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    simp_rw [hsp]
    change _ + ((if 0 < z₀ vL ∧ rr vL 0 = j then y₀ vL else 0) +
        (if 0 < z₀ r0 ∧ rr r0 0 = j then y₀ r0 else 0) +
        (if 0 < z₀ r1 ∧ rr r1 0 = j then y₀ r1 else 0)) = _
    rw [htL, htr0, htr1]
    by_cases hjr0 : j = r0
    · subst hjr0; simp [h0_ne_r0.symm, yB, Finset.sum_const, nsmul_eq_mul]
    · by_cases hj0 : j = 0
      · subst hj0; simp [hjr0, yA, add_assoc]
      · simp [hjr0, hj0]
  have hf0 : ∀ j, alg1Fires G st0 j ↔ j = r0 ∨ j = 0 := fun j ↦ by
    rw [alg1Fires_iff, hsum_z0 j]
    by_cases hjr0 : j = r0
    · subst hjr0; simp only [↓reduceIte, true_or, iff_true]
      exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by
        dsimp [st0]; rw [alg1WeightedInit_zState, hz_r0]; simp; omega)⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [h0_ne_r0, ↓reduceIte, or_true, iff_true]
        exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by
          dsimp [st0]; rw [alg1WeightedInit_zState, hz_0]; simp [zA]; omega)⟩
      · simp [hjr0, hj0]
  have hrr0_r0 : rr r0 (st0.tr r0) = 0 := by
    dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r0]) _
  have hrr0_0 : rr 0 (st0.tr 0) = r1 := by
    dsimp [rr, st0]
    rw [alg1WeightedInit_tr, hz_0, ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h,
      resetSpineOrder_target_spine (by simp only [Fin.val_zero]; omega)]; rfl
  obtain ⟨hst1_yBuf, hst1_zBuf, hst1_yMsg, hst1_zMsg, hst1_zr0, hst1_z0, hst1_ne,
      hst1_trr0, hst1_tr0, hst1_trne⟩ :=
    two_sender_step_fields rr st0 h0_ne_r0.symm L zA yB yA hsum_z0 hsum_y0 hf0 hrr0_r0 hrr0_0
  let st1 := alg1Step G rr st0
  have hst1_eq : alg1WeightedRun G rr y₀ z₀ 1 = st1 := by
    rw [alg1WeightedRun_succ, alg1WeightedRun_zero]
  have hst1_zother : ∀ j, j ≠ 0 → j ≠ r0 → st1.zState j ≤ 1 := fun j hj0 hjr0 ↦ by
    rw [(hst1_ne j hjr0 hj0).1]; simp only [st0, alg1WeightedInit_zState]
    by_cases hjL : j = vL
    · subst hjL; split_ifs <;> omega
    · rw [hz_spine j (fun h ↦ hjL (Fin.ext h))]; simp
  have hst1_zL : st1.zState vL = z₀ vL ∧ st1.yState vL = if 0 < z₀ vL then y₀ vL else 0 := by
    obtain ⟨hz, hy⟩ := hst1_ne vL hL_ne_r0 hL_ne_0
    simp only [st0, alg1WeightedInit_zState, alg1WeightedInit_yState] at hz hy
    refine ⟨?_, hy⟩
    split_ifs at hz with hp
    · exact hz
    · rw [hz]; omega
  have hst1_tr0' : st1.tr 0 = 2 := by
    rw [show st1.tr 0 = st0.tr 0 + 1 from hst1_tr0]; simp [st0, alg1WeightedInit_tr, hz_0]
  have hst1_trr0' : st1.tr r0 = 2 := by
    rw [show st1.tr r0 = st0.tr r0 + 1 from hst1_trr0]; simp [st0, alg1WeightedInit_tr, hz_r0]
  have hst1_tr1 : st1.tr v1 = 1 :=
    (hst1_trne v1 h1_ne_r0 h1_ne_0).trans (by simp [st0, alg1WeightedInit_tr, hz_1])
  have hst1_trr1 : st1.tr r1 = 1 :=
    (hst1_trne r1 hr1_ne_r0 h0_ne_r1.symm).trans (by simp [st0, alg1WeightedInit_tr, hz_r1])
  have hst1_z1 : st1.zState v1 = 1 :=
    (hst1_ne v1 h1_ne_r0 h1_ne_0).1.trans (by simp [st0, alg1WeightedInit_zState, hz_1])
  have hst1_zr1 : st1.zState r1 = 1 :=
    (hst1_ne r1 hr1_ne_r0 h0_ne_r1.symm).1.trans (by simp [st0, alg1WeightedInit_zState, hz_r1])
  have hst1_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st1.tr j = 1 := fun j hj2 hjL ↦ by
    have hjr0 : j ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [r0] at this; omega
    have hj0 : j ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    exact (hst1_trne j hjr0 hj0).trans
      (by simp [st0, alg1WeightedInit_tr, hz_spine j (by omega)])
  -- Step 1 -> 2
  have hsum_z1 : ∀ j, alg1PostReceiveZ G st1 j =
      if j = r1 then zA else if j = 0 then (L : ℤ) else 0 := fun j ↦ by
    have h1 := postReceiveZ_two_msg st1 h0_ne_r1 L zA hst1_zBuf hAdj_r0_0 hAdj_0_r1 hst1_zMsg j
    rw [h1]; by_cases hj0 : j = 0 <;> by_cases hjr1 : j = r1 <;>
      simp [hj0, hjr1, h0_ne_r1, h0_ne_r1.symm]
  have hsum_y1 : ∀ j, alg1PostReceiveY G st1 j =
      if j = r1 then yA else if j = 0 then yB else 0 := fun j ↦ by
    have h1 := postReceiveY_two_msg st1 h0_ne_r1 yB yA hst1_yBuf hAdj_r0_0 hAdj_0_r1 hst1_yMsg j
    rw [h1]; by_cases hj0 : j = 0 <;> by_cases hjr1 : j = r1 <;>
      simp [hj0, hjr1, h0_ne_r1, h0_ne_r1.symm]
  have hf1 : ∀ j, alg1Fires G st1 j ↔ j = r1 ∨ j = 0 := fun j ↦ by
    rw [alg1Fires_iff, hsum_z1 j]
    by_cases hjr1 : j = r1
    · subst hjr1; simp only [↓reduceIte, true_or, iff_true]
      exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by rw [hst1_zr1]; omega)⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [h0_ne_r1, ↓reduceIte, or_true, iff_true]
        exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by rw [hst1_z0]; omega)⟩
      · simp [hjr1, hj0]
  have hrr1_0 : rr 0 (st1.tr 0) = v1 := by
    dsimp [rr]
    rw [resetSpineOrder_target_spine (by simp only [Fin.val_zero]; omega), hst1_tr0']; rfl
  have hrr1_r1 : rr r1 (st1.tr r1) = 0 := by
    dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r1]) _
  obtain ⟨hst2_yBuf, hst2_zBuf, hst2_yMsg, hst2_zMsg, hst2_zr1, hst2_z0, hst2_ne,
      hst2_trr1, hst2_tr0, hst2_trne⟩ :=
    two_sender_step_fields rr st1 h0_ne_r1.symm zA L yA yB hsum_z1 hsum_y1 hf1 hrr1_r1 hrr1_0
  let st2 := alg1Step G rr st1
  have hst2_eq : alg1WeightedRun G rr y₀ z₀ 2 = st2 := by rw [alg1WeightedRun_succ, hst1_eq]
  have hst2_zr0 : st2.zState r0 = L := (hst2_ne r0 hr1_ne_r0.symm h0_ne_r0.symm).1.trans hst1_zr0
  have hst2_z1 : st2.zState v1 = 1 := (hst2_ne v1 h1_ne_r1 h1_ne_0).1.trans hst1_z1
  have hst2_zL : st2.zState vL = z₀ vL ∧ st2.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := hst2_ne vL hL_ne_r1 hL_ne_0; ⟨h.1.trans hst1_zL.1, h.2.trans hst1_zL.2⟩
  have hst2_zother : ∀ j, j ≠ 0 → j ≠ r0 → j ≠ r1 → st2.zState j ≤ 1 := by
    intro j hj0 hjr0 hjr1
    rw [(hst2_ne j hjr1 hj0).1]; exact hst1_zother j hj0 hjr0
  have hst2_tr0' : st2.tr 0 = 3 := by rw [show st2.tr 0 = st1.tr 0 + 1 from hst2_tr0, hst1_tr0']
  have hst2_tr1 : st2.tr v1 = 1 := (hst2_trne v1 h1_ne_r1 h1_ne_0).trans hst1_tr1
  have hst2_trr0 : st2.tr r0 = 2 := (hst2_trne r0 hr1_ne_r0.symm h0_ne_r0.symm).trans hst1_trr0'
  have hst2_trr1' : st2.tr r1 = 2 := by
    rw [show st2.tr r1 = st1.tr r1 + 1 from hst2_trr1, hst1_trr1]
  have hst2_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st2.tr j = 1 := fun j hj2 hjL ↦ by
    have hjr1 : j ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r1] at this; omega
    have hj0 : j ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    exact (hst2_trne j hjr1 hj0).trans (hst1_trmid j hj2 hjL)
  rw [hst1_eq, hst2_eq]
  exact ⟨hst2_yBuf, hst2_zBuf, hst2_yMsg, hst2_zMsg, hst2_zr1, hst2_z0, hst2_zr0, hst2_z1,
    hst2_zother, hst2_tr0', hst2_tr1, hst2_trr0, hst2_trr1', hst2_trmid, hst1_zL, hst2_zL⟩

private lemma bootstrap_phase2_to_5 {L : ℕ} (hL : 4 ≤ L)
    (y₀ : Fin (L + 3) → Fin 1 → ℤ) (z₀ : Fin (L + 3) → ℤ)
    (hzL_nn : 0 ≤ z₀ ⟨L, by omega⟩) (hzL_le : z₀ ⟨L, by omega⟩ ≤ 1)
    (st2 : QuantizedConsensusState (Fin (L + 3)) 1)
    (hst2_yBuf : ∀ j, st2.yBuf j = 0) (hst2_zBuf : ∀ j, st2.zBuf j = 0)
    (hst2_yMsg : ∀ j i, st2.yMsg j i =
      if j = 0 ∧ i = ⟨L + 2, by omega⟩
      then (if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) +
        y₀ ⟨L + 1, by omega⟩ + y₀ ⟨L + 2, by omega⟩
      else if j = ⟨1, by omega⟩ ∧ i = 0 then (L : ℤ) • y₀ 0 else 0)
    (hst2_zMsg : ∀ j i, st2.zMsg j i =
      if j = 0 ∧ i = ⟨L + 2, by omega⟩ then z₀ ⟨L, by omega⟩ + 2
      else if j = ⟨1, by omega⟩ ∧ i = 0 then (L : ℤ) else 0)
    (hst2_zr1 : st2.zState ⟨L + 2, by omega⟩ = z₀ ⟨L, by omega⟩ + 2)
    (hst2_z0 : st2.zState 0 = (L : ℤ))
    (hst2_zr0 : st2.zState ⟨L + 1, by omega⟩ = (L : ℤ))
    (hst2_z1 : st2.zState ⟨1, by omega⟩ = 1)
    (hst2_zother : ∀ j, j ≠ 0 → j ≠ ⟨L + 1, by omega⟩ → j ≠ ⟨L + 2, by omega⟩ →
      st2.zState j ≤ 1)
    (hst2_tr0 : st2.tr 0 = 3) (hst2_tr1 : st2.tr ⟨1, by omega⟩ = 1)
    (hst2_trr0 : st2.tr ⟨L + 1, by omega⟩ = 2)
    (hst2_trr1 : st2.tr ⟨L + 2, by omega⟩ = 2)
    (hst2_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st2.tr j = 1)
    (hst2_zL : st2.zState ⟨L, by omega⟩ = z₀ ⟨L, by omega⟩ ∧
      st2.yState ⟨L, by omega⟩ = if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let vL : Fin (L + 3) := ⟨L, by omega⟩
    let r0 : Fin (L + 3) := ⟨L + 1, by omega⟩
    let v1 : Fin (L + 3) := ⟨1, by omega⟩
    let zA : ℤ := z₀ vL + 2
    let yA : Fin 1 → ℤ := (if 0 < z₀ vL then y₀ vL else 0) + y₀ r0 + y₀ ⟨L + 2, by omega⟩
    let yB : Fin 1 → ℤ := (L : ℤ) • y₀ 0
    let st3 := alg1Step G rr st2
    let st4 := alg1Step G rr st3
    let st5 := alg1Step G rr st4
    SinglePacketAt L ((L : ℤ) + zA) (yA + yB) st5 0 r0 ∧
      st5.tr 0 = 4 ∧ st5.tr v1 = 2 ∧ st5.tr r0 = 2 ∧
      (∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st5.tr j = 1) ∧
      (st3.zState vL = z₀ vL ∧ st3.yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (st4.zState vL = z₀ vL ∧ st4.yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (st5.zState vL = z₀ vL ∧ st5.yState vL = if 0 < z₀ vL then y₀ vL else 0) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  let vL : Fin (L + 3) := ⟨L, by omega⟩
  let r0 : Fin (L + 3) := ⟨L + 1, by omega⟩
  let r1 : Fin (L + 3) := ⟨L + 2, by omega⟩
  let v1 : Fin (L + 3) := ⟨1, by omega⟩
  let zA : ℤ := z₀ vL + 2
  let yA : Fin 1 → ℤ := (if 0 < z₀ vL then y₀ vL else 0) + y₀ r0 + y₀ r1
  let yB : Fin 1 → ℤ := (L : ℤ) • y₀ 0
  have hzL_nn : 0 ≤ z₀ vL := hzL_nn
  have hzL_le : z₀ vL ≤ 1 := hzL_le
  have hst2_zr1 : st2.zState r1 = zA := hst2_zr1
  have hst2_zr0 : st2.zState r0 = (L : ℤ) := hst2_zr0
  have hst2_z1 : st2.zState v1 = 1 := hst2_z1
  have hst2_zother : ∀ j, j ≠ 0 → j ≠ r0 → j ≠ r1 → st2.zState j ≤ 1 := hst2_zother
  have hst2_tr1 : st2.tr v1 = 1 := hst2_tr1
  have hst2_trr0 : st2.tr r0 = 2 := hst2_trr0
  have hst2_trr1 : st2.tr r1 = 2 := hst2_trr1
  have hst2_zL : st2.zState vL = z₀ vL ∧ st2.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    hst2_zL
  have hAdj_r1_0 : G.Adj r1 0 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_tail_iff (by simp [r1])]; rfl
  have hAdj_0_1 : G.Adj 0 v1 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff (by simp only [Fin.val_zero]; omega)]
    exact .inr (.inr rfl)
  have hAdj_1_r1 : G.Adj v1 r1 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff (by simp only [v1]; omega)]
    exact .inr (.inl rfl)
  have hAdj_0_r0 : G.Adj 0 r0 := by
    rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff (by simp only [Fin.val_zero]; omega)]
    exact .inl rfl
  have h0_ne_r0 : (0 : Fin (L + 3)) ≠ r0 := fun h ↦ by
    have := congrArg Fin.val h; simp [r0] at this
  have h0_ne_r1 : (0 : Fin (L + 3)) ≠ r1 := fun h ↦ by
    have := congrArg Fin.val h; simp [r1] at this
  have h1_ne_0 : v1 ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [v1] at this
  have h1_ne_r0 : v1 ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [v1, r0] at this; omega
  have h1_ne_r1 : v1 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [v1, r1] at this
  have hr1_ne_r0 : r1 ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r0] at this
  have hL_ne_0 : vL ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [vL] at this; omega
  have hL_ne_1 : vL ≠ v1 := fun h ↦ by have := congrArg Fin.val h; simp [vL, v1] at this; omega
  have hL_ne_r1 : vL ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [vL, r1] at this
  -- Step 2 -> 3
  have hsum_z2 : ∀ j, alg1PostReceiveZ G st2 j =
      if j = v1 then (L : ℤ) else if j = 0 then zA else 0 := fun j ↦ by
    have h1 := postReceiveZ_two_msg st2 h1_ne_0.symm zA L hst2_zBuf hAdj_r1_0 hAdj_0_1 hst2_zMsg j
    rw [h1]
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = v1 <;> simp [hj0, hj1, h1_ne_0, h1_ne_0.symm]
  have hsum_y2 : ∀ j, alg1PostReceiveY G st2 j =
      if j = v1 then yB else if j = 0 then yA else 0 := fun j ↦ by
    have h1 := postReceiveY_two_msg st2 h1_ne_0.symm yA yB hst2_yBuf hAdj_r1_0 hAdj_0_1 hst2_yMsg j
    rw [h1]
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = v1 <;> simp [hj0, hj1, h1_ne_0, h1_ne_0.symm]
  have hf2 : ∀ j, alg1Fires G st2 j ↔ j = v1 := fun j ↦ by
    rw [alg1Fires_iff, hsum_z2 j]
    by_cases hj1 : j = v1
    · subst hj1; simp only [↓reduceIte, iff_true]
      exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by rw [hst2_z1]; omega)⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [h1_ne_0.symm, ↓reduceIte]
        refine iff_of_false (fun hbad ↦ ?_) (fun h ↦ h)
        have hle := eventTriggerPass_z_le hbad.2; rw [hst2_z0] at hle; omega
      · simp [hj0, hj1]
  have hrr2_1 : rr v1 (st2.tr v1) = r1 := by
    dsimp [rr]; rw [resetSpineOrder_target_spine (by simp only [v1]; omega), hst2_tr1]; rfl
  obtain ⟨hst3_yBuf, hst3_zBuf, hst3_yMsg, hst3_zMsg, hst3_z1, _, hst3_ne,
      hst3_tr1, hst3_trne⟩ :=
    one_sender_step_fields rr st2 h1_ne_0.symm L zA yB yA hsum_z2 hsum_y2 hf2 hrr2_1
  let st3 := alg1Step G rr st2
  have hst3_z0 : st3.zState 0 = L := (hst3_ne 0 h1_ne_0.symm).1.trans hst2_z0
  have hst3_zr1 : st3.zState r1 = zA := (hst3_ne r1 h1_ne_r1.symm).1.trans hst2_zr1
  have hst3_zr0 : st3.zState r0 = L := (hst3_ne r0 h1_ne_r0.symm).1.trans hst2_zr0
  have hst3_zL : st3.zState vL = z₀ vL ∧ st3.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := hst3_ne vL hL_ne_1; ⟨h.1.trans hst2_zL.1, h.2.trans hst2_zL.2⟩
  have hst3_tr0 : st3.tr 0 = 3 := (hst3_trne 0 h1_ne_0.symm).trans hst2_tr0
  have hst3_tr1' : st3.tr v1 = 2 := by rw [show st3.tr v1 = st2.tr v1 + 1 from hst3_tr1, hst2_tr1]
  have hst3_trr0 : st3.tr r0 = 2 := (hst3_trne r0 h1_ne_r0.symm).trans hst2_trr0
  have hst3_trr1 : st3.tr r1 = 2 := (hst3_trne r1 h1_ne_r1.symm).trans hst2_trr1
  have hst3_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st3.tr j = 1 := fun j hj2 hjL ↦ by
    have hj1 : j ≠ v1 := fun h ↦ by have := congrArg Fin.val h; simp [v1] at this; omega
    exact (hst3_trne j hj1).trans (hst2_trmid j hj2 hjL)
  -- Step 3 -> 4
  have hsum_z3 : ∀ j, alg1PostReceiveZ G st3 j =
      if j = r1 then (L : ℤ) else if j = 0 then zA else 0 := fun j ↦ by
    rw [postReceiveZ_one_buf_msg st3 zA L hst3_zBuf hAdj_1_r1 hst3_zMsg j]
    by_cases hjr1 : j = r1
    · subst hjr1; simp [h0_ne_r1.symm]
    · by_cases hj0 : j = 0
      · subst hj0; simp [h0_ne_r1]
      · simp [hjr1, hj0]
  have hsum_y3 : ∀ j, alg1PostReceiveY G st3 j =
      if j = r1 then yB else if j = 0 then yA else 0 := fun j ↦ by
    rw [postReceiveY_one_buf_msg st3 yA yB hst3_yBuf hAdj_1_r1 hst3_yMsg j]
    by_cases hjr1 : j = r1
    · subst hjr1; simp [h0_ne_r1.symm]
    · by_cases hj0 : j = 0
      · subst hj0; simp [h0_ne_r1]
      · simp [hjr1, hj0]
  have hf3 : ∀ j, alg1Fires G st3 j ↔ j = r1 := fun j ↦ by
    rw [alg1Fires_iff, hsum_z3 j]
    by_cases hjr1 : j = r1
    · subst hjr1; simp only [↓reduceIte, iff_true]
      exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by rw [hst3_zr1]; omega)⟩
    · by_cases hj0 : j = 0
      · subst hj0; simp only [h0_ne_r1, ↓reduceIte]
        refine iff_of_false (fun hbad ↦ ?_) (fun h ↦ h)
        have hle := eventTriggerPass_z_le hbad.2; rw [hst3_z0] at hle; omega
      · simp [hjr1, hj0]
  have hrr3_r1 : rr r1 (st3.tr r1) = 0 := by
    dsimp [rr]; exact resetSpineOrder_target_tail (by simp [r1]) _
  obtain ⟨hst4_yBuf, hst4_zBuf, hst4_yMsg, hst4_zMsg, hst4_zr1, _, hst4_ne, _, hst4_trne⟩ :=
    one_sender_step_fields rr st3 h0_ne_r1 L zA yB yA hsum_z3 hsum_y3 hf3 hrr3_r1
  let st4 := alg1Step G rr st3
  have hst4_z0 : st4.zState 0 = L := (hst4_ne 0 h0_ne_r1).1.trans hst3_z0
  have hst4_z1 : st4.zState v1 = L := (hst4_ne v1 h1_ne_r1).1.trans hst3_z1
  have hst4_zr0 : st4.zState r0 = L := (hst4_ne r0 hr1_ne_r0.symm).1.trans hst3_zr0
  have hst4_zL : st4.zState vL = z₀ vL ∧ st4.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := hst4_ne vL hL_ne_r1; ⟨h.1.trans hst3_zL.1, h.2.trans hst3_zL.2⟩
  have hst4_tr0 : st4.tr 0 = 3 := (hst4_trne 0 h0_ne_r1).trans hst3_tr0
  have hst4_tr1 : st4.tr v1 = 2 := (hst4_trne v1 h1_ne_r1).trans hst3_tr1'
  have hst4_trr0 : st4.tr r0 = 2 := (hst4_trne r0 hr1_ne_r0.symm).trans hst3_trr0
  have hst4_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st4.tr j = 1 := fun j hj2 hjL ↦ by
    have hjr1 : j ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r1] at this; omega
    exact (hst4_trne j hjr1).trans (hst3_trmid j hj2 hjL)
  have hst4_zstate : ∀ j, j ≠ 0 → j ≠ r0 → j ≠ v1 → j ≠ r1 → st4.zState j ≤ 1 := by
    intro j hj0 hjr0 hj1 hjr1
    rw [(hst4_ne j hjr1).1, (hst3_ne j hj1).1]
    exact hst2_zother j hj0 hjr0 hjr1
  -- Step 4 -> 5
  have hsum_z4 : ∀ j, alg1PostReceiveZ G st4 j =
      if j = 0 then (L : ℤ) + zA else 0 := fun j ↦ by
    rw [postReceiveZ_one_buf_msg st4 zA L hst4_zBuf hAdj_r1_0 hst4_zMsg j]
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · simp [hj0]
  have hsum_y4 : ∀ j, alg1PostReceiveY G st4 j =
      if j = 0 then yA + yB else 0 := fun j ↦ by
    rw [postReceiveY_one_buf_msg st4 yA yB hst4_yBuf hAdj_r1_0 hst4_yMsg j]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0]
  have hf4 : ∀ j, alg1Fires G st4 j ↔ j = 0 := fun j ↦ by
    rw [alg1Fires_iff, hsum_z4 j]
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, iff_true]
      exact ⟨by omega, eventTriggerPass_of_z_lt _ _ (by rw [hst4_z0]; omega)⟩
    · simp [hj0]
  have hrr4_0 : rr 0 (st4.tr 0) = r0 := by
    dsimp [rr]; rw [resetSpineOrder_target_spine (by simp only [Fin.val_zero]; omega), hst4_tr0]
    rfl
  obtain ⟨hst5_yBuf0, hst5_zBuf0, hst5_yMsg, hst5_zMsg, hst5_z0, hst5_y0, hst5_ne,
      hst5_tr0, hst5_trne⟩ :=
    one_sender_step_fields rr st4 h0_ne_r0.symm ((L : ℤ) + zA) 0 (yA + yB) 0
      (fun j ↦ by rw [hsum_z4 j]; by_cases hj0 : j = 0 <;> simp [hj0])
      (fun j ↦ by rw [hsum_y4 j]; by_cases hj0 : j = 0 <;> simp [hj0]) hf4 hrr4_0
  let st5 := alg1Step G rr st4
  have hst5_yBuf : ∀ j, st5.yBuf j = 0 := fun j ↦ by rw [hst5_yBuf0 j]; split_ifs <;> rfl
  have hst5_zBuf : ∀ j, st5.zBuf j = 0 := fun j ↦ by rw [hst5_zBuf0 j]; split_ifs <;> rfl
  have hst5_zL : st5.zState vL = z₀ vL ∧ st5.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := hst5_ne vL hL_ne_0; ⟨h.1.trans hst4_zL.1, h.2.trans hst4_zL.2⟩
  have hst5_zstate : ∀ j,
      st5.zState j < (L : ℤ) + zA ∨
        (st5.zState j = (L : ℤ) + zA ∧ st5.yState j = yA + yB) := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0; exact .inr ⟨hst5_z0, hst5_y0⟩
    · rw [(hst5_ne j hj0).1]; left
      by_cases hjr0 : j = r0
      · subst hjr0; rw [hst4_zr0]; omega
      · by_cases hj1 : j = v1
        · subst hj1; rw [hst4_z1]; omega
        · by_cases hjr1 : j = r1
          · subst hjr1; rw [hst4_zr1]; omega
          · have := hst4_zstate j hj0 hjr0 hj1 hjr1; omega
  have hst5_tr0' : st5.tr 0 = 4 := by rw [show st5.tr 0 = st4.tr 0 + 1 from hst5_tr0, hst4_tr0]
  have hst5_tr1 : st5.tr v1 = 2 := (hst5_trne v1 h1_ne_0).trans hst4_tr1
  have hst5_trr0 : st5.tr r0 = 2 := (hst5_trne r0 h0_ne_r0.symm).trans hst4_trr0
  have hst5_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st5.tr j = 1 := fun j hj2 hjL ↦ by
    have hj0 : j ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    exact (hst5_trne j hj0).trans (hst4_trmid j hj2 hjL)
  have hst5_pkt : SinglePacketAt L ((L : ℤ) + zA) (yA + yB) st5 0 r0 :=
    (singlePacketAt_iff L ((L : ℤ) + zA) (yA + yB) st5 0 r0).mpr
      ⟨by omega, hAdj_0_r0, hst5_yBuf, hst5_zBuf, hst5_yMsg, hst5_zMsg, hst5_zstate⟩
  exact ⟨hst5_pkt, hst5_tr0', hst5_tr1, hst5_trr0, hst5_trmid, hst3_zL, hst4_zL, hst5_zL⟩

private lemma bootstrap_phase5_to_10 {L : ℕ} (hL : 4 ≤ L)
    (y₀ : Fin (L + 3) → Fin 1 → ℤ) (z₀ : Fin (L + 3) → ℤ)
    (st5 : QuantizedConsensusState (Fin (L + 3)) 1)
    (hst5_pkt : SinglePacketAt L ((L : ℤ) + (z₀ ⟨L, by omega⟩ + 2))
      (((if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) +
        y₀ ⟨L + 1, by omega⟩ + y₀ ⟨L + 2, by omega⟩) + (L : ℤ) • y₀ 0)
      st5 0 ⟨L + 1, by omega⟩)
    (hst5_tr0 : st5.tr 0 = 4) (hst5_tr1 : st5.tr ⟨1, by omega⟩ = 2)
    (hst5_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st5.tr j = 1)
    (hst5_zL : st5.zState ⟨L, by omega⟩ = z₀ ⟨L, by omega⟩ ∧
      st5.yState ⟨L, by omega⟩ = if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let vL : Fin (L + 3) := ⟨L, by omega⟩
    let M : ℤ := (L : ℤ) + z₀ vL + 2
    let yM : Fin 1 → ℤ := (if 0 < z₀ vL then y₀ vL else 0) +
      y₀ ⟨L + 1, by omega⟩ + y₀ ⟨L + 2, by omega⟩ + (L : ℤ) • y₀ 0
    let st6 := alg1Step G rr st5
    let st8 := (alg1Step G rr)^[2] st6
    let st9 := alg1Step G rr st8
    let st10 := alg1Step G rr st9
    (∃ u10, SinglePacketAt L M yM st10 u10 ⟨2, by omega⟩) ∧
      (∀ j : Fin (L + 3), j.1 < 2 → st10.tr j % 3 = 0) ∧
      (∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st10.tr j % 3 = 1) ∧
      (st6.zState vL = z₀ vL ∧ st6.yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (∀ t ≤ 2, ((alg1Step G rr)^[t] st6).zState vL = z₀ vL ∧
        ((alg1Step G rr)^[t] st6).yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (st9.zState vL = z₀ vL ∧ st9.yState vL = if 0 < z₀ vL then y₀ vL else 0) ∧
      (st10.zState vL = z₀ vL ∧ st10.yState vL = if 0 < z₀ vL then y₀ vL else 0) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  let vL : Fin (L + 3) := ⟨L, by omega⟩
  let r0 : Fin (L + 3) := ⟨L + 1, by omega⟩
  let v1 : Fin (L + 3) := ⟨1, by omega⟩
  have h0_ne_r0 : (0 : Fin (L + 3)) ≠ r0 := fun h ↦ by
    have := congrArg Fin.val h; simp [r0] at this
  have h1_ne_0 : v1 ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [v1] at this
  have h1_ne_r0 : v1 ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [v1, r0] at this; omega
  have hL_ne_r0 : vL ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [vL, r0] at this
  obtain ⟨h6_pkt, _, h6_trne, h6_stne⟩ := singlePacketAt_step (by omega : 1 ≤ L) hst5_pkt
  have hrr5_r0 : rr r0 (st5.tr r0) = 0 := resetSpineOrder_target_tail (by simp [r0]) _
  change SinglePacketAt L _ _ (alg1Step G rr st5) r0 (rr r0 (st5.tr r0)) at h6_pkt
  rw [hrr5_r0] at h6_pkt
  let st6 := alg1Step G rr st5
  have h6_tr0 : st6.tr 0 = 4 := (h6_trne 0 h0_ne_r0).trans hst5_tr0
  have h6_tr1 : st6.tr v1 = 2 := (h6_trne v1 h1_ne_r0).trans hst5_tr1
  have h6_trmid : ∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st6.tr j = 1 := fun j hj2 hjL ↦ by
    have hjr0 : j ≠ r0 := fun h ↦ by have := congrArg Fin.val h; simp [r0] at this; omega
    exact (h6_trne j hjr0).trans (hst5_trmid j hj2 hjL)
  have hL_st6 : st6.zState vL = z₀ vL ∧ st6.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    ⟨(h6_stne vL hL_ne_r0).1.trans hst5_zL.1, (h6_stne vL hL_ne_r0).2.trans hst5_zL.2⟩
  have h6_tr0_mod : st6.tr 0 % 3 = 1 := by rw [h6_tr0]
  obtain ⟨⟨u8, h8⟩, h8_tr0, h8_trne, h8_L⟩ :=
    singlePacketAt_reset_two (by omega) h6_pkt
      (by simp only [Fin.val_zero]; omega) (.inr h6_tr0_mod)
  let st8 := (alg1Step G rr)^[2] st6
  have h8_tr0_mod : st8.tr 0 % 3 = 2 := by
    change st8.tr 0 = st6.tr 0 + 1 at h8_tr0; rw [h8_tr0, h6_tr0]
  obtain ⟨h9, h9_tr0, h9_trne, h9_L⟩ :=
    singlePacketAt_advance_one (by omega) h8 (by simp only [Fin.val_zero]; omega) h8_tr0_mod
  have h01 : (⟨(0 : Fin (L + 3)).1 + 1, by simp only [Fin.val_zero]; omega⟩ : Fin (L + 3)) =
      v1 := Fin.ext (by simp [v1])
  rw [h01] at h9
  let st9 := alg1Step G rr st8
  have h9_tr1 : st9.tr v1 = 2 := by
    change (alg1Step G rr st8).tr v1 = 2
    rw [h9_trne v1 h1_ne_0]
    change st8.tr v1 = 2
    rw [h8_trne v1 h1_ne_0 (by simp only [v1]; omega), h6_tr1]
  obtain ⟨h10, h10_tr1, h10_trne, h10_L⟩ :=
    singlePacketAt_advance_one (by omega) h9 (by simp only [v1]; omega) (by rw [h9_tr1])
  have hv12 : (⟨v1.1 + 1, by simp only [v1]; omega⟩ : Fin (L + 3)) =
      ⟨2, by omega⟩ := Fin.ext (by simp [v1])
  rw [hv12] at h10
  let st10 := alg1Step G rr st9
  have hL_st8 : st8.zState vL = z₀ vL ∧ st8.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := h8_L 2 le_rfl; ⟨h.1.trans hL_st6.1, h.2.trans hL_st6.2⟩
  have hL_st9 : st9.zState vL = z₀ vL ∧ st9.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := h9_L 1 le_rfl; ⟨h.1.trans hL_st8.1, h.2.trans hL_st8.2⟩
  have hL_st10 : st10.zState vL = z₀ vL ∧ st10.yState vL = if 0 < z₀ vL then y₀ vL else 0 :=
    let h := h10_L 1 le_rfl; ⟨h.1.trans hL_st9.1, h.2.trans hL_st9.2⟩
  have h8_L' : ∀ t ≤ 2, ((alg1Step G rr)^[t] st6).zState vL = z₀ vL ∧
      ((alg1Step G rr)^[t] st6).yState vL = if 0 < z₀ vL then y₀ vL else 0 := fun t ht ↦
    ⟨(h8_L t ht).1.trans hL_st6.1, (h8_L t ht).2.trans hL_st6.2⟩
  have hM_eq : (L : ℤ) + (z₀ vL + 2) = (L : ℤ) + z₀ vL + 2 := by ring
  refine ⟨⟨v1, by rw [← hM_eq]; exact h10⟩, ?_, ?_, hL_st6, h8_L', hL_st9, hL_st10⟩
  · intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]; change st10.tr 0 % 3 = 0
      have h10ne : st10.tr 0 = st9.tr 0 := h10_trne 0 h1_ne_0.symm
      have h9eq : st9.tr 0 = st8.tr 0 + 1 := h9_tr0
      have h8eq : st8.tr 0 = st6.tr 0 + 1 := h8_tr0
      rw [h10ne, h9eq, h8eq, h6_tr0]
    · have hj1 : j = v1 := Fin.ext (by
        have hne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h); simp [v1]; omega)
      rw [hj1]; change st10.tr v1 % 3 = 0
      have h10eq : st10.tr v1 = st9.tr v1 + 1 := h10_tr1
      rw [h10eq, h9_tr1]
  · intro j hj2 hjL
    have hj1 : j ≠ v1 := fun h ↦ by have := congrArg Fin.val h; simp [v1] at this; omega
    have hj0 : j ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    change st10.tr j % 3 = 1
    rw [h10_trne j hj1, h9_trne j hj0, h8_trne j hj0 hjL, h6_trmid j hj2 hjL]

private lemma bootstrap_weighted_phase0_to_10 {L : ℕ} (hL : 4 ≤ L)
    (y₀ : Fin (L + 3) → Fin 1 → ℤ) (z₀ : Fin (L + 3) → ℤ)
    (hz_spine : ∀ j : Fin (L + 3), j.1 ≠ L → z₀ j = 1)
    (hzL_nn : 0 ≤ z₀ ⟨L, by omega⟩) (hzL_le : z₀ ⟨L, by omega⟩ ≤ 1)
    (hy_spine : ∀ j : Fin (L + 3), j.1 < L → y₀ j = y₀ 0) :
    let G := resetSpineDigraph L
    let rr := (resetSpineOrder L).target
    let st10 := alg1WeightedRun G rr y₀ z₀ 10
    let M : ℤ := (L : ℤ) + z₀ ⟨L, by omega⟩ + 2
    let yM : Fin 1 → ℤ := (if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) +
      y₀ ⟨L + 1, by omega⟩ + y₀ ⟨L + 2, by omega⟩ + (L : ℤ) • y₀ 0
    (∃ u10, SinglePacketAt L M yM st10 u10 ⟨2, by omega⟩) ∧
      (∀ j : Fin (L + 3), j.1 < 2 → st10.tr j % 3 = 0) ∧
      (∀ j : Fin (L + 3), 2 ≤ j.1 → j.1 < L → st10.tr j % 3 = 1) ∧
      (∀ t ≤ 10,
        (alg1WeightedRun G rr y₀ z₀ t).zState ⟨L, by omega⟩ = z₀ ⟨L, by omega⟩ ∧
        (alg1WeightedRun G rr y₀ z₀ t).yState ⟨L, by omega⟩ =
          if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) := by
  dsimp only
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  let st2 := alg1WeightedRun G rr y₀ z₀ 2
  let st3 := alg1Step G rr st2
  let st4 := alg1Step G rr st3
  let st5 := alg1Step G rr st4
  let st6 := alg1Step G rr st5
  let st8 := (alg1Step G rr)^[2] st6
  let st9 := alg1Step G rr st8
  let st10 := alg1Step G rr st9
  obtain ⟨h2_yBuf, h2_zBuf, h2_yMsg, h2_zMsg, h2_zr1, h2_z0, h2_zr0, h2_z1, h2_zother,
      h2_tr0, h2_tr1, h2_trr0, h2_trr1, h2_trmid, hL1, hL2⟩ :=
    bootstrap_phase0_to_2 hL y₀ z₀ hz_spine hzL_nn hzL_le hy_spine
  obtain ⟨h5_pkt, h5_tr0, h5_tr1, _, h5_trmid, hL3, hL4, hL5⟩ :=
    bootstrap_phase2_to_5 hL y₀ z₀ hzL_nn hzL_le st2
      h2_yBuf h2_zBuf h2_yMsg h2_zMsg h2_zr1 h2_z0 h2_zr0 h2_z1 h2_zother
      h2_tr0 h2_tr1 h2_trr0 h2_trr1 h2_trmid hL2
  obtain ⟨h10_pkt, h10_tr_lt, h10_tr_ge, hL6, hL6_8, hL9, hL10⟩ :=
    bootstrap_phase5_to_10 hL y₀ z₀ st5 h5_pkt h5_tr0 h5_tr1 h5_trmid hL5
  have h3 : alg1WeightedRun G rr y₀ z₀ 3 = st3 := alg1WeightedRun_succ G rr y₀ z₀ 2
  have h4 : alg1WeightedRun G rr y₀ z₀ 4 = st4 := by rw [alg1WeightedRun_succ, h3]
  have h5 : alg1WeightedRun G rr y₀ z₀ 5 = st5 := by rw [alg1WeightedRun_succ, h4]
  have h6 : alg1WeightedRun G rr y₀ z₀ 6 = st6 := by rw [alg1WeightedRun_succ, h5]
  have h7 : alg1WeightedRun G rr y₀ z₀ 7 = (alg1Step G rr)^[1] st6 := by
    rw [alg1WeightedRun_succ, h6, Function.iterate_one]
  have h8 : alg1WeightedRun G rr y₀ z₀ 8 = st8 := by
    rw [alg1WeightedRun_succ, h7, ← Function.iterate_succ_apply' (alg1Step G rr) 1 st6]
  have h9 : alg1WeightedRun G rr y₀ z₀ 9 = st9 := by rw [alg1WeightedRun_succ, h8]
  have hst10 : alg1WeightedRun G rr y₀ z₀ 10 = st10 := by rw [alg1WeightedRun_succ, h9]
  refine ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
  · rcases h10_pkt with ⟨u10, hu10⟩; exact ⟨u10, hst10 ▸ hu10⟩
  · intro j hj; rw [hst10]; exact h10_tr_lt j hj
  · intro j hj2 hjL; rw [hst10]; exact h10_tr_ge j hj2 hjL
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
        t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [alg1WeightedRun_zero, alg1WeightedInit_zState, alg1WeightedInit_yState]
      by_cases hp : 0 < z₀ ⟨L, by omega⟩
      · simp [hp]
      · simp [hp]; omega
    · exact hL1
    · exact hL2
    · rw [h3]; exact hL3
    · rw [h4]; exact hL4
    · rw [h5]; exact hL5
    · rw [h6]; exact hL6
    · rw [h7]; exact hL6_8 1 (by omega)
    · rw [h8]; exact hL6_8 2 le_rfl
    · rw [h9]; exact hL9
    · rw [hst10]; exact hL10

/-- For any `4 ≤ L` and initial weights `z₀` supported with `1` off node `L` and `z₀ L ∈ {0, 1}`,
and initial vectors constant on spine nodes `j < L`, the stored state `(zState L, yState L)` of
`alg1WeightedRun` on `resetSpineDigraph L` remains completely unchanged for every
`t ≤ reachSpineSteps (L - 2)`. -/
theorem weighted_zState_final_unchanged_le_reachSpineSteps {L : ℕ} (hL : 4 ≤ L)
    (y₀ : Fin (L + 3) → Fin 1 → ℤ) (z₀ : Fin (L + 3) → ℤ)
    (hz_spine : ∀ j : Fin (L + 3), j.1 ≠ L → z₀ j = 1)
    (hzL_nn : 0 ≤ z₀ ⟨L, by omega⟩) (hzL_le : z₀ ⟨L, by omega⟩ ≤ 1)
    (hy_spine : ∀ j : Fin (L + 3), j.1 < L → y₀ j = y₀ 0)
    {t : ℕ} (ht : t ≤ reachSpineSteps (L - 2)) :
    (alg1WeightedRun (resetSpineDigraph L) (resetSpineOrder L).target y₀ z₀ t).zState
        ⟨L, by omega⟩ = z₀ ⟨L, by omega⟩ ∧
      (alg1WeightedRun (resetSpineDigraph L) (resetSpineOrder L).target y₀ z₀ t).yState
          ⟨L, by omega⟩ = if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0 := by
  let G := resetSpineDigraph L
  let rr := (resetSpineOrder L).target
  obtain ⟨⟨u10, h10⟩, h10_lt, h10_ge, h10_L⟩ :=
    bootstrap_weighted_phase0_to_10 hL y₀ z₀ hz_spine hzL_nn hzL_le hy_spine
  by_cases ht10 : t ≤ 10
  · exact h10_L t ht10
  · let M : ℤ := (L : ℤ) + z₀ ⟨L, by omega⟩ + 2
    let yM : Fin 1 → ℤ := (if 0 < z₀ ⟨L, by omega⟩ then y₀ ⟨L, by omega⟩ else 0) +
      y₀ ⟨L + 1, by omega⟩ + y₀ ⟨L + 2, by omega⟩ + (L : ℤ) • y₀ 0
    obtain ⟨_, _, _, hL_rem⟩ :=
      reachSpineSteps_from_10 hL M yM (alg1WeightedRun G rr y₀ z₀ 10) u10
        h10 h10_lt h10_ge (L - 2) le_rfl
    have hrun : alg1WeightedRun G rr y₀ z₀ t =
        (alg1Step G rr)^[t - 10] (alg1WeightedRun G rr y₀ z₀ 10) := by
      rw [alg1WeightedRun_def, alg1WeightedRun_def]
      conv_lhs => rw [show t = (t - 10) + 10 by omega, Function.iterate_add_apply]
    rw [hrun]
    have hrem := hL_rem (t - 10) (by omega)
    have h10at := h10_L 10 le_rfl
    exact ⟨hrem.1.trans h10at.1, hrem.2.trans h10at.2⟩

end BootstrapPhases

end Papers.arxiv_2207_08232
