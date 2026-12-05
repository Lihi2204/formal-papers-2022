module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.FullGreedyProps
public import Papers.arxiv_2212_00083.SimpleGreedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 2): 4-Phase Binary-Counter Trajectory and `thm:fullconstruction`

Formalizes the 4-phase Greedy PI binary-counter proof of Section 3.2 (`greedy.tex:455-528`), plus a
general embedded-MDP interface (`MatchesFullEmbedded`, `theorem_full_embedded`) reused directly by
the robust (Section 3.3) and reachability (Section 4) constructions:
* `fullAllZeroPolicy`, `fullAllZeroPolicy_strongInvariant`: starting all-zero policy.
* `FullPhase2State`, `FullPhase3State`, `IsFullTrajectoryPolicy`: intermediate phase policies.
* `full_phase0_step`, `full_phase1_step`, `full_phase2_step`, `full_phase3_step`: single-step
  characterizations of Phases 0, 1, 2, 3 for any `FullGoodParams P`.
* `MatchesFullEmbedded`, `theorem_full_embedded`: unified binary-counter theorem for any MDP whose
  trajectory policies match `fullMDP P hP` up to a constant value shift (allowing policy-dependent
  `P` for Section 4 and embedded gadget vertices for Section 3.3).
* `theorem_fullconstruction` (`thm:fullconstruction`, `greedy.tex:455-458`): Greedy PI takes at
  least `2 ^ n` iterations on `fullMDP P hP` under the total-reward criterion.
* `corollary_fullconstruction_avgReward` (`greedy.tex:525-528`): identical bound under the
  average-reward criterion (gain vanishes on proper policies via `IsProper.tendsto_avgReward_zero`,
  so bias-based Greedy PI coincides with total-reward Greedy PI).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-! ### All-zero starting policy and intermediate phase invariants -/

/-- Starting all-zero policy on `FullState n` (`greedy.tex:462`): every `w_i` points to `sink`,
every `c_i`/`d_i` selects `0`, `b_0` selects `0`, and every `b_i` (`i > 0`) selects `a^i_0`. -/
@[expose] def fullAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (FullState n) (FullAction n)
  | .sink => ()
  | .bMinus _ => ()
  | .bPlus _ => ()
  | .w i => if h : i.val < n then mkFullWAct ⟨i.val, h⟩ none else mkFullWActLast i h
  | .c i => if h : i.val < n then mkFullCAct ⟨i.val, h⟩ false else mkFullCActLast i h
  | .d i => if h : i.val < n then mkFullDAct ⟨i.val, h⟩ false else mkFullDActLast i h
  | .b i =>
    if h : 0 < i.val then mkFullBAct i h (some 0)
    else (show (⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin n) = i from
      Fin.ext (Nat.eq_zero_of_not_pos h).symm) ▸
      mkFullB0Act (lt_of_le_of_lt (Nat.zero_le _) i.isLt) false

theorem fullAllZeroPolicy_strongInvariant (n : ℕ) :
    FullStrongInvariant (fun _ : Fin n ↦ false) (fullAllZeroPolicy n) := by
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun hn ↦ ?_, fun i hi ↦ ?_⟩, fun i hi _ ↦ ?_⟩
  · exact ⟨fullCAct_eq_of_mk (by simp only [fullAllZeroPolicy, Fin.val_castSucc, i.isLt,
      ↓reduceDIte]),
      fullDAct_eq_of_mk (by simp only [fullAllZeroPolicy, Fin.val_castSucc, i.isLt, ↓reduceDIte])⟩
  · rw [fullWAct_eq_of_mk (x := none)
      (by simp only [fullAllZeroPolicy, Fin.val_castSucc, i.isLt, ↓reduceDIte])]
    intro _ _; rfl
  · exact fullB0Act_eq_of_mk (by simp only [fullAllZeroPolicy, lt_irrefl, ↓reduceDIte])
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨0, fullBAct_eq_of_mk (by simp only [fullAllZeroPolicy, hi, ↓reduceDIte])⟩
  · exact fullBAct_eq_of_mk (by simp only [fullAllZeroPolicy, hi, ↓reduceDIte]; congr 1)

/-- Next bit vector after incrementing the binary counter `B` at its least zero bit `i`. -/
@[expose] def fullNextBits {n : ℕ} (B : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun k ↦ if k < i then false else if k = i then true else B k

theorem fullNextBits_of_lt {n : ℕ} (B : Fin n → Bool) {i k : Fin n} (h : k < i) :
    fullNextBits B i k = false := by
  simp [fullNextBits, h]

@[simp] theorem fullNextBits_self {n : ℕ} (B : Fin n → Bool) (i : Fin n) :
    fullNextBits B i i = true := by
  simp [fullNextBits]

theorem fullNextBits_of_gt {n : ℕ} (B : Fin n → Bool) {i k : Fin n} (h : i < k) :
    fullNextBits B i k = B k := by
  simp [fullNextBits, not_lt.mpr h.le, ne_of_gt h]

/-- Intermediate bit vector `B ∪ {i}` used during Phases 2 and 3. -/
@[expose] def fullAddBit {n : ℕ} (B : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun k ↦ if k = i then true else B k

@[simp] theorem fullAddBit_self {n : ℕ} (B : Fin n → Bool) (i : Fin n) :
    fullAddBit B i i = true := by
  simp [fullAddBit]

theorem fullAddBit_of_ne {n : ℕ} (B : Fin n → Bool) {i k : Fin n} (h : k ≠ i) :
    fullAddBit B i k = B k := by
  simp [fullAddBit, h]

/-- Phase-2 policy state (`greedy.tex:474-489`): right after Phase 1 switches `b_i` to `1` and
increments every `b_k` (`k > i, k ∉ B`) by 1 (`a^k_0 → a^k_1` if `i = 0`, else
`a^k_{f(i)} → a^k_{f(i)+1}`). -/
@[expose] def FullPhase2State {n : ℕ} (B : Fin n → Bool) (i : Fin n)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Prop :=
  (∀ j : Fin n, j < i → B j = true) ∧ B i = false ∧
  (∀ k : Fin n, fullCAct π k = B k ∧ fullDAct π k = B k) ∧
  (∀ k : Fin n,
    match fullWAct π k with
    | none => ∀ j : Fin n, k ≤ j → B j = false
    | some ℓ => B ℓ.1 = true ∧ ∀ j : Fin n, k ≤ j → j < ℓ.1 → B j = false) ∧
  (∀ hn : 0 < n, fullB0Act hn π = true) ∧
  (∀ (k : Fin n) (hk : 0 < k.val),
    if fullAddBit B i k then fullBAct π k hk = none
    else ∃ hm : (if i.val = 0 then 1 else fullGadgetCount i.val + 1) < fullGadgetCount k.val + 1,
      fullBAct π k hk = some ⟨if i.val = 0 then 1 else fullGadgetCount i.val + 1, hm⟩)

/-- Phase-3 policy state (`greedy.tex:490-515`): right after Phase 2 switches `w_k` (`k ≤ i`) to
`b_i`, switches `c_i` to `1`, and increments every `b_k` (`k > i, k ∉ B`) by 1. -/
@[expose] def FullPhase3State {n : ℕ} (B : Fin n → Bool) (i : Fin n)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Prop :=
  (∀ j : Fin n, j < i → B j = true) ∧ B i = false ∧
  (∀ k : Fin n, fullCAct π k = fullAddBit B i k ∧ fullDAct π k = B k) ∧
  (∀ k : Fin n,
    if hki : k.val ≤ i.val then
      fullWAct π k = some ⟨i, hki⟩
    else
      match fullWAct π k with
      | none => ∀ j : Fin n, k ≤ j → B j = false
      | some ℓ => B ℓ.1 = true ∧ ∀ j : Fin n, k ≤ j → j < ℓ.1 → B j = false) ∧
  (∀ hn : 0 < n, fullB0Act hn π = true) ∧
  (∀ (k : Fin n) (hk : 0 < k.val),
    if fullAddBit B i k then fullBAct π k hk = none
    else ∃ hm : (if i.val = 0 then 2 else fullGadgetCount i.val + 2) < fullGadgetCount k.val + 1,
      fullBAct π k hk = some ⟨if i.val = 0 then 2 else fullGadgetCount i.val + 2, hm⟩)

/-- Union of all policies occurring along the 4-phase binary-counter trajectory. -/
@[expose] def IsFullTrajectoryPolicy {n : ℕ}
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Prop :=
  (∃ B, FullWeakInvariant B π) ∨
  (∃ B i, FullPhase2State B i π) ∨
  (∃ B i, FullPhase3State B i π)

theorem fullPhase2_isProper {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP2 : FullPhase2State B i π) : (fullMDP P hP).IsProper π := by
  refine fullMDP_isProper_of_dag hP π (fullAddBit B i) ?_ ?_ ?_ ?_
  · intro k ℓ hact
    have hs := hP2.2.2.2.1 k; rw [hact] at hs; dsimp only at hs
    dsimp [fullAddBit]; split_ifs <;> simp [hs.1]
  · intro k hact
    rw [(hP2.2.2.1 k).1] at hact
    dsimp [fullAddBit]; split_ifs <;> simp [hact]
  · intro hn _; exact hP2.2.2.2.2.1 hn
  · intro k hk hadd
    have := hP2.2.2.2.2.2 k hk; simpa [hadd] using this

theorem fullPhase3_isProper {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP3 : FullPhase3State B i π) : (fullMDP P hP).IsProper π := by
  refine fullMDP_isProper_of_dag hP π (fullAddBit B i) ?_ ?_ ?_ ?_
  · intro k ℓ hact
    have hs := hP3.2.2.2.1 k
    by_cases hki : k.val ≤ i.val
    · simp only [hki, ↓reduceDIte] at hs
      rw [hact] at hs
      have hℓi : ℓ.1 = i := congr_arg Subtype.val (Option.some.inj hs)
      simp [fullAddBit, hℓi]
    · simp only [hki, ↓reduceDIte] at hs; rw [hact] at hs; dsimp only at hs
      dsimp [fullAddBit]; split_ifs <;> simp [hs.1]
  · intro k hact
    rw [(hP3.2.2.1 k).1] at hact; exact hact
  · intro hn _; exact hP3.2.2.2.2.1 hn
  · intro k hk hadd
    have := hP3.2.2.2.2.2 k hk; simpa [hadd] using this

/-! ### Value-transfer helper for agreeing policies on closed DAG subgraphs -/

/-- If two proper policies `π₁, π₂` agree on `w, c, d` for all indices `≥ k₀` and on `b` for all
`k ≥ k₀` with `B k = true`, then their values coincide on all `w, c, d, bPlus` at indices `≥ k₀`
and on `bMinus, b` at indices `≥ k₀` with `B k = true`. -/
theorem fullMDP_val_eq_above {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hπ₁ : (fullMDP P hP).IsProper π₁) (hπ₂ : (fullMDP P hP).IsProper π₂) (k₀ : ℕ)
    (hw_eq : ∀ k : Fin n, k₀ ≤ k.val → fullWAct π₁ k = fullWAct π₂ k)
    (hw_inB : ∀ k : Fin n, k₀ ≤ k.val → ∀ ℓ, fullWAct π₁ k = some ℓ → B ℓ.1 = true)
    (hc_eq : ∀ k : Fin n, k₀ ≤ k.val → fullCAct π₁ k = fullCAct π₂ k)
    (hc_inB : ∀ k : Fin n, k₀ ≤ k.val → fullCAct π₁ k = true → B k = true)
    (hd_eq : ∀ k : Fin n, k₀ ≤ k.val → fullDAct π₁ k = fullDAct π₂ k)
    (hb0_eq : k₀ = 0 → ∀ hn : 0 < n, B ⟨0, hn⟩ = true →
      fullB0Act hn π₁ = true ∧ fullB0Act hn π₂ = true)
    (hb_eq : ∀ (k : Fin n) (hk : 0 < k.val), k₀ ≤ k.val → B k = true →
      fullBAct π₁ k hk = none ∧ fullBAct π₂ k hk = none) :
    let M := fullMDP P hP
    (∀ k : Fin (n + 1), k₀ ≤ k.val → M.val π₁ (.w k) = M.val π₂ (.w k) ∧
      M.val π₁ (.c k) = M.val π₂ (.c k) ∧ M.val π₁ (.d k) = M.val π₂ (.d k)) ∧
    (∀ k : Fin n, k₀ ≤ k.val → B k = true → M.val π₁ (.b k) = M.val π₂ (.b k)) := by
  dsimp only
  set M := fullMDP P hP
  have hv1 := fullMDP_val_eqs hP hπ₁
  have hv2 := fullMDP_val_eqs hP hπ₂
  suffices hmain : ∀ m : ℕ, ∀ k : Fin n, n - 1 - k.val = m → k₀ ≤ k.val →
      (M.val π₁ (.d k.succ) = M.val π₂ (.d k.succ)) ∧
      (B k = true → M.val π₁ (.b k) = M.val π₂ (.b k)) ∧
      (M.val π₁ (.w k.castSucc) = M.val π₂ (.w k.castSucc)) ∧
      (M.val π₁ (.c k.castSucc) = M.val π₂ (.c k.castSucc)) ∧
      (M.val π₁ (.d k.castSucc) = M.val π₂ (.d k.castSucc)) by
    refine ⟨fun k hk ↦ ?_, fun k hk hB ↦ (hmain _ k rfl hk).2.1 hB⟩
    by_cases hkn : k.val < n
    · let kk : Fin n := ⟨k.val, hkn⟩
      have hkeq : k = kk.castSucc := Fin.ext rfl
      rw [hkeq]
      have hm := hmain _ kk rfl hk
      exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    · have hlast : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; have := k.isLt; omega)
      rw [hlast, hv1.2.1, hv2.2.1, hv1.2.2.1, hv2.2.2.1, hv1.2.2.2.1, hv2.2.2.2.1]
      exact ⟨rfl, rfl, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hkm hk0
    have hd_succ : M.val π₁ (.d k.succ) = M.val π₂ (.d k.succ) := by
      by_cases hk1 : k.val + 1 < n
      · let k1 : Fin n := ⟨k.val + 1, hk1⟩
        have hs : k.succ = k1.castSucc := Fin.ext rfl
        rw [hs]
        exact (ih _ (by dsimp [k1]; have := k.isLt; omega) k1 rfl (by dsimp [k1]; omega)).2.2.2.2
      · have hlast : k.succ = Fin.last n :=
          Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
        rw [hlast, hv1.2.2.2.1, hv2.2.2.2.1]
    have hb_k : B k = true → M.val π₁ (.b k) = M.val π₂ (.b k) := fun hBk ↦ by
      by_cases hkpos : 0 < k.val
      · obtain ⟨h1, h2⟩ := hb_eq k hkpos hk0 hBk
        rw [hv1.2.2.2.2.2.2.2.2.2.2 k hkpos, hv2.2.2.2.2.2.2.2.2.2.2 k hkpos, h1, h2]
        dsimp only; rw [hd_succ]
      · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
        have hkeq : k = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
        subst hkeq
        obtain ⟨h1, h2⟩ := hb0_eq (by dsimp at hk0; omega) hn0 hBk
        rw [hv1.2.2.2.2.2.2.2.2.2.1 hn0, hv2.2.2.2.2.2.2.2.2.2.1 hn0, h1, h2]
        simp only [↓reduceIte]
        have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn0⟩ : Fin n).succ :=
          Fin.ext (by simp)
        rw [hs1, hd_succ]
    have hw_k : M.val π₁ (.w k.castSucc) = M.val π₂ (.w k.castSucc) := by
      rw [hv1.2.2.2.2.2.2.1 k, hv2.2.2.2.2.2.2.1 k, ← hw_eq k hk0]
      cases hwa : fullWAct π₁ k with
      | none => rfl
      | some ℓ =>
        dsimp only
        have hBℓ := hw_inB k hk0 ℓ hwa
        have hℓk : k.val ≤ ℓ.1.val := ℓ.2
        rcases eq_or_lt_of_le hℓk with heq | hlt
        · have hℓeq : ℓ.1 = k := Fin.ext heq.symm
          rw [hℓeq] at hBℓ ⊢; rw [hb_k hBℓ]
        · have hltm : n - 1 - ℓ.1.val < m := by have := ℓ.1.isLt; omega
          rw [(ih _ hltm ℓ.1 rfl (by omega)).2.1 hBℓ]
    have hw_succ : M.val π₁ (.w k.succ) = M.val π₂ (.w k.succ) := by
      by_cases hk1 : k.val + 1 < n
      · let k1 : Fin n := ⟨k.val + 1, hk1⟩
        have hs : k.succ = k1.castSucc := Fin.ext rfl
        rw [hs]
        exact (ih _ (by dsimp [k1]; have := k.isLt; omega) k1 rfl (by dsimp [k1]; omega)).2.2.1
      · have hlast : k.succ = Fin.last n :=
          Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
        rw [hlast, hv1.2.1, hv2.2.1]
    have hc_k : M.val π₁ (.c k.castSucc) = M.val π₂ (.c k.castSucc) := by
      rw [hv1.2.2.2.2.2.2.2.1 k, hv2.2.2.2.2.2.2.2.1 k, ← hc_eq k hk0]
      cases hca : fullCAct π₁ k with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hw_succ
      | true =>
        simp only [↓reduceIte]
        have h := hb_k (hc_inB k hk0 hca); dsimp only [M] at h; rw [h]
    have hd_k : M.val π₁ (.d k.castSucc) = M.val π₂ (.d k.castSucc) := by
      rw [hv1.2.2.2.2.2.2.2.2.1 k, hv2.2.2.2.2.2.2.2.2.1 k, ← hd_eq k hk0]
      cases hda : fullDAct π₁ k with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hw_succ
      | true =>
        simp only [↓reduceIte]
        have h := hc_k; dsimp only [M] at h; rw [h]
    exact ⟨hd_succ, hb_k, hw_k, hc_k, hd_k⟩

/-- Construct a weak-invariant twin policy for `B` from a `FullPhase2State B i π` or
`FullPhase3State B i π` by restoring `c, d, w` to `B` and `b_i` to `0` (`a^i_0`/`false`). -/
@[expose] def fullWeakTwin {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i : Fin n) :
    AbsorbingMDP.Policy (FullState n) (FullAction n)
  | .sink => ()
  | .bMinus _ => ()
  | .bPlus _ => ()
  | .w k =>
    if h : k.val < n then
      if k.val ≤ i.val then
        let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k.val ≤ j.val ∧ B j = true)
        if hne : S.Nonempty then
          let ℓ := S.min' hne
          have hℓ : k.val ≤ ℓ.val := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1
          mkFullWAct ⟨k.val, h⟩ (some ⟨ℓ, hℓ⟩)
        else
          mkFullWAct ⟨k.val, h⟩ none
      else π (.w k)
    else π (.w k)
  | .c k =>
    if h : k.val < n then mkFullCAct ⟨k.val, h⟩ (B ⟨k.val, h⟩) else π (.c k)
  | .d k =>
    if h : k.val < n then mkFullDAct ⟨k.val, h⟩ (B ⟨k.val, h⟩) else π (.d k)
  | .b k =>
    if h : 0 < k.val then
      if k = i then mkFullBAct k h (some 0)
      else π (.b k)
    else if k = i then (show (⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin n) = k from
      Fin.ext (Nat.eq_zero_of_not_pos h).symm) ▸
      mkFullB0Act (lt_of_le_of_lt (Nat.zero_le _) k.isLt) false else π (.b k)

theorem fullWAct_fullWeakTwin_of_gt {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) {i k : Fin n} (h : ¬k.val ≤ i.val) :
    fullWAct (fullWeakTwin B π i) k = fullWAct π k :=
  fullWAct_congr k (by simp only [fullWeakTwin, Fin.val_castSucc, k.isLt, h, ↓reduceDIte,
    ↓reduceIte])

theorem fullCAct_fullWeakTwin {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i k : Fin n) :
    fullCAct (fullWeakTwin B π i) k = B k :=
  fullCAct_eq_of_mk (by simp only [fullWeakTwin, Fin.val_castSucc, k.isLt, ↓reduceDIte])

theorem fullDAct_fullWeakTwin {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i k : Fin n) :
    fullDAct (fullWeakTwin B π i) k = B k :=
  fullDAct_eq_of_mk (by simp only [fullWeakTwin, Fin.val_castSucc, k.isLt, ↓reduceDIte])

theorem fullWeakTwin_isWeak {n : ℕ} {B : Fin n → Bool} {i : Fin n}
    {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hB : B i = false)
    (hw_hi : ∀ k : Fin n, i.val < k.val →
      match fullWAct π k with
      | none => ∀ j : Fin n, k ≤ j → B j = false
      | some ℓ => B ℓ.1 = true ∧ ∀ j : Fin n, k ≤ j → j < ℓ.1 → B j = false)
    (hb_oth : ∀ (k : Fin n) (hk : 0 < k.val), k ≠ i →
      if B k then fullBAct π k hk = none else ∃ j, fullBAct π k hk = some j)
    (hb0_oth : ∀ hn : 0 < n, (⟨0, hn⟩ : Fin n) ≠ i → fullB0Act hn π = B ⟨0, hn⟩) :
    FullWeakInvariant B (fullWeakTwin B π i) := by
  refine ⟨fun k ↦ ⟨fullCAct_fullWeakTwin B π i k, fullDAct_fullWeakTwin B π i k⟩,
    fun k ↦ ?_, fun hn ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hki : k.val ≤ i.val
    · set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k.val ≤ j.val ∧ B j = true)
      by_cases hne : S.Nonempty
      · have hact : fullWAct (fullWeakTwin B π i) k =
            some ⟨S.min' hne, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1⟩ :=
          fullWAct_eq_of_mk (by
            simp only [fullWeakTwin, Fin.val_castSucc, k.isLt, hki, hne, ↓reduceDIte, ↓reduceIte,
              S])
        rw [hact]
        refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2.2, fun j hkj hlt ↦ ?_⟩
        by_contra hBj
        have hBt : B j = true := by cases h : B j <;> simp_all
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hBt⟩
        exact absurd (Finset.min'_le _ j hmem) (not_le_of_gt hlt)
      · have hact : fullWAct (fullWeakTwin B π i) k = none :=
          fullWAct_eq_of_mk (by
            simp only [fullWeakTwin, Fin.val_castSucc, k.isLt, hki, hne, ↓reduceDIte, ↓reduceIte,
              S])
        rw [hact]
        intro j hkj
        by_contra hBj
        have hBt : B j = true := by cases h : B j <;> simp_all
        exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hBt⟩⟩
    · rw [fullWAct_fullWeakTwin_of_gt B π hki]; exact hw_hi k (by omega)
  · by_cases h0i : (⟨0, hn⟩ : Fin n) = i
    · rw [h0i, hB]
      exact fullB0Act_eq_of_mk (by simp only [fullWeakTwin, lt_irrefl, ↓reduceDIte, h0i,
        ↓reduceIte])
    · exact (fullB0Act_congr hn (by
        simp only [fullWeakTwin, lt_irrefl, ↓reduceDIte, h0i, ↓reduceIte])).trans (hb0_oth hn h0i)
  · by_cases hki : k = i
    · subst hki; simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, fullBAct_eq_of_mk (by simp only [fullWeakTwin, hk, ↓reduceDIte, ↓reduceIte])⟩
    · have heq : fullBAct (fullWeakTwin B π i) k hk = fullBAct π k hk :=
        fullBAct_congr k hk (by simp only [fullWeakTwin, hk, ↓reduceDIte, hki, ↓reduceIte])
      rw [heq]; exact hb_oth k hk hki

/-! ### Phase 0, Phase 1, Phase 2, Phase 3 single-step theorems -/

/-- Helper: unique greedy target of `b_k` (`k > 0`) under `FullWeakInvariant B π`. -/
private theorem full_weak_b_next {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π π' : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) (hstep : (fullMDP P hP).IsGreedyStep π π')
    (k : Fin n) (hk : 0 < k.val) (hBk : B k = false)
    (m : Fin (fullGadgetCount k.val + 1)) (hm : fullBAct π k hk = some m) :
    if hlt : m.val < fullGadgetCount k.val then
      fullBAct π' k hk = some ⟨m.val + 1, by omega⟩
    else fullBAct π' k hk = none := by
  have hsw : (fullMDP P hP).Switchable π (.b k) := (lemma_switchable hP hW (.b k)).mpr ⟨k, rfl, hBk⟩
  have hmax := ((AbsorbingMDP.isGreedyStep_iff ..).mp hstep (.b k)).2 hsw
  have hpa := prop_action1 hP hW k hk m hm
  split_ifs with hlt
  · simp only [hlt, ↓reduceDIte] at hpa
    by_contra hne
    have ha : π' (.b k) ≠ mkFullBAct k hk (some ⟨m.val + 1, by omega⟩) := by
      intro h; apply hne; rw [← fullBAct_mk π' k hk] at h
      exact mkFullBAct_injective k hk h
    linarith [hpa.2 _ ha, hmax (mkFullBAct k hk (some ⟨m.val + 1, by omega⟩))]
  · simp only [hlt, ↓reduceDIte] at hpa
    by_contra hne
    have ha : π' (.b k) ≠ mkFullBAct k hk none := by
      intro h; apply hne; rw [← fullBAct_mk π' k hk] at h
      exact mkFullBAct_injective k hk h
    linarith [hpa.2 _ ha, hmax (mkFullBAct k hk none)]

/-- **Phase 0 step** (`greedy.tex:468-470`): if `FullWeakInvariant B π` holds with least zero bit
`i > 0` and every `k ∉ B` selects `a^k_m` with `m < f(i)`, then one greedy step increments every
`b_k` (`k ∉ B`) to `a^k_{m+1}` and keeps all other states fixed. -/
theorem full_phase0_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n} (hi0 : 0 < i.val)
    (hmin : (∀ j : Fin n, j < i → B j = true) ∧ B i = false)
    (m : ℕ) (hm : m < fullGadgetCount i.val)
    {π π' : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π)
    (hb_eq : ∀ (k : Fin n) (hk : 0 < k.val), B k = false →
      ∃ hlt : m < fullGadgetCount k.val + 1, fullBAct π k hk = some ⟨m, hlt⟩)
    (hstep : (fullMDP P hP).IsGreedyStep π π') :
    FullWeakInvariant B π' ∧
    (∀ (k : Fin n) (hk : 0 < k.val), B k = false →
      ∃ hlt : m + 1 < fullGadgetCount k.val + 1, fullBAct π' k hk = some ⟨m + 1, hlt⟩) := by
  have hstep' := (AbsorbingMDP.isGreedyStep_iff ..).mp hstep
  have hsw := lemma_switchable hP hW
  have hfix : ∀ s : FullState n, (∀ k : Fin n, s = .b k → B k = true) → π' s = π s := fun s hs ↦
    (hstep' s).1 (by rw [hsw s]; rintro ⟨k, rfl, hBk⟩; exact absurd (hs k rfl) (by simp [hBk]))
  have hnext : ∀ (k : Fin n) (hk : 0 < k.val), B k = false →
      ∃ hlt : m + 1 < fullGadgetCount k.val + 1, fullBAct π' k hk = some ⟨m + 1, hlt⟩ := by
    intro k hk hBk
    obtain ⟨hlt, hact⟩ := hb_eq k hk hBk
    have hki : i.val ≤ k.val := by
      by_contra hlti
      have : k < i := by change k.val < i.val; omega
      exact absurd (hmin.1 k this) (by simp [hBk])
    have hm_lt : m < fullGadgetCount k.val := by rw [fullGadgetCount_eq] at hm ⊢; omega
    have hres := full_weak_b_next hP hW hstep k hk hBk ⟨m, hlt⟩ hact
    simp only [hm_lt, ↓reduceDIte] at hres
    exact ⟨by omega, hres⟩
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun hn ↦ ?_, fun k hk ↦ ?_⟩, hnext⟩
  · have hc := fullCAct_congr k (hfix _ (fun _ h ↦ by cases h))
    have hd := fullDAct_congr k (hfix _ (fun _ h ↦ by cases h))
    rw [hc, hd]; exact hW.1 k
  · rw [fullWAct_congr k (hfix _ (fun _ h ↦ by cases h))]; exact hW.2.1 k
  · have hB0 : B ⟨0, hn⟩ = true := hmin.1 ⟨0, hn⟩ hi0
    have hb0 := fullB0Act_congr hn (hfix _ (fun j hj ↦ by
      have : j = ⟨0, hn⟩ := (FullState.b.inj hj).symm; rw [this, hB0]))
    rw [hb0]; exact hW.2.2.1 hn
  · cases hBk : B k with
    | true =>
      have hb := fullBAct_congr k hk (hfix _ (fun j hj ↦ by
        have : j = k := (FullState.b.inj hj).symm; rw [this, hBk]))
      have := hW.2.2.2 k hk; simp only [hBk, ↓reduceIte] at this ⊢
      rw [hb]; exact this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlt, hact⟩ := hnext k hk hBk
      exact ⟨⟨m + 1, hlt⟩, hact⟩

/-- **Phase 1 step** (`greedy.tex:471-473`): when `FullWeakInvariant B π` holds with least zero bit
`i` and either `i = 0` or every `k ∉ B` selects `a^k_{f(i)}`, one greedy step transitions to
`FullPhase2State B i π'`. -/
theorem full_phase1_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n}
    (hmin : (∀ j : Fin n, j < i → B j = true) ∧ B i = false)
    {π π' : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π)
    (hb_ready : ∀ (k : Fin n) (hk : 0 < k.val), B k = false →
      ∃ hlt : (if i.val = 0 then 0 else fullGadgetCount i.val) < fullGadgetCount k.val + 1,
        fullBAct π k hk = some ⟨if i.val = 0 then 0 else fullGadgetCount i.val, hlt⟩)
    (hstep : (fullMDP P hP).IsGreedyStep π π') :
    FullPhase2State B i π' := by
  have hstep' := (AbsorbingMDP.isGreedyStep_iff ..).mp hstep
  have hsw := lemma_switchable hP hW
  have hfix : ∀ s : FullState n, (∀ k : Fin n, s = .b k → B k = true) → π' s = π s := fun s hs ↦
    (hstep' s).1 (by rw [hsw s]; rintro ⟨k, rfl, hBk⟩; exact absurd (hs k rfl) (by simp [hBk]))
  refine ⟨hmin.1, hmin.2, fun k ↦ ?_, fun k ↦ ?_, fun hn ↦ ?_, fun k hk ↦ ?_⟩
  · have hc := fullCAct_congr k (hfix _ (fun _ h ↦ by cases h))
    have hd := fullDAct_congr k (hfix _ (fun _ h ↦ by cases h))
    rw [hc, hd]; exact hW.1 k
  · rw [fullWAct_congr k (hfix _ (fun _ h ↦ by cases h))]; exact hW.2.1 k
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      have hsw0 : (fullMDP P hP).Switchable π (.b ⟨0, hn⟩) :=
        (hsw (.b ⟨0, hn⟩)).mpr ⟨⟨0, hn⟩, rfl, by rw [← hi_eq]; exact hmin.2⟩
      have hmax := (hstep' (.b ⟨0, hn⟩)).2 hsw0
      have hπ := fullMDP_isProper_of_weak hP hW
      have _hveq := fullMDP_val_eqs hP hπ
      have hcur : fullB0Act hn π = false := by rw [hW.2.2.1 hn, ← hi_eq, hmin.2]
      have hlt : (fullMDP P hP).val π (.b ⟨0, hn⟩) <
          (fullMDP P hP).appeal π (.b ⟨0, hn⟩) (mkFullB0Act hn true) := by
        obtain ⟨_, a, ha⟩ := (AbsorbingMDP.switchable_iff ..).mp hsw0
        obtain ⟨ca, hca⟩ := exists_eq_mkFullB0Act hn a
        rw [hca] at ha
        cases ca with
        | true => exact ha
        | false => rw [← hcur, fullB0Act_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
      cases hnext0 : fullB0Act hn π' with
      | true => rfl
      | false =>
        have hle := hmax (mkFullB0Act hn true)
        rw [← fullB0Act_mk hn π', hnext0, ← hcur, fullB0Act_mk, hπ.appeal_self] at hle
        linarith
    · have hB0 : B ⟨0, hn⟩ = true := hmin.1 ⟨0, hn⟩ (Nat.pos_of_ne_zero hi0)
      have hb0 := fullB0Act_congr hn (hfix _ (fun j hj ↦ by
        have : j = ⟨0, hn⟩ := (FullState.b.inj hj).symm; rw [this, hB0]))
      rw [hb0, hW.2.2.1 hn, hB0]
  · by_cases hki : k = i
    · subst hki
      simp only [fullAddBit, ↓reduceIte]
      obtain ⟨hlt, hact⟩ := hb_ready k hk hmin.2
      have hk0 : k.val ≠ 0 := by omega
      simp only [hk0, ↓reduceIte] at hact
      have hres := full_weak_b_next hP hW hstep k hk hmin.2 _ hact
      have hnotlt : ¬(fullGadgetCount k.val < fullGadgetCount k.val) := lt_irrefl _
      simp only [hnotlt, ↓reduceDIte] at hres
      exact hres
    · dsimp only [fullAddBit]; simp only [hki, ↓reduceIte]
      cases hBk : B k with
      | true =>
        simp only [↓reduceIte]
        have hb := fullBAct_congr k hk (hfix _ (fun j hj ↦ by
          have : j = k := (FullState.b.inj hj).symm; rw [this, hBk]))
        have := hW.2.2.2 k hk; simp only [hBk, ↓reduceIte] at this
        rw [hb]; exact this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlt, hact⟩ := hb_ready k hk hBk
        have hlt_k : (if i.val = 0 then 0 else fullGadgetCount i.val) < fullGadgetCount k.val := by
          split_ifs with hi0
          · rw [fullGadgetCount_eq]; omega
          · have hlti : i.val < k.val := by
              by_contra hle
              have : k < i := lt_of_le_of_ne (by change k.val ≤ i.val; omega) hki
              exact absurd (hmin.1 k this) (by simp [hBk])
            rw [fullGadgetCount_eq, fullGadgetCount_eq]; omega
        have hres := full_weak_b_next hP hW hstep k hk hBk _ hact
        simp only [hlt_k, ↓reduceDIte] at hres
        refine ⟨by split_ifs at hlt_k ⊢ <;> omega, ?_⟩
        rw [hres]; congr 1; ext; split_ifs <;> simp

/-- Helper for `full_phase2_step`: greedy increment of `b_k` when `k ∉ B ∪ {i}`. -/
private theorem full_phase2_b_notB {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n}
    {π π' πW : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP2 : FullPhase2State B i π)
    (hW : FullWeakInvariant B πW)
    (hπ : (fullMDP P hP).IsProper π)
    (hstep : ∀ s : FullState n,
      (¬(fullMDP P hP).Switchable π s → π' s = π s) ∧
      ((fullMDP P hP).Switchable π s →
        ∀ a : FullAction n s,
          (fullMDP P hP).appeal π s a ≤ (fullMDP P hP).appeal π s (π' s)))
    (hw_eq : ∀ k : Fin (n + 1), (fullMDP P hP).val π (.w k) = (fullMDP P hP).val πW (.w k))
    (hd_eq : ∀ k : Fin (n + 1), (fullMDP P hP).val π (.d k) = (fullMDP P hP).val πW (.d k))
    (hb_eq : ∀ k : Fin n, B k = true → (fullMDP P hP).val π (.b k) = (fullMDP P hP).val πW (.b k))
    (hn0 : 0 < n)
    (hval_bi : (fullMDP P hP).val π (.b i) = P.r i + (fullMDP P hP).val πW (.d i.succ))
    (hval_b0_nn : 0 ≤ (fullMDP P hP).val π (.b ⟨0, hn0⟩))
    (hval_bk_notB : ∀ (k : Fin n) (hk : 0 < k.val), fullAddBit B i k = false →
      ∃ m : Fin (fullGadgetCount k.val + 1),
        fullBAct π k hk = some m ∧
        (fullMDP P hP).val π (.b k) = (fullMDP P hP).val π (.b ⟨0, hn0⟩) + P.δ k m)
    (k : Fin n) (hk : 0 < k.val) (haddf : fullAddBit B i k = false) :
    ∃ hm : (if i.val = 0 then 2 else fullGadgetCount i.val + 2) < fullGadgetCount k.val + 1,
      fullBAct π' k hk = some ⟨if i.val = 0 then 2 else fullGadgetCount i.val + 2, hm⟩ := by
  set M := fullMDP P hP
  have hveq := fullMDP_val_eqs hP hπ
  have hπW := fullMDP_isProper_of_weak hP hW
  have hveqW := fullMDP_val_eqs hP hπW
  have hvbW := prop_valbound hP hW
  have hmin := hP2.1; have hBi := hP2.2.1
  obtain ⟨m, hact, hval_bk⟩ := hval_bk_notB k hk haddf
  have hki : k ≠ i := fun h ↦ by simp [fullAddBit, h] at haddf
  have hBk : B k = false := by simpa [fullAddBit, hki] using haddf
  have hm_eq : m.val = if i.val = 0 then 1 else fullGadgetCount i.val + 1 := by
    have := hP2.2.2.2.2.2 k hk; simp only [haddf, Bool.false_eq_true, ↓reduceIte] at this
    obtain ⟨hm', hact'⟩ := this
    rw [hact] at hact'; exact congr_arg Fin.val (Option.some.inj hact')
  have hlt_k : m.val + 1 < fullGadgetCount k.val + 1 := by
    rw [hm_eq]
    split_ifs with hi0
    · rw [fullGadgetCount_eq]; omega
    · have hlti : i.val < k.val := by
        by_contra hle
        have : k < i := lt_of_le_of_ne (not_lt.mp hle) hki
        exact absurd (hmin k this) (by simp [hBk])
      rw [fullGadgetCount_eq, fullGadgetCount_eq]; omega
  let j1 : Fin (fullGadgetCount k.val + 1) := ⟨m.val + 1, hlt_k⟩
  have hm_lt_j1 : m < j1 := by change m.val < m.val + 1; omega
  have hδ_pos : 0 < P.δ k j1 - P.δ k m := sub_pos.mpr (hP.hδ_mono k hk hm_lt_j1)
  have hp1_pos : 0 < P.p k j1 := hP.hp_pos k j1 (by dsimp [j1]; omega)
  have happ_j : ∀ j' : Fin (fullGadgetCount k.val + 1), 0 < j'.val →
      M.appeal π (.b k) (mkFullBAct k hk (some j')) =
        M.val π (.b k) + P.p k j' * (P.δ k j' - P.δ k m) := fun j' hj' ↦ by
    rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j' hj', hval_bk]; ring
  have happ_j1 := happ_j j1 (by dsimp [j1]; omega)
  have hgt : M.val π (.b k) < M.appeal π (.b k) (mkFullBAct k hk (some j1)) := by
    rw [happ_j1]; nlinarith
  have hsw : M.Switchable π (.b k) :=
    (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt⟩
  have hbest : ∀ a : FullAction n (.b k), a ≠ mkFullBAct k hk (some j1) →
      M.appeal π (.b k) a < M.appeal π (.b k) (mkFullBAct k hk (some j1)) := fun a ha ↦ by
    obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
    cases ca with
    | none =>
      rw [(fullMDP_appeal hP π).2.2.2.2.2.1 k hk, hveq.2.2.2.2.2.1 ⟨k, hk⟩, hd_eq, happ_j1]
      have hd_ub := (hvbW.2.2 k).2
      have hsum_le :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x) ≤
          ∑ x ∈ Finset.univ.filter (k < ·), P.r x := by
        calc ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x)
            ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), P.r x :=
              Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
          _ ≤ ∑ x ∈ Finset.univ.filter (k < ·), P.r x :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
                (fun x _ _ ↦ (hP.hr_pos x).le)
      have hvbk_nn : 0 ≤ M.val π (.b k) := by
        rw [hval_bk]; linarith [hP.hδ_nonneg k hk m]
      have hα := hP.hα_vs_gadget k hk m j1 hm_lt_j1
      have hαp := hP.hα_pos k
      nlinarith
    | some j' =>
      by_cases hj'0 : j'.val = 0
      · have hj'z : j' = 0 := Fin.ext hj'0; subst hj'z
        have hwb : M.val πW (.b ⟨0, hn0⟩) = M.val πW (.w 0) := lemma_wb hn0 hP hW
        rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk, hw_eq, ← hwb]
        have hw_le : M.val πW (.b ⟨0, hn0⟩) ≤ M.val π (.b ⟨0, hn0⟩) := by
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
            rw [hwb, ← hi_eq, hval_bi]
            have hdw : M.val πW (.w (⟨0, hn0⟩ : Fin n).succ) - 2 * P.εMax ≤
                M.val πW (.d (⟨0, hn0⟩ : Fin n).succ) := val_d_ge_w hP hW ⟨0, hn0⟩
            have hw01 : M.val πW (.w 0) = M.val πW (.w (⟨0, hn0⟩ : Fin n).succ) := by
              have := hwb
              rw [hveqW.2.2.2.2.2.2.2.2.2.1 hn0, hW.2.2.1 hn0, ← hi_eq, hBi] at this
              simpa [Fin.succ] using this.symm
            rw [hi_eq, hw01]; linarith [hP.h4eps ⟨0, hn0⟩, hP.hc_zero hn0, hP.hεMax_pos]
          · have hB0 : B ⟨0, hn0⟩ = true := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
            rw [hb_eq ⟨0, hn0⟩ hB0]
        have hδm : 0 ≤ P.δ k m := hP.hδ_nonneg k hk m
        linarith
      · rw [happ_j j' (Nat.pos_of_ne_zero hj'0), happ_j1]
        rcases lt_trichotomy j' j1 with hlt | rfl | hgt'
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq'
          · have hneg := mul_neg_of_pos_of_neg (hP.hp_pos k j' (Nat.pos_of_ne_zero hj'0))
              (sub_neg.mpr (hP.hδ_mono k hk hlt'))
            have _hpos := mul_pos hp1_pos hδ_pos
            linarith
          · have : j' = m := Fin.ext heq'; subst this; rw [sub_self, mul_zero]
            have _hpos := mul_pos hp1_pos hδ_pos
            linarith
        · exact absurd rfl ha
        · linarith [hP.haction1_step k hk m j1 j' hm_lt_j1 hgt']
  have hmax := (hstep (.b k)).2 hsw
  have hnext_eq : fullBAct π' k hk = some j1 := by
    by_contra hne
    have ha : π' (.b k) ≠ mkFullBAct k hk (some j1) := fun h ↦ hne (fullBAct_eq_of_mk h)
    linarith [hbest _ ha, hmax (mkFullBAct k hk (some j1))]
  refine ⟨by rw [hm_eq] at hlt_k; split_ifs at hlt_k ⊢ <;> omega, ?_⟩
  rw [hnext_eq]; congr 1; ext; dsimp [j1]; rw [hm_eq]; split_ifs <;> omega

/-- **Phase 2 step** (`greedy.tex:474-489`): from `FullPhase2State B i π`, one greedy step
transitions to `FullPhase3State B i π'`. -/
theorem full_phase2_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n}
    {π π' : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP2 : FullPhase2State B i π)
    (hstep : (fullMDP P hP).IsGreedyStep π π') :
    FullPhase3State B i π' := by
  have hπ := fullPhase2_isProper hP hP2
  have hveq := fullMDP_val_eqs hP hπ
  have hmin := hP2.1; have hBi := hP2.2.1
  -- Build weak-invariant twin `πW` for `B` agreeing with `π` on all `w, c, d` and all `b_k (k ∈
  -- B)`.
  let πW := fullWeakTwin B π i
  have hW : FullWeakInvariant B πW := fullWeakTwin_isWeak hBi
    (fun k _ ↦ hP2.2.2.2.1 k)
    (fun k hk hki ↦ by
      have := hP2.2.2.2.2.2 k hk
      dsimp [fullAddBit] at this; simp only [hki, ↓reduceIte] at this
      cases hBk : B k with
      | true => simp only [hBk, ↓reduceIte] at this ⊢; exact this
      | false =>
        simp only [hBk, Bool.false_eq_true, ↓reduceIte] at this ⊢
        obtain ⟨hm, hact⟩ := this; exact ⟨_, hact⟩)
    (fun hn h0i ↦ by
      have hB0 : B ⟨0, hn⟩ = true := hmin ⟨0, hn⟩
        (show (0 : ℕ) < i.val from Nat.pos_of_ne_zero fun h ↦ h0i (Fin.ext h.symm))
      rw [hB0, hP2.2.2.2.2.1 hn])
  have hπW := fullMDP_isProper_of_weak hP hW
  have hveqW := fullMDP_val_eqs hP hπW
  have hvbW := prop_valbound hP hW
  set M := fullMDP P hP
  rw [AbsorbingMDP.isGreedyStep_iff] at hstep
  -- Transfer values on all `w, c, d` and all `b_k` (`k ∈ B`) from `πW` to `π`.
  have hval_eq := fullMDP_val_eq_above hP hπ hπW 0
    (fun k _ ↦ by
      show fullWAct π k = fullWAct πW k
      by_cases hki : k.val ≤ i.val
      · -- Both `π` and `πW` pick `min {ℓ ≥ k | B ℓ = true}`!
        have hs1 := hP2.2.2.2.1 k; have hs2 := hW.2.1 k
        cases h1 : fullWAct π k <;> cases h2 : fullWAct πW k
        · rfl
        · rename_i ℓ2; rw [h1] at hs1; rw [h2] at hs2; dsimp only at hs1 hs2
          exact absurd (hs1 ℓ2.1 ℓ2.2) (by simp [hs2.1])
        · rename_i ℓ1; rw [h1] at hs1; rw [h2] at hs2; dsimp only at hs1 hs2
          exact absurd (hs2 ℓ1.1 ℓ1.2) (by simp [hs1.1])
        · rename_i ℓ1 ℓ2; rw [h1] at hs1; rw [h2] at hs2; dsimp only at hs1 hs2
          congr 1; apply Subtype.ext
          rcases lt_trichotomy ℓ1.1 ℓ2.1 with hlt | heq | hgt
          · exact absurd (hs2.2 ℓ1.1 ℓ1.2 hlt) (by simp [hs1.1])
          · exact heq
          · exact absurd (hs1.2 ℓ2.1 ℓ2.2 hgt) (by simp [hs2.1])
      · exact (fullWAct_fullWeakTwin_of_gt B π hki).symm)
    (fun k _ ℓ h ↦ by have hs := hP2.2.2.2.1 k; rw [h] at hs; exact hs.1)
    (fun k _ ↦ by rw [(hP2.2.2.1 k).1, fullCAct_fullWeakTwin])
    (fun k _ h ↦ by rw [← (hP2.2.2.1 k).1]; exact h)
    (fun k _ ↦ by rw [(hP2.2.2.1 k).2, fullDAct_fullWeakTwin])
    (fun _ hn hB0 ↦ ⟨hP2.2.2.2.2.1 hn, by rw [hW.2.2.1 hn, hB0]⟩)
    (fun k hk _ hBk ↦ by
      have h1 := hP2.2.2.2.2.2 k hk
      have h2 := hW.2.2.2 k hk
      dsimp [fullAddBit] at h1
      have hki : k ≠ i := fun h ↦ by rw [h, hBi] at hBk; simp at hBk
      simp only [hki, ↓reduceIte, hBk] at h1 h2
      exact ⟨h1, h2⟩)
  have hw_eq : ∀ k : Fin (n + 1), M.val π (.w k) = M.val πW (.w k) := fun k ↦
    (hval_eq.1 k (Nat.zero_le _)).1
  have hc_eq : ∀ k : Fin (n + 1), M.val π (.c k) = M.val πW (.c k) := fun k ↦
    (hval_eq.1 k (Nat.zero_le _)).2.1
  have hd_eq : ∀ k : Fin (n + 1), M.val π (.d k) = M.val πW (.d k) := fun k ↦
    (hval_eq.1 k (Nat.zero_le _)).2.2
  have hb_eq : ∀ k : Fin n, B k = true → M.val π (.b k) = M.val πW (.b k) := fun k hBk ↦
    hval_eq.2 k (Nat.zero_le _) hBk
  have hrc_nn : ∀ j : Fin n, 0 ≤ P.r j - P.c j := fun j ↦ by
    have hrc := hP.hrewcost j
    have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < j), P.r k :=
      Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
    have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
  have hsum_nn : ∀ (S : Finset (Fin n)), 0 ≤ ∑ j ∈ S, (P.r j - P.c j) := fun S ↦
    Finset.sum_nonneg fun j _ ↦ hrc_nn j
  have hunion_le : ∀ (s₁ s₂ : Finset (Fin n)),
      ∑ x ∈ s₁ ∪ s₂, (P.r x - P.c x) ≤
        (∑ x ∈ s₁, (P.r x - P.c x)) + ∑ x ∈ s₂, (P.r x - P.c x) := fun s₁ s₂ ↦ by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun x ↦ P.r x - P.c x)
    have hnn := hsum_nn (s₁ ∩ s₂)
    linarith
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  -- Exact value of `b_i` and upper bound on `b_0` at `π`!
  have hval_bi : M.val π (.b i) = P.r i + M.val πW (.d i.succ) := by
    by_cases hi0 : 0 < i.val
    · have h1 := hP2.2.2.2.2.2 i hi0; simp only [fullAddBit, ↓reduceIte] at h1
      rw [hveq.2.2.2.2.2.2.2.2.2.2 i hi0, h1]; dsimp only; rw [hd_eq i.succ]
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
      subst hi_eq
      rw [hveq.2.2.2.2.2.2.2.2.2.1 hn0, hP2.2.2.2.2.1 hn0]
      simp only [↓reduceIte]
      have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn0⟩ : Fin n).succ :=
        Fin.ext (by simp)
      rw [hs1, hd_eq]
  have hval_b0_ub : M.val π (.b ⟨0, hn0⟩) ≤
      P.r ⟨0, hn0⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true),
        (P.r j - P.c j) := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
      rw [← hi_eq, hval_bi]
      have := (hvbW.2.2 i).2; linarith
    · have hB0 : B ⟨0, hn0⟩ = true := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
      rw [hb_eq ⟨0, hn0⟩ hB0]
      have hmp : M.val πW (.b ⟨0, hn0⟩) ≤ _ := prop_maxval hn0 hP hW
      exact hmp
  have hval_b0_nn : 0 ≤ M.val π (.b ⟨0, hn0⟩) := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
      rw [← hi_eq, hval_bi]
      have hlo := (hvbW.2.2 i).1
      have hrc := hP.hrewcost i
      have hsn : 0 ≤ ∑ m ∈ Finset.univ.filter (· < i), P.r m :=
        Finset.sum_nonneg fun m _ ↦ (hP.hr_pos m).le
      have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
      have := hP.hεMax_pos; have := hP.hδMax_pos; have := hP.hc_nonneg i
      nlinarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))]
    · have hB0 : B ⟨0, hn0⟩ = true := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
      rw [hb_eq ⟨0, hn0⟩ hB0]
      have hlo := (hvbW.1 ⟨0, hn0⟩ hB0).1
      have hrc := hP.hrewcost ⟨0, hn0⟩; rw [hP.hc_zero, sub_zero] at hrc
      have hsn : 0 ≤ ∑ m ∈ Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n)), P.r m :=
        Finset.sum_nonneg fun m _ ↦ (hP.hr_pos m).le
      have := hP.hδMax_pos
      simp only [Nat.sub_zero] at hlo
      linarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true))]
  -- Bound on every `b_k` (`k ∉ B ∪ {i}`): `val π (b_k) = val π (b_0) + δ k m_k`.
  have hval_bk_notB : ∀ (k : Fin n) (hk : 0 < k.val), fullAddBit B i k = false →
      ∃ m : Fin (fullGadgetCount k.val + 1),
        fullBAct π k hk = some m ∧ M.val π (.b k) = M.val π (.b ⟨0, hn0⟩) + P.δ k m := by
    intro k hk hadd
    have hact := hP2.2.2.2.2.2 k hk; simp only [hadd, Bool.false_eq_true, ↓reduceIte] at hact
    obtain ⟨hm, heq⟩ := hact
    refine ⟨_, heq, ?_⟩
    rw [hveq.2.2.2.2.2.2.2.2.2.2 k hk, heq]
    have hpos : (if i.val = 0 then 1 else fullGadgetCount i.val + 1) ≠ 0 := by split_ifs <;> omega
    dsimp only; rw [ite_eq_right hpos]
  -- Useful lower bound: `val π (b_i) - c(i) > val π (b_ℓ) - c(ℓ)` for all `ℓ ≠ i`, and `> 0`.
  have hbi_dom_B : ∀ ℓ : Fin n, ℓ ≠ i → B ℓ = true →
      M.val π (.b ℓ) - P.c ℓ < M.val π (.b i) - P.c i := by
    intro ℓ hℓi hBℓ
    rw [hb_eq ℓ hBℓ, hval_bi]
    have hlo := (hvbW.2.2 i).1
    have hhi := (hvbW.1 ℓ hBℓ).2
    rcases lt_or_gt_of_ne hℓi with hlt | hgt
    · -- `ℓ < i`: bound `∑_{j > ℓ, j ∈ B} (r j - c j) + r ℓ - c ℓ` by `∑_{j < i} r j + ...`
      have hsub :
          insert ℓ (Finset.univ.filter (fun j : Fin n ↦ ℓ < j ∧ B j = true)) ⊆
          (Finset.univ.filter (· < i)) ∪ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧
            B j = true)) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hj ⊢
        rcases hj with rfl | ⟨_, hBj⟩
        · exact .inl hlt
        · rcases lt_trichotomy j i with h1 | rfl | h2
          · exact .inl h1
          · simp [hBi] at hBj
          · exact .inr ⟨h2, hBj⟩
      have hnm : ℓ ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ < j ∧ B j = true) := by simp
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
        fun x _ _ ↦ hrc_nn x
      rw [Finset.sum_insert hnm] at h1
      have h2 := hunion_le (Finset.univ.filter (· < i))
        (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))
      have h3 : ∑ j ∈ Finset.univ.filter (· < i), (P.r j - P.c j) ≤
          ∑ j ∈ Finset.univ.filter (· < i), P.r j :=
        Finset.sum_le_sum fun j _ ↦ by linarith [hP.hc_nonneg j]
      have hrc := hP.hrewcost i
      have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
      have := hP.hεMax_pos; have := hP.hδMax_pos
      nlinarith
    · -- `i < ℓ`: `insert ℓ {j > ℓ, j ∈ B} ⊆ {j > i, j ∈ B}`!
      have hsub :
          insert ℓ (Finset.univ.filter (fun j : Fin n ↦ ℓ < j ∧ B j = true)) ⊆
          Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | ⟨hgt', hBj⟩
        · exact ⟨hgt, hBℓ⟩
        · exact ⟨lt_trans hgt hgt', hBj⟩
      have hnm : ℓ ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ < j ∧ B j = true) := by simp
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
        fun x _ _ ↦ hrc_nn x
      rw [Finset.sum_insert hnm] at h1
      have hrc := hP.hrewcost i
      have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
        Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
      have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
      have := hP.hεMax_pos; have := hP.hδMax_pos
      nlinarith
  have hbi_dom_notB : ∀ (ℓ : Fin n) (_hℓ0 : 0 < ℓ.val), fullAddBit B i ℓ = false →
      ∀ k : Fin n, k ≤ ℓ → M.val π (.b ℓ) - P.c ℓ < M.val πW (.w k.castSucc) := by
    intro ℓ hℓ0 hadd k hkℓ
    obtain ⟨m, _, hvm⟩ := hval_bk_notB ℓ hℓ0 hadd
    have hwk_lo := (hvbW.2.1 k).1
    have hsub :
        insert (⟨0, hn0⟩ : Fin n)
          (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
        (Finset.univ.filter (· < ℓ)) ∪ (Finset.univ.filter (fun x : Fin n ↦ k ≤ x ∧
          B x = true)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hx ⊢
      rcases hx with rfl | ⟨_, hBx⟩
      · exact .inl hℓ0
      · by_cases hlt : x < ℓ
        · exact .inl hlt
        · exact .inr ⟨le_trans hkℓ (not_lt.mp hlt), hBx⟩
    have h0nm : (⟨0, hn0⟩ : Fin n) ∉
        Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
    have h1 : P.r ⟨0, hn0⟩ +
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
            (P.r x - P.c x) =
        ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
          (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)),
            (P.r x - P.c x) := by
      rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
      fun x _ _ ↦ hrc_nn x
    have h3 := hunion_le (Finset.univ.filter (· < ℓ))
      (Finset.univ.filter (fun x : Fin n ↦ k ≤ x ∧ B x = true))
    have h4 : ∑ x ∈ Finset.univ.filter (· < ℓ), (P.r x - P.c x) ≤
        ∑ x ∈ Finset.univ.filter (· < ℓ), P.r x :=
      Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
    have hcost := hP.hcost ℓ hℓ0
    have hle_n : ((n - k.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.val
    have hδ := hP.hδ_le ℓ m
    have := hP.hεMax_pos; nlinarith
  have hbi_pos : 0 < M.val π (.b i) - P.c i := by
    rw [hval_bi]
    have hlo := (hvbW.2.2 i).1
    have hrc := hP.hrewcost i
    have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
      Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
    have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
    have := hP.hεMax_pos; have := hP.hδMax_pos
    nlinarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))]
  have hbi_gt_w : ∀ k : Fin n, k ≤ i → M.val πW (.w k.castSucc) < M.val π (.b i) - P.c i := by
    intro k _hki
    rw [hveqW.2.2.2.2.2.2.1 k]
    cases hwa : fullWAct πW k with
    | none => exact hbi_pos
    | some ℓ =>
      dsimp only
      have hspec := hW.2.1 k; rw [hwa] at hspec; dsimp only at hspec
      have hℓi : ℓ.1 ≠ i := fun h ↦ by rw [h, hBi] at hspec; simp at hspec
      rw [← hb_eq ℓ.1 hspec.1]
      exact hbi_dom_B ℓ.1 hℓi hspec.1
  -- Now verify every state's greedy transition from `π` to `π'`!
  have hbit_val : ∀ j : Fin n, M.val π (fullBitEntry j) = M.val π (.b j) - P.c j := fun j ↦ by
    by_cases hj0 : 0 < j.val
    · rw [fullBitEntry_of_pos hj0]; exact hveq.2.2.2.2.1 ⟨j, hj0⟩
    · rw [fullBitEntry_of_zero (Nat.eq_zero_of_not_pos hj0)]
      have h0 : j = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
      rw [h0, hP.hc_zero, sub_zero]
  have hbi_dom_all : ∀ ℓ : Fin n, ℓ ≠ i → M.val π (.b ℓ) - P.c ℓ < M.val π (.b i) - P.c i := by
    intro ℓ hℓi
    cases hBℓ : B ℓ with
    | true => exact hbi_dom_B ℓ hℓi hBℓ
    | false =>
      have hℓ0 : 0 < ℓ.val := by
        by_contra h0
        have h0eq : ℓ = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
        have hi0 : i.val ≠ 0 := fun hi0' ↦ hℓi (by rw [h0eq]; exact (Fin.ext hi0').symm)
        have := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
        rw [h0eq] at hBℓ; simp [hBℓ] at this
      have hadd : fullAddBit B i ℓ = false := by simp [fullAddBit, hℓi, hBℓ]
      exact lt_trans (hbi_dom_notB ℓ hℓ0 hadd ℓ le_rfl) (by
        have hlo := (hvbW.2.2 i).1; have hhi := (hvbW.2.1 ℓ).2
        have hlt_i : i < ℓ := by
          by_contra hle; have h1 : ℓ < i := lt_of_le_of_ne (not_lt.mp hle) hℓi
          exact absurd (hmin ℓ h1) (by simp [hBℓ])
        have hsub : Finset.univ.filter (fun j : Fin n ↦ ℓ ≤ j ∧ B j = true) ⊆
            Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨lt_of_lt_of_le hlt_i hj.1, hj.2⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
          fun x _ _ ↦ hrc_nn x
        rw [hval_bi]
        have hrc := hP.hrewcost i
        have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
          Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
        have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
        have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith)
  -- Also prove `c_k` (`k ≠ i`), `d_k` (all `k`), `w_k` (`k > i`), `b_k` (`k ∈ B ∪ {i}`) are not
  -- switchable.
  have hnot_sw_c : ∀ k : Fin n, k ≠ i → ¬M.Switchable π (.c k.castSucc) := fun k hki ↦ by
    have hswW := (lemma_switchable hP hW (.c k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
    rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
    obtain ⟨ca, rfl⟩ := exists_eq_mkFullCAct k a
    cases ca with
    | false =>
      rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 k, hc_eq, hw_eq] at ha
      exact hswW ⟨by simp, mkFullCAct k false, by
        rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.1 k]⟩
    | true =>
      cases hBk : B k with
      | true =>
        have hC : fullCAct π k = true := by rw [(hP2.2.2.1 k).1, hBk]
        rw [← hC, fullCAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
      | false =>
        have hC : fullCAct π k = false := by rw [(hP2.2.2.1 k).1, hBk]
        have hk0 : 0 < k.val := by
          by_contra h0
          have h0eq : k = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
          have hi0 : i.val ≠ 0 := fun hi0' ↦ hki (by rw [h0eq]; exact (Fin.ext hi0').symm)
          have := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
          rw [h0eq] at hBk; simp [hBk] at this
        have hadd : fullAddBit B i k = false := by simp [fullAddBit, hki, hBk]
        rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.1 k, hbit_val,
          hveq.2.2.2.2.2.2.2.1 k, hC] at ha
        simp only [Bool.false_eq_true, ↓reduceIte] at ha
        rw [hw_eq] at ha
        have hlt_w : M.val π (.b k) - P.c k < M.val πW (.w k.succ) := by
          by_cases hk1 : k.val + 1 < n
          · let k1 : Fin n := ⟨k.val + 1, hk1⟩
            have hs : k.succ = k1.castSucc := Fin.ext rfl
            rw [hs]
            obtain ⟨m, _, hvm⟩ := hval_bk_notB k hk0 hadd
            have hwk1 := (hvbW.2.1 k1).1
            have hsub :
                insert (⟨0, hn0⟩ : Fin n)
                  (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
                (Finset.univ.filter (· < k)) ∪
                  (Finset.univ.filter (fun x : Fin n ↦ k1 ≤ x ∧ B x = true)) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union] at hx ⊢
              rcases hx with rfl | ⟨_, hBx⟩
              · exact .inl hk0
              · rcases lt_trichotomy x k with h1 | rfl | h2
                · exact .inl h1
                · simp [hBk] at hBx
                · exact .inr ⟨by change k.val + 1 ≤ x.val; have : k.val < x.val := h2; omega, hBx⟩
            have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
            have h1 : P.r ⟨0, hn0⟩ +
                  ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
                    (P.r x - P.c x) =
                ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
                  (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)),
                    (P.r x - P.c x) := by rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
              fun x _ _ ↦ hrc_nn x
            have h3 := hunion_le (Finset.univ.filter (· < k))
              (Finset.univ.filter (fun x : Fin n ↦ k1 ≤ x ∧ B x = true))
            have h4 : ∑ x ∈ Finset.univ.filter (· < k), (P.r x - P.c x) ≤
                ∑ x ∈ Finset.univ.filter (· < k), P.r x :=
              Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
            have hcost := hP.hcost k hk0
            have hle_n : ((n - k1.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k1.val
            have hδ := hP.hδ_le k m; have := hP.hεMax_pos; nlinarith
          · have hlast : k.succ = Fin.last n :=
              Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
            rw [hlast, hveqW.2.1]
            obtain ⟨m, _, hvm⟩ := hval_bk_notB k hk0 hadd
            have hsub :
                insert (⟨0, hn0⟩ : Fin n)
                  (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
                Finset.univ.filter (· < k) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with rfl | ⟨_, hBx⟩
              · exact hk0
              · have hne : x ≠ k := fun h ↦ by rw [h] at hBx; simp [hBk] at hBx
                have hnv : x.val ≠ k.val := fun h ↦ hne (Fin.ext h)
                have := x.isLt; change x.val < k.val; omega
            have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
            have h1 : P.r ⟨0, hn0⟩ +
                  ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
                    (P.r x - P.c x) =
                ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
                  (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)),
                    (P.r x - P.c x) := by rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
              fun x _ _ ↦ hrc_nn x
            have h3 : ∑ x ∈ Finset.univ.filter (· < k), (P.r x - P.c x) ≤
                ∑ x ∈ Finset.univ.filter (· < k), P.r x :=
              Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
            have hcost := hP.hcost k hk0; have hδ := hP.hδ_le k m; have := hP.hεMax_pos; nlinarith
        linarith [hP.hεc_pos k]
  have hnot_sw_d : ∀ k : Fin n, ¬M.Switchable π (.d k.castSucc) := fun k ↦ by
    have hswW := (lemma_switchable hP hW (.d k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
    rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
    obtain ⟨ca, rfl⟩ := exists_eq_mkFullDAct k a
    cases ca with
    | false =>
      rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k, hd_eq, hw_eq] at ha
      exact hswW ⟨by simp, mkFullDAct k false, by
        rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k]⟩
    | true =>
      rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k, hd_eq, hc_eq] at ha
      exact hswW ⟨by simp, mkFullDAct k true, by
        rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k]⟩
  -- Finally assemble `FullPhase3State B i π'`!
  refine ⟨hmin, hBi, fun k ↦ ?_, fun k ↦ ?_, fun hn ↦ ?_, fun k hk ↦ ?_⟩
  · -- `c_k` and `d_k`
    constructor
    · by_cases hki : k = i
      · subst hki
        simp only [fullAddBit, ↓reduceIte]
        have hC : fullCAct π k = false := by rw [(hP2.2.2.1 k).1, hBi]
        have hgt : M.val π (.c k.castSucc) < M.appeal π (.c k.castSucc) (mkFullCAct k true) := by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.1 k, hbit_val,
            hveq.2.2.2.2.2.2.2.1 k, hC]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hval_bi, hw_eq]
          have hdw : M.val πW (.w k.succ) - 2 * P.εMax ≤ M.val πW (.d k.succ) :=
            val_d_ge_w hP hW k
          linarith [hP.hεc_le k, hP.h4eps k, hP.hεMax_pos]
        have hsw : M.Switchable π (.c k.castSucc) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt⟩
        have hmax := (hstep (.c k.castSucc)).2 hsw (mkFullCAct k true)
        cases hnext : fullCAct π' k with
        | true => rfl
        | false =>
          rw [← fullCAct_mk π' k, hnext, ← hC, fullCAct_mk, hπ.appeal_self] at hmax; linarith
      · dsimp only [fullAddBit]; simp only [hki, ↓reduceIte]
        rw [fullCAct_congr k ((hstep (.c k.castSucc)).1 (hnot_sw_c k hki))]
        exact (hP2.2.2.1 k).1
    · rw [fullDAct_congr k ((hstep (.d k.castSucc)).1 (hnot_sw_d k))]
      exact (hP2.2.2.1 k).2
  · -- `w_k`
    by_cases hki : k.val ≤ i.val
    · simp only [hki, ↓reduceDIte]
      have hgt : M.val π (.w k.castSucc) <
          M.appeal π (.w k.castSucc) (mkFullWAct k (some ⟨i, hki⟩)) := by
        rw [(fullMDP_appeal hP π).1 k ⟨i, hki⟩, hbit_val, hw_eq]
        exact hbi_gt_w k hki
      have hsw : M.Switchable π (.w k.castSucc) :=
        (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt⟩
      have hmax := (hstep (.w k.castSucc)).2 hsw
      have hbest : ∀ a : FullAction n (.w k.castSucc), a ≠ mkFullWAct k (some ⟨i, hki⟩) →
          M.appeal π (.w k.castSucc) a <
            M.appeal π (.w k.castSucc) (mkFullWAct k (some ⟨i, hki⟩)) := fun a ha ↦ by
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullWAct k a
        cases ca with
        | none =>
          rw [(fullMDP_appeal hP π).2.1 k, (fullMDP_appeal hP π).1 k ⟨i, hki⟩,
            hveq.1, hbit_val]
          exact hbi_pos
        | some ℓ =>
          have hℓi : ℓ.1 ≠ i := fun h ↦ ha (by
            congr 1; exact congr_arg Option.some (Subtype.ext h))
          rw [(fullMDP_appeal hP π).1 k ℓ, (fullMDP_appeal hP π).1 k ⟨i, hki⟩,
            hbit_val, hbit_val]
          exact hbi_dom_all ℓ.1 hℓi
      by_contra hne
      have ha : π' (.w k.castSucc) ≠ mkFullWAct k (some ⟨i, hki⟩) := fun h ↦
        hne (fullWAct_eq_of_mk h)
      linarith [hbest _ ha, hmax (mkFullWAct k (some ⟨i, hki⟩))]
    · simp only [hki, ↓reduceDIte]
      have hnot : ¬M.Switchable π (.w k.castSucc) := by
        have hswW := (lemma_switchable hP hW (.w k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
        rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullWAct k a
        cases ca with
        | none =>
          rw [(fullMDP_appeal hP π).2.1 k, hw_eq, hveq.1] at ha
          exact hswW ⟨by simp, mkFullWAct k none, by
            rwa [(fullMDP_appeal hP πW).2.1 k, hveqW.1]⟩
        | some ℓ =>
          rw [(fullMDP_appeal hP π).1 k ℓ, hbit_val, hw_eq] at ha
          cases hBℓ : B ℓ.1 with
          | true =>
            rw [hb_eq ℓ.1 hBℓ] at ha
            exact hswW ⟨by simp, mkFullWAct k (some ℓ), by
              rw [(fullMDP_appeal hP πW).1 k ℓ]
              have hbitW : M.val πW (fullBitEntry ℓ.1) = M.val πW (.b ℓ.1) - P.c ℓ.1 := by
                by_cases hℓ0 : 0 < ℓ.1.val
                · rw [fullBitEntry_of_pos hℓ0]; exact hveqW.2.2.2.2.1 ⟨ℓ.1, hℓ0⟩
                · rw [fullBitEntry_of_zero (Nat.eq_zero_of_not_pos hℓ0)]
                  have h0 : ℓ.1 = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
                  rw [h0, hP.hc_zero, sub_zero]
              rwa [hbitW]⟩
          | false =>
            have hℓ0 : 0 < ℓ.1.val := by have : k.val ≤ ℓ.1.val := ℓ.2; omega
            have hℓi : ℓ.1 ≠ i := fun h ↦ by
              have : k.val ≤ ℓ.1.val := ℓ.2; rw [h] at this; omega
            have hadd : fullAddBit B i ℓ.1 = false := by simp [fullAddBit, hℓi, hBℓ]
            linarith [hbi_dom_notB ℓ.1 hℓ0 hadd k ℓ.2]
      rw [fullWAct_congr k ((hstep (.w k.castSucc)).1 hnot)]; exact hP2.2.2.2.1 k
  · -- `b_0` stays `true`!
    have hnot : ¬M.Switchable π (.b ⟨0, hn⟩) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      obtain ⟨ca, hca⟩ := exists_eq_mkFullB0Act hn a
      rw [hca] at ha
      cases ca with
      | true =>
        rw [← hP2.2.2.2.2.1 hn, fullB0Act_mk, hπ.appeal_self] at ha
        exact absurd ha (lt_irrefl _)
      | false =>
        rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.1 hn] at ha
        rw [hveq.2.2.2.2.2.2.2.2.2.1 hn, hP2.2.2.2.2.1 hn] at ha
        simp only [↓reduceIte] at ha
        rw [hw_eq, hd_eq] at ha
        have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ :=
          Fin.ext (by simp)
        rw [hs1] at ha
        have hd_lo := (hvbW.2.2 ⟨0, hn⟩).1
        have hw_hi : M.val πW (.w (⟨0, hn⟩ : Fin n).succ) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) < j ∧ B j = true),
              (P.r j - P.c j) := by
          by_cases hn1 : 1 < n
          · let i1 : Fin n := ⟨1, hn1⟩
            have h1eq : (⟨0, hn⟩ : Fin n).succ = i1.castSucc := Fin.ext (by simp [i1])
            rw [h1eq]
            have hle := (hvbW.2.1 i1).2
            have hfeq : Finset.univ.filter (fun j : Fin n ↦ i1 ≤ j ∧ B j = true) =
                Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) < j ∧ B j = true) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by change 0 < j.val; have : 1 ≤ j.val := h1; omega, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨by change 1 ≤ j.val; have : 0 < j.val := h1; omega, h2⟩⟩
            rwa [hfeq] at hle
          · have hl : (⟨0, hn⟩ : Fin n).succ = Fin.last n :=
              Fin.ext (by simp [Fin.val_last]; omega)
            rw [hl, hveqW.2.1]; exact hsum_nn _
        have hrc0 := hP.hrewcost ⟨0, hn⟩; rw [hP.hc_zero, sub_zero] at hrc0
        have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)), P.r y :=
          Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
        have := hP.hδMax_pos; simp only [Nat.sub_zero] at hd_lo; linarith
    rw [fullB0Act_congr hn ((hstep (.b ⟨0, hn⟩)).1 hnot)]; exact hP2.2.2.2.2.1 hn
  · -- `b_k` (`k > 0`)
    by_cases hadd : fullAddBit B i k = true
    · simp only [hadd, ↓reduceIte]
      have hcur : fullBAct π k hk = none := by have := hP2.2.2.2.2.2 k hk; simpa [hadd] using this
      have hnot : ¬M.Switchable π (.b k) := by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
        cases ca with
        | none => rw [← hcur, fullBAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | some j =>
          have hvk : M.val π (.b k) = P.r k + M.val πW (.d k.succ) := by
            rw [hveq.2.2.2.2.2.2.2.2.2.2 k hk, hcur]; dsimp only; rw [hd_eq]
          have hlo := (hvbW.2.2 k).1
          have hsub :
              insert (⟨0, hn0⟩ : Fin n)
                (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
              (Finset.univ.filter (· < k)) ∪
                insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union] at hx ⊢
            rcases hx with rfl | ⟨_, hBx⟩
            · exact .inl hk
            · rcases lt_trichotomy x k with h1 | rfl | h2
              · exact .inl h1
              · exact .inr (.inl rfl)
              · exact .inr (.inr ⟨h2, hBx⟩)
          have h0nm : (⟨0, hn0⟩ : Fin n) ∉
              Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
          have hknm : k ∉ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true) := by simp
          have hdisj : Disjoint (Finset.univ.filter (· < k))
              (insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true))) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at h1 h2
            rcases h2 with rfl | ⟨hgt, _⟩
            · exact lt_irrefl _ h1
            · exact absurd (lt_trans h1 hgt) (lt_irrefl _)
          have h1 : P.r ⟨0, hn0⟩ +
                ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
                  (P.r x - P.c x) =
              ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
                (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)),
                  (P.r x - P.c x) := by rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
            fun x _ _ ↦ hrc_nn x
          rw [← h1, Finset.sum_union hdisj, Finset.sum_insert hknm] at h2
          have h3 : ∑ x ∈ Finset.univ.filter (· < k), (P.r x - P.c x) ≤
              ∑ x ∈ Finset.univ.filter (· < k), P.r x :=
            Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
          have hcost := hP.hcost k hk
          have hle_n : ((n - k.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.val
          have hvb0_lt : M.val π (.b ⟨0, hn0⟩) + P.δMax < M.val π (.b k) := by
            have := hP.hεMax_pos; nlinarith
          have hw0_le : M.val π (.w 0) ≤ M.val π (.b ⟨0, hn0⟩) := by
            have hwb : M.val πW (.b ⟨0, hn0⟩) = M.val πW (.w 0) := lemma_wb hn0 hP hW
            rw [hw_eq, ← hwb]
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
              rw [← hi_eq, hval_bi]
              have hdw : M.val πW (.w (⟨0, hn0⟩ : Fin n).succ) - 2 * P.εMax ≤
                  M.val πW (.d (⟨0, hn0⟩ : Fin n).succ) := val_d_ge_w hP hW ⟨0, hn0⟩
              have hw01 : M.val πW (.w 0) = M.val πW (.w (⟨0, hn0⟩ : Fin n).succ) := by
                have := hwb
                rw [hveqW.2.2.2.2.2.2.2.2.2.1 hn0, hW.2.2.1 hn0, ← hi_eq, hBi] at this
                simpa [Fin.succ] using this.symm
              rw [hi_eq, hwb, hw01]
              linarith [hP.h4eps ⟨0, hn0⟩, hP.hc_zero hn0, hP.hεMax_pos]
            · have hB0 : B ⟨0, hn0⟩ = true := hmin ⟨0, hn0⟩ (Nat.pos_of_ne_zero hi0)
              rw [hb_eq ⟨0, hn0⟩ hB0]
          by_cases hj0 : j.val = 0
          · have hjz : j = 0 := Fin.ext hj0; subst hjz
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk] at ha
            linarith [hP.hδMax_pos]
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j hjpos] at ha
            have hp0 := hP.hp_pos k j hjpos; have hp1 := hP.hp_lt k j hjpos
            have hδle := hP.hδ_le k j; nlinarith
      rw [fullBAct_congr k hk ((hstep (.b k)).1 hnot)]; exact hcur
    · -- `k ∉ B ∪ {i}`: increments from `m = (if i=0 then 1 else f(i)+1)` to `m + 1`!
      have haddf : fullAddBit B i k = false := by cases h : fullAddBit B i k <;> simp_all
      simp only [haddf, Bool.false_eq_true, ↓reduceIte]
      exact full_phase2_b_notB hP hP2 hW hπ hstep hw_eq hd_eq hb_eq hn0 hval_bi
        hval_b0_nn hval_bk_notB k hk haddf

end Papers.arxiv_2212_00083
