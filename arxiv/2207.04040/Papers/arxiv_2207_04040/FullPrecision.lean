module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Can Gültekin, Frans M. J. Willems,
   Alex Alvarado, "Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding",
   arXiv:2207.04040 (v1), https://arxiv.org/abs/2207.04040, DOI:
   https://doi.org/10.1109/ISIT50566.2022.9834834. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DistributionMatching.ConstantComposition

import Mathlib.Tactic

/-!
# Section II: Full-Precision CCDM Algorithm and Example 1

This module formalizes Section II of Gültekin, Willems, and Alvarado, *Log-CCDM: Distribution
Matching via Multiplication-free Arithmetic Coding* (`arXiv:2207.04040v1`), under standard Lean
axioms:

1. **Algorithm 1 (`fpCCDMState`, `fpCCDMStep`, `fpCCDMMatch`)**: the base-subtracting
   full-precision binary CCDM matcher maintaining `(remZero, remOne, width, residual, base)` and
   branching on `I_n ≥ w_n * n₀ / (N - n)`.
2. **Exact equivalence with arithmetic coding CCDM (`fpCCDMMatch_eq_ccdmMatch`)**: proves that for
   every `k`-bit input `v : Fin k → Fin 2` and every composition `(n₀, n₁)`, Algorithm 1 maintains
   `0 ≤ I_n < w_n`, `I_n + b_n = d(v)`, outputs a sequence in `constCompWords (n₀ + n₁) ![n₀, n₁]`,
   and agrees identically with `InformationTheory.ccdmMatch (n₀ + n₁) ![n₀, n₁] (by decide) v`.
   In particular, `fpCCDMMatch` is injective and inverted by `InformationTheory.ccdmDematch`
   whenever `2 ^ k ≤ (n₀ + n₁).choose n₁`.
3. **Example 1 and Figure 2**: proves the cardinality `10`, maximal input length `k = 3`, exact
   step-by-step width/base trajectory `(w_0, ..., w_5) = (1, 2/5, 3/10, 1/5, 1/10, 1/10)` and
   `(b_0, ..., b_5) = (0, 3/5, 3/5, 3/5, 7/10, 7/10)` for `v = (1, 1, 0)` (`d(v) = 3/4`) mapping to
   `x = (1, 0, 0, 1, 0)`, all eight matched `(v, x)` pairs from Figure 2, and confirms that the two
   unused sequences `(0, 1, 0, 1, 0)` and `(1, 1, 0, 0, 0)` have intervals `[2/5, 1/2)` and
   `[9/10, 1)` containing no `3`-bit dyadic point.

## Main declarations

* `Papers.«arxiv-2207.04040».FPCCDMState`, `Papers.«arxiv-2207.04040».fpCCDMStep`,
  `Papers.«arxiv-2207.04040».fpCCDMState`, `Papers.«arxiv-2207.04040».fpCCDMMatch`,
  `Papers.«arxiv-2207.04040».fpCCDMMatch_def`.
* `Papers.«arxiv-2207.04040».fpCCDMState_invariant`,
  `Papers.«arxiv-2207.04040».fpCCDMMatch_mem_constCompWords`,
  `Papers.«arxiv-2207.04040».dyadicVal_mem_acInterval_fpCCDMMatch`,
  `Papers.«arxiv-2207.04040».fpCCDMMatch_eq_ccdmMatch`,
  `Papers.«arxiv-2207.04040».fpCCDMMatch_injective`,
  `Papers.«arxiv-2207.04040».ccdmDematch_fpCCDMMatch`.
* `Papers.«arxiv-2207.04040».example1_card_and_k`,
  `Papers.«arxiv-2207.04040».example1_trace_blue`,
  `Papers.«arxiv-2207.04040».figure2_matching_table`,
  `Papers.«arxiv-2207.04040».figure2_unused_sequences`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section II (`\label{sec:ACDM}`), equations `\label{eq:b_update}`–`\label{eq:ccdmprobmodel}`,
    and Algorithm 1 (`\label{alg:ccdmatching}`): `FPCCDMState`, `fpCCDMStep`, `fpCCDMState`,
    `fpCCDMMatch`, `fpCCDMState_invariant`, `fpCCDMMatch_mem_constCompWords`,
    `dyadicVal_mem_acInterval_fpCCDMMatch`, `fpCCDMMatch_eq_ccdmMatch`, `fpCCDMMatch_injective`,
    `ccdmDematch_fpCCDMMatch`.
  * Example 1 (lines 321–330) and Figure 2 (`\label{fig:MatchExample}`): `example1_card_and_k`,
    `example1_trace_blue`, `figure2_matching_table`, `figure2_unused_sequences`.
-/

public section

namespace Papers.arxiv_2207_04040

open InformationTheory

section Algorithm1

/-- State of Algorithm 1 (FP-CCDM matching) at step `n`: remaining counts `(remZero, remOne)`,
current subinterval width `width`, residual index `residual`, and accumulated base `base`. -/
@[ext]
structure FPCCDMState where
  /-- Remaining count `n₀` of symbol `0`. -/
  remZero : ℕ
  /-- Remaining count `n₁` of symbol `1`. -/
  remOne : ℕ
  /-- Current subinterval width `w_n`. -/
  width : ℝ
  /-- Current residual offset `I_n = d(v) - b_n`. -/
  residual : ℝ
  /-- Accumulated lower interval endpoint `b_n`. -/
  base : ℝ

/-- Single step of Algorithm 1 (FP-CCDM matching) from state `st`, returning the next state and
emitted binary symbol `x_{n+1} ∈ Fin 2`. Note that when `remZero = 0`, the threshold
`w_n * 0 / (N - n) = 0 ≤ I_n` automatically selects symbol `1`, and when `remOne = 0` with
`I_n < w_n`, the threshold `w_n * n₀ / n₀ = w_n > I_n` automatically selects symbol `0`. -/
noncomputable def fpCCDMStep (st : FPCCDMState) : FPCCDMState × Fin 2 :=
  let rem : ℕ := st.remZero + st.remOne
  let w0 : ℝ := st.width * (st.remZero : ℝ) / (rem : ℝ)
  let w1 : ℝ := st.width * (st.remOne : ℝ) / (rem : ℝ)
  if w0 ≤ st.residual then
    ({ remZero := st.remZero, remOne := st.remOne - 1, width := w1,
       residual := st.residual - w0, base := st.base + w0 }, 1)
  else
    ({ remZero := st.remZero - 1, remOne := st.remOne, width := w0,
       residual := st.residual, base := st.base }, 0)

/-- Definitional unfolding of `fpCCDMStep`. -/
lemma fpCCDMStep_def (st : FPCCDMState) :
    fpCCDMStep st =
      let rem : ℕ := st.remZero + st.remOne
      let w0 : ℝ := st.width * (st.remZero : ℝ) / (rem : ℝ)
      let w1 : ℝ := st.width * (st.remOne : ℝ) / (rem : ℝ)
      if w0 ≤ st.residual then
        ({ remZero := st.remZero, remOne := st.remOne - 1, width := w1,
           residual := st.residual - w0, base := st.base + w0 }, 1)
      else
        ({ remZero := st.remZero - 1, remOne := st.remOne, width := w0,
           residual := st.residual, base := st.base }, 0) := by
  rfl

/-- State trajectory of Algorithm 1 initialized with `w_0 = 1`, `I_0 = I₀`, `b_0 = 0`, and
composition `(n₀, n₁)`. -/
noncomputable def fpCCDMState (n₀ n₁ : ℕ) (I₀ : ℝ) : ℕ → FPCCDMState
  | 0 => { remZero := n₀, remOne := n₁, width := 1, residual := I₀, base := 0 }
  | t + 1 => (fpCCDMStep (fpCCDMState n₀ n₁ I₀ t)).1

/-- Initial state of `fpCCDMState` at step `0`. -/
@[simp, grind =] lemma fpCCDMState_zero (n₀ n₁ : ℕ) (I₀ : ℝ) :
    fpCCDMState n₀ n₁ I₀ 0 =
      { remZero := n₀, remOne := n₁, width := 1, residual := I₀, base := 0 } := by
  rfl

/-- Step recursion of `fpCCDMState`. -/
lemma fpCCDMState_succ (n₀ n₁ : ℕ) (I₀ : ℝ) (t : ℕ) :
    fpCCDMState n₀ n₁ I₀ (t + 1) = (fpCCDMStep (fpCCDMState n₀ n₁ I₀ t)).1 := by
  rfl

/-- Algorithm 1 (FP-CCDM matching): maps a `k`-bit index `v : Fin k → Fin 2` and binary
composition `(n₀, n₁)` to a length-`(n₀ + n₁)` binary sequence. -/
noncomputable def fpCCDMMatch (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) : Fin (n₀ + n₁) → Fin 2 :=
  fun t ↦ (fpCCDMStep (fpCCDMState n₀ n₁ (dyadicVal v) t.1)).2

/-- Definitional unfolding of `fpCCDMMatch`. -/
lemma fpCCDMMatch_def (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    fpCCDMMatch n₀ n₁ v =
      fun t ↦ (fpCCDMStep (fpCCDMState n₀ n₁ (dyadicVal v) t.1)).2 := by
  rfl

private lemma fpCCDMStep_spec (st : FPCCDMState)
    (hrem : 1 ≤ st.remZero + st.remOne) (hI0 : 0 ≤ st.residual) (hIw : st.residual < st.width) :
    let res := fpCCDMStep st
    let p0 : ℝ := (st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)
    let p1 : ℝ := (st.remOne : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)
    res.1.remZero + res.1.remOne = st.remZero + st.remOne - 1 ∧
    res.1.remZero + (if res.2 = 0 then 1 else 0) = st.remZero ∧
    res.1.remOne + (if res.2 = 1 then 1 else 0) = st.remOne ∧
    0 ≤ res.1.residual ∧ res.1.residual < res.1.width ∧
    res.1.residual + res.1.base = st.residual + st.base ∧
    res.1.width = (if res.2 = 0 then p0 else p1) * st.width ∧
    res.1.base = st.base + (if res.2 = 0 then 0 else st.width * p0) := by
  have hrem_pos : (0 : ℝ) < ((st.remZero + st.remOne : ℕ) : ℝ) := by exact_mod_cast hrem
  have hw_pos : 0 < st.width := lt_of_le_of_lt hI0 hIw
  set w0 : ℝ := st.width * (st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)
  set w1 : ℝ := st.width * (st.remOne : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)
  have hsum_w : w0 + w1 = st.width := by
    dsimp only [w0, w1]
    rw [← add_div, ← mul_add, ← Nat.cast_add, mul_div_cancel_right₀ _ hrem_pos.ne']
  by_cases hbranch : w0 ≤ st.residual
  · have hremOne_pos : 1 ≤ st.remOne := by
      by_contra h0
      have h1 : st.remOne = 0 := by omega
      have h2 : w0 = st.width := by
        dsimp only [w0]
        rw [h1, add_zero, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      linarith
    dsimp only
    rw [fpCCDMStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbranch h)]
    dsimp only
    refine ⟨by omega, by simp, by simp; omega, by linarith, by linarith, by ring, ?_, ?_⟩
    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      ring
    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      ring
  · push Not at hbranch
    have hremZero_pos : 1 ≤ st.remZero := by
      by_contra h0
      have h1 : st.remZero = 0 := by omega
      have h2 : w0 = 0 := by
        dsimp only [w0]
        rw [h1, Nat.cast_zero, mul_zero, zero_div]
      linarith
    dsimp only
    rw [fpCCDMStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hbranch))]
    dsimp only
    refine ⟨by omega, by simp; omega, by simp, hI0, hbranch, rfl, ?_, ?_⟩
    · simp only [↓reduceIte]
      ring
    · simp only [↓reduceIte, add_zero]

/-- Loop invariant of Algorithm 1: for any `I₀ ∈ [0, 1)` and any `t ≤ n₀ + n₁`, writing `x` for the
emitted word, step `t` maintains remaining counts, `0 ≤ I_t < w_t`, `I_t + b_t = I₀`, and matches
the arithmetic coding recursion `acWidth (ccdmProb ![n₀, n₁] _) x t` and
`acBase (ccdmProb ![n₀, n₁] _) x t`. -/
theorem fpCCDMState_invariant (n₀ n₁ : ℕ) {I₀ : ℝ} (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < 1) :
    let x : Fin (n₀ + n₁) → Fin 2 := fun i ↦ (fpCCDMStep (fpCCDMState n₀ n₁ I₀ i.1)).2
    ∀ t : ℕ, t ≤ n₀ + n₁ →
      let st := fpCCDMState n₀ n₁ I₀ t
      st.remZero + st.remOne = n₀ + n₁ - t ∧
      (Finset.univ.filter fun j : Fin t ↦
        if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 0 else False).card + st.remZero = n₀ ∧
      (Finset.univ.filter fun j : Fin t ↦
        if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 1 else False).card + st.remOne = n₁ ∧
      0 ≤ st.residual ∧ st.residual < st.width ∧ st.residual + st.base = I₀ ∧
      st.width = acWidth (ccdmProb (![n₀, n₁] : Fin 2 → ℕ) (by decide)) x t ∧
      st.base = acBase (ccdmProb (![n₀, n₁] : Fin 2 → ℕ) (by decide)) x t := by
  intro x t ht
  induction t with
  | zero =>
    simp only [fpCCDMState_zero, Nat.sub_zero, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, zero_add, add_zero, acWidth_zero, acBase_zero, hI0_nonneg, hI0_lt,
      and_self]
  | succ t ih =>
    have ht_lt : t < n₀ + n₁ := by omega
    obtain ⟨ih_sum, ih_c0, ih_c1, ih_I0, ih_Iw, ih_Ib, ih_w, ih_b⟩ := ih (by omega)
    set st := fpCCDMState n₀ n₁ I₀ t
    have hstep := fpCCDMStep_spec st (by omega) ih_I0 ih_Iw
    dsimp only at hstep
    obtain ⟨hs_sum, hs_c0, hs_c1, hs_I0, hs_Iw, hs_Ib, hs_w, hs_b⟩ := hstep
    have hx_t : x ⟨t, ht_lt⟩ = (fpCCDMStep st).2 := rfl
    have hc0_eq :
        (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 0).card =
          n₀ - st.remZero := by
      have hfilt :
          (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 0) =
            Finset.univ.filter fun j : Fin t ↦
              if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 0 else False := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_trans j.2 ht_lt,
          ↓reduceDIte]
      rw [hfilt]
      omega
    have hc1_eq :
        (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 1).card =
          n₁ - st.remOne := by
      have hfilt :
          (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 1) =
            Finset.univ.filter fun j : Fin t ↦
              if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 1 else False := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_trans j.2 ht_lt,
          ↓reduceDIte]
      rw [hfilt]
      omega
    have hrem0 : (![n₀, n₁] : Fin 2 → ℕ) 0 -
        (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 0).card =
        st.remZero := by
      simp only [Matrix.cons_val_zero, hc0_eq]
      omega
    have hrem1 : (![n₀, n₁] : Fin 2 → ℕ) 1 -
        (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = 1).card =
        st.remOne := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hc1_eq]
      omega
    have hrem_tot :
        ∑ b : Fin 2, ((![n₀, n₁] : Fin 2 → ℕ) b -
          (Finset.univ.filter fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩ = b).card) =
        st.remZero + st.remOne := by
      rw [Fin.sum_univ_two, hrem0, hrem1]
    have hprob0 : ccdmProb (![n₀, n₁] : Fin 2 → ℕ) (by decide) t
        (fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩) 0 =
        (st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ) := by
      rw [ccdmProb_def, hrem_tot, ite_eq_right_iff.mpr (by omega), hrem0]
    have hprob1 : ccdmProb (![n₀, n₁] : Fin 2 → ℕ) (by decide) t
        (fun j : Fin t ↦ x ⟨j.1, Nat.lt_trans j.2 ht_lt⟩) 1 =
        (st.remOne : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ) := by
      rw [ccdmProb_def, hrem_tot, ite_eq_right_iff.mpr (by omega), hrem1]
    set b_emit : Fin 2 := (fpCCDMStep st).2
    have hb : b_emit = 0 ∨ b_emit = 1 := by
      rcases b_emit with ⟨_ | _ | _, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    have hcard_split (b : Fin 2) :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = b else False).card =
        (Finset.univ.filter fun j : Fin t ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = b else False).card +
          (if b_emit = b then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      simp only [Fin.val_castSucc, Fin.val_last, ht_lt, ↓reduceDIte, hx_t]
    have hc0_succ :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 0 else False).card +
          (fpCCDMState n₀ n₁ I₀ (t + 1)).remZero = n₀ := by
      rw [hcard_split 0, fpCCDMState_succ]
      change _ + (if b_emit = 0 then 1 else 0) + (fpCCDMStep st).1.remZero = n₀
      omega
    have hc1_succ :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 1 else False).card +
          (fpCCDMState n₀ n₁ I₀ (t + 1)).remOne = n₁ := by
      rw [hcard_split 1, fpCCDMState_succ]
      change _ + (if b_emit = 1 then 1 else 0) + (fpCCDMStep st).1.remOne = n₁
      omega
    have hsum_succ : (fpCCDMState n₀ n₁ I₀ (t + 1)).remZero +
        (fpCCDMState n₀ n₁ I₀ (t + 1)).remOne = n₀ + n₁ - (t + 1) := by
      rw [fpCCDMState_succ]
      change (fpCCDMStep st).1.remZero + (fpCCDMStep st).1.remOne = n₀ + n₁ - (t + 1)
      omega
    refine ⟨hsum_succ, hc0_succ, hc1_succ, hs_I0, hs_Iw,
      by rw [fpCCDMState_succ]; exact hs_Ib.trans ih_Ib, ?_, ?_⟩
    · rw [fpCCDMState_succ, acWidth_succ _ x ht_lt, ← ih_w, hs_w, hx_t]
      rcases hb with h0 | h1
      · rw [h0, hprob0]
        simp only [↓reduceIte]
      · rw [h1, hprob1]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    · rw [fpCCDMState_succ, acBase_succ _ x ht_lt, ← ih_b, ← ih_w, hs_b, hx_t]
      rcases hb with h0 | h1
      · rw [h0]
        simp only [↓reduceIte, add_zero]
        have hempty : Finset.univ.filter (· < (0 : Fin 2)) = (∅ : Finset (Fin 2)) := by decide
        rw [hempty, Finset.sum_empty, mul_zero, add_zero]
      · rw [h1]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        have hsing : Finset.univ.filter (· < (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
        rw [hsing, Finset.sum_singleton, hprob0]

/-- Every output sequence produced by Algorithm 1 (`fpCCDMMatch`) belongs to the binary
constant-composition code `constCompWords (n₀ + n₁) ![n₀, n₁]`. -/
theorem fpCCDMMatch_mem_constCompWords (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    fpCCDMMatch n₀ n₁ v ∈ constCompWords (n₀ + n₁) ![n₀, n₁] := by
  obtain ⟨hsum, hc0, hc1, _, _, _, _, _⟩ :=
    fpCCDMState_invariant n₀ n₁ (dyadicVal_nonneg v) (dyadicVal_lt_one v) (n₀ + n₁) le_rfl
  rw [mem_constCompWords]
  intro a
  fin_cases a
  · change (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ fpCCDMMatch n₀ n₁ v i = 0).card = n₀
    have h0 : (fpCCDMState n₀ n₁ (dyadicVal v) (n₀ + n₁)).remZero = 0 := by omega
    rw [h0, add_zero] at hc0
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta, fpCCDMMatch_def] using hc0
  · change (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ fpCCDMMatch n₀ n₁ v i = 1).card = n₁
    have h1 : (fpCCDMState n₀ n₁ (dyadicVal v) (n₀ + n₁)).remOne = 0 := by omega
    rw [h1, add_zero] at hc1
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta, fpCCDMMatch_def] using hc1

/-- For every `k`-bit word `v`, `dyadicVal v` lies in the arithmetic coding subinterval of
`fpCCDMMatch n₀ n₁ v`. -/
theorem dyadicVal_mem_acInterval_fpCCDMMatch (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    dyadicVal v ∈
      acInterval (ccdmProb (![n₀, n₁] : Fin 2 → ℕ) (by decide)) (fpCCDMMatch n₀ n₁ v) := by
  obtain ⟨_, _, _, hI0, hIw, hIb, hw, hb⟩ :=
    fpCCDMState_invariant n₀ n₁ (dyadicVal_nonneg v) (dyadicVal_lt_one v) (n₀ + n₁) le_rfl
  rw [mem_acInterval, fpCCDMMatch_def, ← hw, ← hb]
  exact ⟨by linarith, by linarith⟩

/-- Exact equivalence between Algorithm 1 (`fpCCDMMatch`) and the interval-based arithmetic coding
matcher `InformationTheory.ccdmMatch`. -/
theorem fpCCDMMatch_eq_ccdmMatch (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    fpCCDMMatch n₀ n₁ v = ccdmMatch (n₀ + n₁) (![n₀, n₁] : Fin 2 → ℕ) (by decide) v := by
  symm
  rw [ccdmMatch_eq_iff]
  exact dyadicVal_mem_acInterval_fpCCDMMatch n₀ n₁ v

/-- Injectivity of Algorithm 1 (`fpCCDMMatch`) whenever `2 ^ k ≤ (n₀ + n₁).choose n₁`. -/
theorem fpCCDMMatch_injective {n₀ n₁ k : ℕ} (hk : 2 ^ k ≤ (n₀ + n₁).choose n₁) :
    Function.Injective (fpCCDMMatch n₀ n₁ (k := k)) := by
  have hsum : ∑ a : Fin 2, (![n₀, n₁] : Fin 2 → ℕ) a = n₀ + n₁ := by
    rw [Fin.sum_univ_two]; rfl
  have hk' : 2 ^ k ≤ (constCompWords (n₀ + n₁) (![n₀, n₁] : Fin 2 → ℕ)).card := by
    rwa [card_constCompWords_finTwo]
  intro v₁ v₂ heq
  rw [fpCCDMMatch_eq_ccdmMatch, fpCCDMMatch_eq_ccdmMatch] at heq
  exact ccdmMatch_injective (![n₀, n₁] : Fin 2 → ℕ) (by decide) hsum hk' heq

/-- Left inversion of Algorithm 1 by `InformationTheory.ccdmDematch` whenever
`2 ^ k ≤ (n₀ + n₁).choose n₁`. -/
theorem ccdmDematch_fpCCDMMatch {n₀ n₁ k : ℕ} (hk : 2 ^ k ≤ (n₀ + n₁).choose n₁)
    (v : Fin k → Fin 2) :
    ccdmDematch (n₀ + n₁) (![n₀, n₁] : Fin 2 → ℕ) (by decide) k (fpCCDMMatch n₀ n₁ v) = v := by
  have hsum : ∑ a : Fin 2, (![n₀, n₁] : Fin 2 → ℕ) a = n₀ + n₁ := by
    rw [Fin.sum_univ_two]; rfl
  have hk' : 2 ^ k ≤ (constCompWords (n₀ + n₁) (![n₀, n₁] : Fin 2 → ℕ)).card := by
    rwa [card_constCompWords_finTwo]
  rw [fpCCDMMatch_eq_ccdmMatch]
  exact ccdmDematch_ccdmMatch (![n₀, n₁] : Fin 2 → ℕ) (by decide) hsum hk' v

end Algorithm1

section Example1AndFigure2

/-- Example 1 cardinality and maximal input length: for `C = [3, 2]` (`N = 5`),
`|C_cc| = 10` and `k = ⌊log₂ 10⌋₊ = 3`. -/
theorem example1_card_and_k :
    (constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card = 10 ∧
      Nat.floor (Real.logb 2 ((constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card : ℝ)) = 3 := by
  have hcard : (constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card = 10 :=
    constCompWords_three_two_witness.1
  refine ⟨hcard, ?_⟩
  rw [hcard, Nat.cast_ofNat]
  have hlo : (3 : ℝ) ≤ Real.logb 2 (10 : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    norm_num
  have hhi : Real.logb 2 (10 : ℝ) < (3 : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, hhi⟩

private lemma fpCCDMState_step_eval (n₀ n₁ : ℕ) (I₀ : ℝ) (t : ℕ) :
    fpCCDMState n₀ n₁ I₀ (t + 1) = (fpCCDMStep (fpCCDMState n₀ n₁ I₀ t)).1 := rfl

private lemma dyadicVal_finThree (a b c : Fin 2) :
    dyadicVal (![a, b, c] : Fin 3 → Fin 2) =
      ((a : ℕ) : ℝ) * (1 / 2) + ((b : ℕ) : ℝ) * (1 / 4) + ((c : ℕ) : ℝ) * (1 / 8) := by
  rw [dyadicVal_def, Fin.sum_univ_three]
  norm_num

private lemma eval_fpCCDMMatch_3_2 (v : Fin 3 → Fin 2) (r : ℝ) (hr : dyadicVal v = r)
    (s1 s2 s3 s4 s5 : FPCCDMState) (b0 b1 b2 b3 b4 : Fin 2)
    (h1 : fpCCDMStep { remZero := 3, remOne := 2, width := 1, residual := r, base := 0 } = (s1, b0))
    (h2 : fpCCDMStep s1 = (s2, b1))
    (h3 : fpCCDMStep s2 = (s3, b2))
    (h4 : fpCCDMStep s3 = (s4, b3))
    (h5 : fpCCDMStep s4 = (s5, b4)) :
    fpCCDMMatch 3 2 v = ![b0, b1, b2, b3, b4] := by
  have hs0 : fpCCDMState 3 2 r 0 =
      { remZero := 3, remOne := 2, width := 1, residual := r, base := 0 } := rfl
  have hs1 : fpCCDMState 3 2 r 1 = s1 := by rw [fpCCDMState_succ, hs0, h1]
  have hs2 : fpCCDMState 3 2 r 2 = s2 := by rw [fpCCDMState_succ, hs1, h2]
  have hs3 : fpCCDMState 3 2 r 3 = s3 := by rw [fpCCDMState_succ, hs2, h3]
  have hs4 : fpCCDMState 3 2 r 4 = s4 := by rw [fpCCDMState_succ, hs3, h4]
  ext i
  rw [fpCCDMMatch_def, hr]
  fin_cases i
  · change (fpCCDMStep (fpCCDMState 3 2 r 0)).2.1 = _
    rw [hs0, h1]; rfl
  · change (fpCCDMStep (fpCCDMState 3 2 r 1)).2.1 = _
    rw [hs1, h2]; rfl
  · change (fpCCDMStep (fpCCDMState 3 2 r 2)).2.1 = _
    rw [hs2, h3]; rfl
  · change (fpCCDMStep (fpCCDMState 3 2 r 3)).2.1 = _
    rw [hs3, h4]; rfl
  · change (fpCCDMStep (fpCCDMState 3 2 r 4)).2.1 = _
    rw [hs4, h5]; rfl

private lemma step_one {c0 c1 : ℕ} {w I b w0 w1 : ℝ}
    (hw0 : w * (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = w0)
    (hw1 : w * (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = w1)
    (hge : w0 ≤ I) :
    fpCCDMStep { remZero := c0, remOne := c1, width := w, residual := I, base := b } =
      ({ remZero := c0, remOne := c1 - 1, width := w1,
         residual := I - w0, base := b + w0 }, 1) := by
  rw [fpCCDMStep_def]
  dsimp only
  rw [hw0, hw1, ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]

private lemma step_zero {c0 c1 : ℕ} {w I b w0 w1 : ℝ}
    (hw0 : w * (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = w0)
    (hw1 : w * (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = w1)
    (hlt : I < w0) :
    fpCCDMStep { remZero := c0, remOne := c1, width := w, residual := I, base := b } =
      ({ remZero := c0 - 1, remOne := c1, width := w0, residual := I, base := b }, 0) := by
  rw [fpCCDMStep_def]
  dsimp only
  rw [hw0, hw1, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt))]

/-- Example 1 and Figure 2 blue trajectory: for `v = (1, 1, 0)` (`d(v) = 3/4`) and `C = [3, 2]`,
Algorithm 1 emits `x = (1, 0, 0, 1, 0)` with widths `(1, 2/5, 3/10, 1/5, 1/10, 1/10)` and bases
`(0, 3/5, 3/5, 3/5, 7/10, 7/10)`. -/
theorem example1_trace_blue :
    let v : Fin 3 → Fin 2 := ![1, 1, 0]
    let st := fpCCDMState 3 2 (dyadicVal v)
    dyadicVal v = 3 / 4 ∧
      fpCCDMMatch 3 2 v = ![1, 0, 0, 1, 0] ∧
      (st 0).width = 1 ∧ (st 0).base = 0 ∧
      (st 1).width = 2 / 5 ∧ (st 1).base = 3 / 5 ∧
      (st 2).width = 3 / 10 ∧ (st 2).base = 3 / 5 ∧
      (st 3).width = 1 / 5 ∧ (st 3).base = 3 / 5 ∧
      (st 4).width = 1 / 10 ∧ (st 4).base = 7 / 10 ∧
      (st 5).width = 1 / 10 ∧ (st 5).base = 7 / 10 := by
  dsimp only
  have hv : dyadicVal (![1, 1, 0] : Fin 3 → Fin 2) = 3 / 4 := by
    rw [dyadicVal_finThree]; norm_num
  have h1 := step_one (c0 := 3) (c1 := 2) (w := 1) (I := 3 / 4) (b := 0)
    (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num)
  have h2 := step_zero (c0 := 3) (c1 := 1) (w := 2 / 5) (I := 3 / 4 - 3 / 5) (b := 0 + 3 / 5)
    (w0 := 3 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_zero (c0 := 2) (c1 := 1) (w := 3 / 10) (I := 3 / 4 - 3 / 5) (b := 0 + 3 / 5)
    (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_one (c0 := 1) (c1 := 1) (w := 1 / 5) (I := 3 / 4 - 3 / 5) (b := 0 + 3 / 5)
    (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_zero (c0 := 1) (c1 := 0) (w := 1 / 10) (I := 3 / 4 - 3 / 5 - 1 / 10)
    (b := 0 + 3 / 5 + 1 / 10) (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
  have hmatch := eval_fpCCDMMatch_3_2 ![1, 1, 0] (3 / 4) hv _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  have hs0 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 0 =
      { remZero := 3, remOne := 2, width := 1, residual := 3 / 4, base := 0 } := by
    rw [hv]; rfl
  have hs1 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 1 =
      { remZero := 3, remOne := 1, width := 2 / 5,
        residual := 3 / 4 - 3 / 5, base := 0 + 3 / 5 } := by
    rw [fpCCDMState_succ, hs0, h1]
  have hs2 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 2 =
      { remZero := 2, remOne := 1, width := 3 / 10,
        residual := 3 / 4 - 3 / 5, base := 0 + 3 / 5 } := by
    rw [fpCCDMState_succ, hs1, h2]
  have hs3 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 3 =
      { remZero := 1, remOne := 1, width := 1 / 5,
        residual := 3 / 4 - 3 / 5, base := 0 + 3 / 5 } := by
    rw [fpCCDMState_succ, hs2, h3]
  have hs4 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 4 =
      { remZero := 1, remOne := 0, width := 1 / 10, residual := 3 / 4 - 3 / 5 - 1 / 10,
        base := 0 + 3 / 5 + 1 / 10 } := by
    rw [fpCCDMState_succ, hs3, h4]
  have hs5 : fpCCDMState 3 2 (dyadicVal (![1, 1, 0] : Fin 3 → Fin 2)) 5 =
      { remZero := 0, remOne := 0, width := 1 / 10, residual := 3 / 4 - 3 / 5 - 1 / 10,
        base := 0 + 3 / 5 + 1 / 10 } := by
    rw [fpCCDMState_succ, hs4, h5]
  refine ⟨hv, hmatch, by rw [hs0], by rw [hs0], by rw [hs1], by rw [hs1]; norm_num,
    by rw [hs2], by rw [hs2]; norm_num, by rw [hs3], by rw [hs3]; norm_num,
    by rw [hs4], by rw [hs4]; norm_num, by rw [hs5], by rw [hs5]; norm_num⟩

/-- Complete 8-entry matching table of Figure 2 for `C = [3, 2]` and `k = 3`. -/
theorem figure2_matching_table :
    fpCCDMMatch 3 2 (![0, 0, 0] : Fin 3 → Fin 2) = ![0, 0, 0, 1, 1] ∧
    fpCCDMMatch 3 2 (![0, 0, 1] : Fin 3 → Fin 2) = ![0, 0, 1, 0, 1] ∧
    fpCCDMMatch 3 2 (![0, 1, 0] : Fin 3 → Fin 2) = ![0, 0, 1, 1, 0] ∧
    fpCCDMMatch 3 2 (![0, 1, 1] : Fin 3 → Fin 2) = ![0, 1, 0, 0, 1] ∧
    fpCCDMMatch 3 2 (![1, 0, 0] : Fin 3 → Fin 2) = ![0, 1, 1, 0, 0] ∧
    fpCCDMMatch 3 2 (![1, 0, 1] : Fin 3 → Fin 2) = ![1, 0, 0, 0, 1] ∧
    fpCCDMMatch 3 2 (![1, 1, 0] : Fin 3 → Fin 2) = ![1, 0, 0, 1, 0] ∧
    fpCCDMMatch 3 2 (![1, 1, 1] : Fin 3 → Fin 2) = ![1, 0, 1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, example1_trace_blue.2.1, ?_⟩
  · have hv : dyadicVal (![0, 0, 0] : Fin 3 → Fin 2) = 0 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![0, 0, 0] 0 hv _ _ _ _ _ _ _ _ _ _
      (step_zero (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 1 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 0) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 0) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![0, 0, 1] : Fin 3 → Fin 2) = 1 / 8 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![0, 0, 1] (1 / 8) hv _ _ _ _ _ _ _ _ _ _
      (step_zero (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 1 / 10) (w1 := 1 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 0) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![0, 1, 0] : Fin 3 → Fin 2) = 1 / 4 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![0, 1, 0] (1 / 4) hv _ _ _ _ _ _ _ _ _ _
      (step_zero (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 1 / 10) (w1 := 1 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![0, 1, 1] : Fin 3 → Fin 2) = 3 / 8 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![0, 1, 1] (3 / 8) hv _ _ _ _ _ _ _ _ _ _
      (step_zero (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 0) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![1, 0, 0] : Fin 3 → Fin 2) = 1 / 2 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![1, 0, 0] (1 / 2) hv _ _ _ _ _ _ _ _ _ _
      (step_zero (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![1, 0, 1] : Fin 3 → Fin 2) = 5 / 8 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![1, 0, 1] (5 / 8) hv _ _ _ _ _ _ _ _ _ _
      (step_one (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 3 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 0) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
  · have hv : dyadicVal (![1, 1, 1] : Fin 3 → Fin 2) = 7 / 8 := by rw [dyadicVal_finThree]; norm_num
    exact eval_fpCCDMMatch_3_2 ![1, 1, 1] (7 / 8) hv _ _ _ _ _ _ _ _ _ _
      (step_one (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 3 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_one (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num))
      (step_zero (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num))

/-- Figure 2 caption claim: the two sequences `(0, 1, 0, 1, 0)` and `(1, 1, 0, 0, 0)` have
subintervals `[2/5, 1/2)` and `[9/10, 1)` containing no `3`-bit dyadic value `dyadicVal v`, and
therefore lie outside the range of `fpCCDMMatch 3 2` on `3`-bit inputs. -/
theorem figure2_unused_sequences :
    let prob := ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide)
    acInterval prob (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) = Set.Ico (2 / 5) (1 / 2) ∧
    acInterval prob (![1, 1, 0, 0, 0] : Fin 5 → Fin 2) = Set.Ico (9 / 10) 1 ∧
    (∀ v : Fin 3 → Fin 2, dyadicVal v ∉ acInterval prob (![0, 1, 0, 1, 0] : Fin 5 → Fin 2)) ∧
    (∀ v : Fin 3 → Fin 2, dyadicVal v ∉ acInterval prob (![1, 1, 0, 0, 0] : Fin 5 → Fin 2)) := by
  dsimp only
  let prob := ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide)
  have h1 : acInterval prob (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) = Set.Ico (2 / 5) (1 / 2) := by
    have hinv := fpCCDMState_invariant 3 2 (I₀ := 2 / 5) (by norm_num) (by norm_num) 5 le_rfl
    have hst1 := step_zero (c0 := 3) (c1 := 2) (w := 1) (I := 2 / 5) (b := 0)
      (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hst2 := step_one (c0 := 2) (c1 := 2) (w := 3 / 5) (I := 2 / 5) (b := 0)
      (w0 := 3 / 10) (w1 := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hst3 := step_zero (c0 := 2) (c1 := 1) (w := 3 / 10) (I := 2 / 5 - 3 / 10) (b := 0 + 3 / 10)
      (w0 := 1 / 5) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hst4 := step_one (c0 := 1) (c1 := 1) (w := 1 / 5) (I := 2 / 5 - 3 / 10) (b := 0 + 3 / 10)
      (w0 := 1 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hst5 := step_zero (c0 := 1) (c1 := 0) (w := 1 / 10) (I := 2 / 5 - 3 / 10 - 1 / 10)
      (b := 0 + 3 / 10 + 1 / 10) (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
    have hs0 : fpCCDMState 3 2 (2 / 5) 0 =
        { remZero := 3, remOne := 2, width := 1, residual := 2 / 5, base := 0 } := rfl
    have hs1 : fpCCDMState 3 2 (2 / 5) 1 =
        { remZero := 2, remOne := 2, width := 3 / 5, residual := 2 / 5, base := 0 } := by
      rw [fpCCDMState_succ, hs0, hst1]
    have hs2 : fpCCDMState 3 2 (2 / 5) 2 =
        { remZero := 2, remOne := 1, width := 3 / 10, residual := 2 / 5 - 3 / 10,
          base := 0 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs1, hst2]
    have hs3 : fpCCDMState 3 2 (2 / 5) 3 =
        { remZero := 1, remOne := 1, width := 1 / 5, residual := 2 / 5 - 3 / 10,
          base := 0 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs2, hst3]
    have hs4 : fpCCDMState 3 2 (2 / 5) 4 =
        { remZero := 1, remOne := 0, width := 1 / 10, residual := 2 / 5 - 3 / 10 - 1 / 10,
          base := 0 + 3 / 10 + 1 / 10 } := by
      rw [fpCCDMState_succ, hs3, hst4]
    have hs5 : fpCCDMState 3 2 (2 / 5) 5 =
        { remZero := 0, remOne := 0, width := 1 / 10, residual := 2 / 5 - 3 / 10 - 1 / 10,
          base := 0 + 3 / 10 + 1 / 10 } := by
      rw [fpCCDMState_succ, hs4, hst5]
    have hx_eq : (fun i : Fin 5 ↦ (fpCCDMStep (fpCCDMState 3 2 (2 / 5) i.1)).2) =
        ![0, 1, 0, 1, 0] := by
      ext i
      fin_cases i
      · change (fpCCDMStep (fpCCDMState 3 2 (2 / 5) 0)).2.1 = _; rw [hs0, hst1]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (2 / 5) 1)).2.1 = _; rw [hs1, hst2]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (2 / 5) 2)).2.1 = _; rw [hs2, hst3]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (2 / 5) 3)).2.1 = _; rw [hs3, hst4]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (2 / 5) 4)).2.1 = _; rw [hs4, hst5]; rfl
    rw [acInterval_def, ← hx_eq, ← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2, hs5]
    norm_num
  have h2 : acInterval prob (![1, 1, 0, 0, 0] : Fin 5 → Fin 2) = Set.Ico (9 / 10) 1 := by
    have hinv := fpCCDMState_invariant 3 2 (I₀ := 9 / 10) (by norm_num) (by norm_num) 5 le_rfl
    have hst1 := step_one (c0 := 3) (c1 := 2) (w := 1) (I := 9 / 10) (b := 0)
      (w0 := 3 / 5) (w1 := 2 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hst2 := step_one (c0 := 3) (c1 := 1) (w := 2 / 5) (I := 9 / 10 - 3 / 5) (b := 0 + 3 / 5)
      (w0 := 3 / 10) (w1 := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    have hst3 := step_zero (c0 := 3) (c1 := 0) (w := 1 / 10) (I := 9 / 10 - 3 / 5 - 3 / 10)
      (b := 0 + 3 / 5 + 3 / 10) (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
    have hst4 := step_zero (c0 := 2) (c1 := 0) (w := 1 / 10) (I := 9 / 10 - 3 / 5 - 3 / 10)
      (b := 0 + 3 / 5 + 3 / 10) (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
    have hst5 := step_zero (c0 := 1) (c1 := 0) (w := 1 / 10) (I := 9 / 10 - 3 / 5 - 3 / 10)
      (b := 0 + 3 / 5 + 3 / 10) (w0 := 1 / 10) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
    have hs0 : fpCCDMState 3 2 (9 / 10) 0 =
        { remZero := 3, remOne := 2, width := 1, residual := 9 / 10, base := 0 } := rfl
    have hs1 : fpCCDMState 3 2 (9 / 10) 1 =
        { remZero := 3, remOne := 1, width := 2 / 5, residual := 9 / 10 - 3 / 5,
          base := 0 + 3 / 5 } := by
      rw [fpCCDMState_succ, hs0, hst1]
    have hs2 : fpCCDMState 3 2 (9 / 10) 2 =
        { remZero := 3, remOne := 0, width := 1 / 10, residual := 9 / 10 - 3 / 5 - 3 / 10,
          base := 0 + 3 / 5 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs1, hst2]
    have hs3 : fpCCDMState 3 2 (9 / 10) 3 =
        { remZero := 2, remOne := 0, width := 1 / 10, residual := 9 / 10 - 3 / 5 - 3 / 10,
          base := 0 + 3 / 5 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs2, hst3]
    have hs4 : fpCCDMState 3 2 (9 / 10) 4 =
        { remZero := 1, remOne := 0, width := 1 / 10, residual := 9 / 10 - 3 / 5 - 3 / 10,
          base := 0 + 3 / 5 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs3, hst4]
    have hs5 : fpCCDMState 3 2 (9 / 10) 5 =
        { remZero := 0, remOne := 0, width := 1 / 10, residual := 9 / 10 - 3 / 5 - 3 / 10,
          base := 0 + 3 / 5 + 3 / 10 } := by
      rw [fpCCDMState_succ, hs4, hst5]
    have hx_eq : (fun i : Fin 5 ↦ (fpCCDMStep (fpCCDMState 3 2 (9 / 10) i.1)).2) =
        ![1, 1, 0, 0, 0] := by
      ext i
      fin_cases i
      · change (fpCCDMStep (fpCCDMState 3 2 (9 / 10) 0)).2.1 = _; rw [hs0, hst1]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (9 / 10) 1)).2.1 = _; rw [hs1, hst2]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (9 / 10) 2)).2.1 = _; rw [hs2, hst3]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (9 / 10) 3)).2.1 = _; rw [hs3, hst4]; rfl
      · change (fpCCDMStep (fpCCDMState 3 2 (9 / 10) 4)).2.1 = _; rw [hs4, hst5]; rfl
    rw [acInterval_def, ← hx_eq, ← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2, hs5]
    norm_num
  refine ⟨h1, h2, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [h1, Set.mem_Ico, dyadicVal_eq_bitsToNat_mul] at hv
    set m : ℕ := bitsToNat (List.ofFn v)
    have hlo : (16 : ℝ) ≤ 5 * (m : ℝ) := by linarith
    have hhi : 5 * (m : ℝ) < (20 : ℝ) := by linarith
    have hm1 : 16 ≤ 5 * m := by exact_mod_cast hlo
    have hm2 : 5 * m < 20 := by exact_mod_cast hhi
    omega
  · rw [h2, Set.mem_Ico] at hv
    have hle := dyadicVal_le_one_sub v
    norm_num at hle
    linarith

end Example1AndFigure2

end Papers.arxiv_2207_04040
