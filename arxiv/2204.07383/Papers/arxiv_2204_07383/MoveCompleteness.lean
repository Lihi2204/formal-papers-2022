module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v2),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07383.BasicMoves

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Completeness of Basic Moves on Geodesics in `cK`

This module proves completeness of the three repaired basic moves (and `LoopCycleStep` on the
vertical fiber `n = 0`) on all geodesic representatives in `CentralKleinGroup`, following Oleg
Chistov and Ruslan Magdiev (`arXiv:2204.07383v2`) under standard Lean axioms.

## Main declarations

* `reflectWord`, `reflectWord_rawStandardWord`: horizontal sign-reflection map sending
  `(.a, s) ↦ (.a, !s)` and fixing `(.b, s)`, identifying `standardWord ⟨k, m, n⟩` for `n < 0`
  with `reflectWord (rawStandardWord k m (-n))`.
* `reflTransGen_basicMoveStep_from_rawStandardWord`: every geodesic representative of `(k, m, n)`
  with `1 ≤ n` is reachable from `rawStandardWord k m n` by finitely many `BasicMoveStep`s.
* `reflTransGen_basicMoveStep_of_n_ne_zero`: completeness of `BasicMoveStep` from
  `standardWord ⟨k, m, n⟩` for all `n ≠ 0` (Theorem 2 / Theorem 5.16).
* `reflTransGen_extendedBasicMoveStep`: full connectivity from `standardWord ⟨k, m, n⟩` across
  all `(k, m, n) ∈ ℤ^3` via `ExtendedBasicMoveStep`.

## Source correspondence

Corresponds to `main.tex`, Section 2, Theorem 2 (lines 145–147)
and Subsection 5.2, Theorem 5.16, `\label{ll}` (lines 677–684).
-/

public section

namespace Papers.arxiv_2204_07383

/-! ### Completeness of Basic Moves -/

private lemma ckLetter_at : ckLetter (.a, true) = ckA := rfl
private lemma ckLetter_af : ckLetter (.a, false) = ckA⁻¹ := rfl
private lemma ckLetter_bt : ckLetter (.b, true) = ckB := rfl
private lemma ckLetter_bf : ckLetter (.b, false) = ckB⁻¹ := rfl

private lemma horizLetters_cons_a (s : Bool) (tl : List (Gen × Bool)) :
    horizLetters ((.a, s) :: tl) = s :: horizLetters tl := rfl

private lemma horizLetters_cons_b (s : Bool) (tl : List (Gen × Bool)) :
    horizLetters ((.b, s) :: tl) = horizLetters tl := rfl

private lemma genPowWord_b_add_back (r : ℤ) (sb : Bool)
    (hr : (sb = true → 0 ≤ r) ∧ (sb = false → r ≤ 0)) :
    genPowWord .b (r + if sb then 1 else -1) = genPowWord .b r ++ [(.b, sb)] := by
  cases sb
  · have hle : r ≤ 0 := hr.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [genPowWord_def, genPowWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    by_cases h0 : r = 0
    · subst h0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        show (r + -1).natAbs = r.natAbs + 1 by omega, List.replicate_succ']
  · have hge : 0 ≤ r := hr.1 rfl
    simp only [↓reduceIte]
    rw [genPowWord_def, genPowWord_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hge h),
      show (r + 1).natAbs = r.natAbs + 1 by omega, List.replicate_succ']

private lemma genPowWord_b_add_front (r : ℤ) (sb : Bool)
    (hr : (sb = true → 0 ≤ r) ∧ (sb = false → r ≤ 0)) :
    genPowWord .b (r + if sb then 1 else -1) = [(.b, sb)] ++ genPowWord .b r := by
  cases sb
  · have hle : r ≤ 0 := hr.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [genPowWord_def, genPowWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    by_cases h0 : r = 0
    · subst h0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        show (r + -1).natAbs = r.natAbs + 1 by omega, List.replicate_succ]
      rfl
  · have hge : 0 ≤ r := hr.1 rfl
    simp only [↓reduceIte]
    rw [genPowWord_def, genPowWord_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hge h),
      show (r + 1).natAbs = r.natAbs + 1 by omega, List.replicate_succ]
    rfl

/-- Sign-preserving single-`b` transfer across `a^2` inside `horizProfileWord`: transferring one
unit of sign `sb` from entry `j` to entry `j + 2` realizes an `EvenCastlingStep` whenever entries
at `j` and `j + 2` share the sign of `sb` (or either is `0`). -/
private lemma evenCastling_shift_two (r₀ r₁ r₂ : ℤ) (rs : List ℤ) (sb : Bool) (hd : ℤ)
    (hdz : hd = if sb then 1 else -1)
    (hr₀ : (sb = true → 0 ≤ r₀) ∧ (sb = false → r₀ ≤ 0))
    (hr₂ : (sb = true → 0 ≤ r₂) ∧ (sb = false → r₂ ≤ 0))
    (hr₁ : r₁ = 0) :
    EvenCastlingStep
      (horizProfileWord ((r₀ + hd) :: r₁ :: r₂ :: rs))
      (horizProfileWord (r₀ :: r₁ :: (r₂ + hd) :: rs)) := by
  subst hr₁
  refine ⟨isReduced_horizProfileWord _, genPowWord .b r₀, horizProfileWord (r₂ :: rs),
    true, sb, Or.inl ⟨?_, ?_⟩⟩
  · have hsplit_b : genPowWord .b (r₀ + hd) = genPowWord .b r₀ ++ [(.b, sb)] := by
      rw [hdz]; exact genPowWord_b_add_back r₀ sb hr₀
    rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_b]
    have h0 : genPowWord .b 0 = [] := by simp [genPowWord_def]
    simp [h0, List.append_assoc]
  · have hsplit_b2 : genPowWord .b (r₂ + hd) = [(.b, sb)] ++ genPowWord .b r₂ := by
      rw [hdz]; exact genPowWord_b_add_front r₂ sb hr₂
    have hsplit_tail : horizProfileWord ((r₂ + hd) :: rs) =
        [(.b, sb)] ++ horizProfileWord (r₂ :: rs) := by
      cases rs with
      | nil => simp [hsplit_b2]
      | cons r₃ rs' => simp [hsplit_b2, List.append_assoc]
    rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_tail]
    have h0 : genPowWord .b 0 = [] := by simp [genPowWord_def]
    simp [h0, List.append_assoc]

private lemma evenCastlingStep_prepend (pre : List (Gen × Bool)) {w₁ w₂ : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced (pre ++ w₂)) (h : EvenCastlingStep w₁ w₂) :
    EvenCastlingStep (pre ++ w₁) (pre ++ w₂) := by
  rcases h with ⟨_, u, v, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hred, pre ++ u, v, sa, sb,
      Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · exact ⟨hred, pre ++ u, v, sa, sb,
      Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩

private lemma detoweringStep_prepend (pre : List (Gen × Bool)) {w₁ w₂ : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced (pre ++ w₂)) (h : DetoweringStep w₁ w₂) :
    DetoweringStep (pre ++ w₁) (pre ++ w₂) := by
  rcases h with ⟨_, p, q, r, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hred, pre ++ p, q, r, sa, sb,
      Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · exact ⟨hred, pre ++ p, q, r, sa, sb,
      Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩

private lemma clippingStep_prepend (pre : List (Gen × Bool)) {w₁ w₂ : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced (pre ++ w₂)) (h : ClippingStep w₁ w₂) :
    ClippingStep (pre ++ w₁) (pre ++ w₂) := by
  rcases h with ⟨_, p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂,
    hf₁, hf₂, hdk, hodd, rfl, rfl⟩
  have heq : ((horizPosCount ((pre ++ p) ++ pre₁ ++ q) : ℤ) - (horizPosCount (pre ++ p) : ℤ)) =
      ((horizPosCount (p ++ pre₁ ++ q) : ℤ) - (horizPosCount p : ℤ)) := by
    simp only [horizPosCount_append, Nat.cast_add]
    ring
  exact ⟨hred, pre ++ p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂,
    hf₁, hf₂, hdk, heq ▸ hodd, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma basicMoveStep_prepend (pre : List (Gen × Bool)) {w₁ w₂ : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced (pre ++ w₂)) (h : BasicMoveStep w₁ w₂) :
    BasicMoveStep (pre ++ w₁) (pre ++ w₂) := by
  rcases h with h1 | h2 | h3
  · exact Or.inl (evenCastlingStep_prepend pre hred h1)
  · exact Or.inr (Or.inl (detoweringStep_prepend pre hred h2))
  · exact Or.inr (Or.inr (clippingStep_prepend pre hred h3))

private lemma shift_two_basicMoveStep (r₀ r₁ r₂ : ℤ) (rs : List ℤ) (sb : Bool)
    (hr₀ : (sb = true → 0 ≤ r₀) ∧ (sb = false → r₀ ≤ 0))
    (hr₂ : (sb = true → 0 ≤ r₂) ∧ (sb = false → r₂ ≤ 0)) :
    let hd : ℤ := if sb then 1 else -1
    BasicMoveStep
      (horizProfileWord ((r₀ + hd) :: r₁ :: r₂ :: rs))
      (horizProfileWord (r₀ :: r₁ :: (r₂ + hd) :: rs)) := by
  intro hd
  have hsplit0 : genPowWord .b (r₀ + hd) = genPowWord .b r₀ ++ [(.b, sb)] :=
    genPowWord_b_add_back r₀ sb hr₀
  have hsplit2_front : genPowWord .b (r₂ + hd) = [(.b, sb)] ++ genPowWord .b r₂ :=
    genPowWord_b_add_front r₂ sb hr₂
  have hsplit_tail : horizProfileWord ((r₂ + hd) :: rs) =
      [(.b, sb)] ++ horizProfileWord (r₂ :: rs) := by
    cases rs with
    | nil => simp [hsplit2_front]
    | cons r₃ rs' => simp [hsplit2_front, List.append_assoc]
  have hred' : FreeGroup.IsReduced (horizProfileWord (r₀ :: r₁ :: (r₂ + hd) :: rs)) :=
    isReduced_horizProfileWord _
  rcases lt_trichotomy r₁ 0 with hr₁_neg | rfl | hr₁_pos
  · have hsplit1_front : genPowWord .b r₁ = [(.b, false)] ++ genPowWord .b (r₁ + 1) := by
      have h := genPowWord_b_add_front (r₁ + 1) false
        ⟨fun hs ↦ absurd hs (by decide), fun _ ↦ by omega⟩
      simpa [show (r₁ + 1) + -1 = r₁ by ring] using h
    have hsplit1_back : genPowWord .b r₁ = genPowWord .b (r₁ + 1) ++ [(.b, false)] := by
      have h := genPowWord_b_add_back (r₁ + 1) false
        ⟨fun hs ↦ absurd hs (by decide), fun _ ↦ by omega⟩
      simpa [show (r₁ + 1) + -1 = r₁ by ring] using h
    cases sb
    · refine Or.inr (Or.inl ⟨hred', genPowWord .b r₀, genPowWord .b (r₁ + 1),
        horizProfileWord (r₂ :: rs), true, false, Or.inl ⟨?_, ?_⟩⟩)
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit0, hsplit1_front]
        simp [List.append_assoc]
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_tail, hsplit1_back]
        simp [List.append_assoc]
    · refine Or.inr (Or.inr ⟨hred', genPowWord .b r₀, genPowWord .b (r₁ + 1),
        horizProfileWord (r₂ :: rs), true, true,
        [(.b, true), (.a, true)], [(.a, true), (.b, false)],
        [(.b, false), (.a, true)], [(.a, true), (.b, true)],
        -1, 1, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl, ?_, ?_, ?_⟩)
      · simp only [horizPosCount_append, horizPosCount_genPowWord_b, horizPosCount_cons_b,
          horizPosCount_cons_a, horizPosCount_nil]
        decide
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit0, hsplit1_back]
        simp [List.append_assoc]
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_tail, hsplit1_front]
        simp [List.append_assoc]
  · exact Or.inl (evenCastling_shift_two r₀ 0 r₂ rs sb hd rfl hr₀ hr₂ rfl)
  · have hsplit1_front : genPowWord .b r₁ = [(.b, true)] ++ genPowWord .b (r₁ - 1) := by
      have h := genPowWord_b_add_front (r₁ - 1) true
        ⟨fun _ ↦ by omega, fun hs ↦ absurd hs (by decide)⟩
      simpa [show (r₁ - 1) + 1 = r₁ by ring] using h
    have hsplit1_back : genPowWord .b r₁ = genPowWord .b (r₁ - 1) ++ [(.b, true)] := by
      have h := genPowWord_b_add_back (r₁ - 1) true
        ⟨fun _ ↦ by omega, fun hs ↦ absurd hs (by decide)⟩
      simpa [show (r₁ - 1) + 1 = r₁ by ring] using h
    cases sb
    · refine Or.inr (Or.inr ⟨hred', genPowWord .b r₀, genPowWord .b (r₁ - 1),
        horizProfileWord (r₂ :: rs), true, true,
        [(.b, false), (.a, true)], [(.a, true), (.b, true)],
        [(.b, true), (.a, true)], [(.a, true), (.b, false)],
        1, -1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), Or.inl ⟨rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩)
      · simp only [horizPosCount_append, horizPosCount_genPowWord_b, horizPosCount_cons_b,
          horizPosCount_cons_a, horizPosCount_nil]
        decide
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit0, hsplit1_back]
        simp [List.append_assoc]
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_tail, hsplit1_front]
        simp [List.append_assoc]
    · refine Or.inr (Or.inl ⟨hred', genPowWord .b r₀, genPowWord .b (r₁ - 1),
        horizProfileWord (r₂ :: rs), true, true, Or.inl ⟨?_, ?_⟩⟩)
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit0, hsplit1_front]
        simp [List.append_assoc]
      · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons, hsplit_tail, hsplit1_back]
        simp [List.append_assoc]

private def tailWeightedNorm : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: _ :: tl => ((List.range tl.length).map fun i ↦ (i + 2) * tl[i]!.natAbs).sum

private lemma tailWeightedNorm_eq_zero_iff :
    ∀ {r : List ℤ}, tailWeightedNorm r = 0 ↔ ∀ j : ℕ, 2 ≤ j → (hj : j < r.length) → r[j] = 0
  | [] => by
    simp only [tailWeightedNorm, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true]
  | [x] => by
    refine ⟨fun _ j hj hjt ↦ ?_, fun _ ↦ rfl⟩
    simp only [List.length_singleton] at hjt
    omega
  | r₀ :: r₁ :: tl => by
    rw [tailWeightedNorm, List.sum_eq_zero_iff]
    constructor
    · intro h j hj hjt
      have hj' : j - 2 < tl.length := by
        simp only [List.length_cons] at hjt
        omega
      have hmem : (j - 2 + 2) * tl[j - 2]!.natAbs ∈
          (List.range tl.length).map fun i ↦ (i + 2) * tl[i]!.natAbs :=
        List.mem_map.mpr ⟨j - 2, List.mem_range.mpr hj', rfl⟩
      have hz := h _ hmem
      rw [Nat.mul_eq_zero] at hz
      rcases hz with hpos | h0
      · omega
      · rw [getElem!_pos tl (j - 2) hj'] at h0
        have heq_idx : (r₀ :: r₁ :: tl)[j] = tl[j - 2] := by
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
          rfl
        rw [heq_idx]
        exact Int.natAbs_eq_zero.mp h0
    · intro h x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_range] at hi
      have hi2 : i + 2 < (r₀ :: r₁ :: tl).length := by
        simp only [List.length_cons]
        omega
      have hget : (r₀ :: r₁ :: tl)[i + 2] = tl[i] := rfl
      rw [getElem!_pos tl i hi, ← hget, h (i + 2) (by omega) hi2, Int.natAbs_zero, mul_zero]

private lemma exists_shift_step_of_tailWeightedNorm_pos (k m : ℤ)
    {r : List ℤ} (hr_len : 2 ≤ r.length)
    (hev_sum : evenIndexSum r = k + m) (hodd_sum : oddIndexSum r = k)
    (hev_s : ∀ i : ℕ, (h : 2 * i < r.length) →
      (0 ≤ k + m → 0 ≤ r[2 * i]) ∧ (k + m ≤ 0 → r[2 * i] ≤ 0))
    (hodd_s : ∀ i : ℕ, (h : 2 * i + 1 < r.length) →
      (0 ≤ k → 0 ≤ r[2 * i + 1]) ∧ (k ≤ 0 → r[2 * i + 1] ≤ 0))
    (hpos : 0 < tailWeightedNorm r) :
    ∃ r' : List ℤ, r'.length = r.length ∧
      evenIndexSum r' = k + m ∧ oddIndexSum r' = k ∧
      (∀ i : ℕ, (h : 2 * i < r'.length) →
        (0 ≤ k + m → 0 ≤ r'[2 * i]) ∧ (k + m ≤ 0 → r'[2 * i] ≤ 0)) ∧
      (∀ i : ℕ, (h : 2 * i + 1 < r'.length) →
        (0 ≤ k → 0 ≤ r'[2 * i + 1]) ∧ (k ≤ 0 → r'[2 * i + 1] ≤ 0)) ∧
      tailWeightedNorm r' < tailWeightedNorm r ∧
      BasicMoveStep (horizProfileWord r) (horizProfileWord r') := by
  have hne_zero : ∃ j, 2 ≤ j ∧ ∃ hj : j < r.length, r[j] ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hz : tailWeightedNorm r = 0 :=
      tailWeightedNorm_eq_zero_iff.mpr fun j hj hjt ↦ hnone j hj hjt
    omega
  obtain ⟨j, hj2, hjt, hj_ne⟩ := hne_zero
  set j₀ := j - 2
  have hj_eq : j = j₀ + 2 := by omega
  have hj₀_lt : j₀ + 2 < r.length := by omega
  set a := r[j₀]'(by omega)
  set b := r[j₀ + 1]'(by omega)
  set c := r[j₀ + 2]'hj₀_lt
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    simpa only [← hj_eq] using hj_ne
  set pref := r.take j₀
  set suf := r.drop (j₀ + 3)
  have hpref_len : pref.length = j₀ := List.length_take_of_le (by omega)
  have hr_split : r = pref ++ [a, b, c] ++ suf := by
    have h1 := List.take_append_drop (j₀ + 3) r
    have htake : r.take (j₀ + 3) = pref ++ [a, b, c] := by
      have ht2 := List.take_concat_get' r (j₀ + 2) hj₀_lt
      have ht1 := List.take_concat_get' r (j₀ + 1) (by omega)
      have ht0 := List.take_concat_get' r j₀ (by omega)
      rw [← ht2, ← ht1, ← ht0]
      simp only [pref, a, b, c, List.append_assoc, List.cons_append, List.nil_append]
    rw [← htake, h1]
  have hsgn_same : ∃ sb : Bool,
      let hd : ℤ := if sb then 1 else -1
      ((sb = true → 0 < c) ∧ (sb = false → c < 0)) ∧
      ((sb = true → 0 ≤ a) ∧ (sb = false → a ≤ 0)) ∧
      ((sb = true → 0 ≤ c - hd) ∧ (sb = false → c - hd ≤ 0)) ∧
      (c = (c - hd) + hd) := by
    rcases Nat.even_or_odd j₀ with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq0 : 2 * q = j₀ := by omega
      have hq2 : 2 * (q + 1) = j₀ + 2 := by omega
      have ha_s := hev_s q (by omega)
      have hc_s := hev_s (q + 1) (by omega)
      have ha_eq : r[2 * q]'(by omega) = a := by simp only [a, hq0]
      have hc_eq : r[2 * (q + 1)]'(by omega) = c := by simp only [c, hq2]
      rw [ha_eq] at ha_s; rw [hc_eq] at hc_s
      rcases le_total 0 (k + m) with hkm | hkm
      · have hc_pos : 0 < c := lt_of_le_of_ne (hc_s.1 hkm) hc_ne.symm
        refine ⟨true, ⟨fun _ ↦ hc_pos, by simp⟩, ?_, ?_, by ring⟩
        · simp [ha_s.1 hkm]
        · simp only [↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
          omega
      · have hc_neg : c < 0 := lt_of_le_of_ne (hc_s.2 hkm) hc_ne
        refine ⟨false, ⟨by simp, fun _ ↦ hc_neg⟩, ?_, ?_, by ring⟩
        · simp [ha_s.2 hkm]
        · simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and, forall_const]
          omega
    · have hq0 : 2 * q + 1 = j₀ := by omega
      have hq2 : 2 * (q + 1) + 1 = j₀ + 2 := by omega
      have ha_s := hodd_s q (by omega)
      have hc_s := hodd_s (q + 1) (by omega)
      have ha_eq : r[2 * q + 1]'(by omega) = a := by simp only [a, hq0]
      have hc_eq : r[2 * (q + 1) + 1]'(by omega) = c := by simp only [c, hq2]
      rw [ha_eq] at ha_s; rw [hc_eq] at hc_s
      rcases le_total 0 k with hk | hk
      · have hc_pos : 0 < c := lt_of_le_of_ne (hc_s.1 hk) hc_ne.symm
        refine ⟨true, ⟨fun _ ↦ hc_pos, by simp⟩, ?_, ?_, by ring⟩
        · simp [ha_s.1 hk]
        · simp only [↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
          omega
      · have hc_neg : c < 0 := lt_of_le_of_ne (hc_s.2 hk) hc_ne
        refine ⟨false, ⟨by simp, fun _ ↦ hc_neg⟩, ?_, ?_, by ring⟩
        · simp [ha_s.2 hk]
        · simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and, forall_const]
          omega
  obtain ⟨sb, hsb⟩ := hsgn_same
  set hd : ℤ := if sb then 1 else -1
  obtain ⟨hc_strict, ha_sgn, hc'_sgn, hc_eq⟩ := hsb
  set r' := pref ++ [a + hd, b, c - hd] ++ suf
  have hstep_tail : BasicMoveStep
      (horizProfileWord (a :: b :: ((c - hd) + hd) :: suf))
      (horizProfileWord ((a + hd) :: b :: (c - hd) :: suf)) :=
    BasicMoveStep.symm (isReduced_horizProfileWord _)
      (shift_two_basicMoveStep a b (c - hd) suf sb ha_sgn hc'_sgn)
  have hstep_tail' : BasicMoveStep
      (horizProfileWord (a :: b :: c :: suf))
      (horizProfileWord ((a + hd) :: b :: (c - hd) :: suf)) := by
    rwa [← hc_eq] at hstep_tail
  have hstep_full : BasicMoveStep (horizProfileWord r) (horizProfileWord r') := by
    have hpref_split : ∀ (P T₁ T₂ : List ℤ), T₁ ≠ [] → T₂ ≠ [] →
        ∃ u : List (Gen × Bool),
          horizProfileWord (P ++ T₁) = u ++ horizProfileWord T₁ ∧
          horizProfileWord (P ++ T₂) = u ++ horizProfileWord T₂ := by
      intro P T₁ T₂ hT₁ hT₂
      induction P with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons x xs ih =>
        obtain ⟨u, hu₁, hu₂⟩ := ih
        have h1 : xs ++ T₁ ≠ [] := by simp [hT₁]
        have h2 : xs ++ T₂ ≠ [] := by simp [hT₂]
        refine ⟨genPowWord .b x ++ [(.a, true)] ++ u, ?_, ?_⟩
        · simp only [List.cons_append, horizProfileWord_cons_of_ne_nil x h1, hu₁,
            List.append_assoc]
        · simp only [List.cons_append, horizProfileWord_cons_of_ne_nil x h2, hu₂,
            List.append_assoc]
    obtain ⟨u, hu₁, hu₂⟩ := hpref_split pref (a :: b :: c :: suf)
      ((a + hd) :: b :: (c - hd) :: suf) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    have hr1 : r = pref ++ (a :: b :: c :: suf) := by
      simpa [List.append_assoc] using hr_split
    have hr2 : r' = pref ++ ((a + hd) :: b :: (c - hd) :: suf) := by
      simp only [r', List.append_assoc, List.cons_append, List.nil_append]
    rw [hr1, hr2, hu₁, hu₂]
    exact basicMoveStep_prepend u (by rw [← hu₂]; exact isReduced_horizProfileWord _) hstep_tail'
  have hr'_len : r'.length = r.length := by
    rw [hr_split]
    simp [r', List.length_append]
  have hget_r' : ∀ i : ℕ, (hi : i < r'.length) →
      r'[i] = if i = j₀ then a + hd else if i = j₀ + 2 then c - hd else r[i]'(by omega) := by
    intro i hi
    have hsplit_r' : r' = pref ++ [a + hd, b, c - hd] ++ suf := rfl
    rcases lt_trichotomy i j₀ with hlt | rfl | hgt
    · have hp1 : i < pref.length := by omega
      have h1 : r'[i] = pref[i]'hp1 := by
        simp only [hsplit_r', List.append_assoc]
        exact List.getElem_append_left hp1
      have h2 : r[i]'(by omega) = pref[i]'hp1 := List.getElem_take.symm
      rw [h1, h2]; split_ifs <;> omega
    · have h1 : r'[pref.length]'(by omega) = a + hd := by
        simp [hsplit_r', List.append_assoc]
      simpa [hpref_len] using h1
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
      · subst heq1
        have h1 : r'[pref.length + 1]'(by omega) = b := by
          simp [hsplit_r', List.append_assoc]
        simpa [hpref_len, show j₀ + 1 ≠ j₀ by omega, show j₀ + 1 ≠ j₀ + 2 by omega] using h1
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with heq2 | hgt2
        · have hij : i = j₀ + 2 := heq2.symm
          subst hij
          have h1 : r'[pref.length + 2]'(by omega) = c - hd := by
            simp [hsplit_r', List.append_assoc]
          simpa [hpref_len, show j₀ + 2 ≠ j₀ by omega] using h1
        · have hsuf_i : i - (j₀ + 3) < suf.length := by
            simp only [suf, List.length_drop] at hi ⊢
            omega
          have h1 : r'[i] = suf[i - (j₀ + 3)]'hsuf_i := by
            simp only [hsplit_r']
            rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_cons, List.length_nil, hpref_len]
              omega)]
            congr 1
            simp only [List.length_append, List.length_cons, List.length_nil, hpref_len]
          have h2 : r[i]'(by omega) = suf[i - (j₀ + 3)]'hsuf_i := by
            simp only [suf, List.getElem_drop]
            congr 1; omega
          rw [h1, h2]; split_ifs <;> omega
  have hr'_sums : evenIndexSum r' = evenIndexSum r ∧ oddIndexSum r' = oddIndexSum r := by
    have hnf_r : ckNormalFormEquiv (ckEval (horizProfileWord r)) =
        ⟨oddIndexSum r, evenIndexSum r - oddIndexSum r, (r.length : ℤ) - 1⟩ :=
      ckNormalFormEquiv_ckEval_horizProfileWord (by intro h; simp [h] at hr_len)
    have hnf_r' : ckNormalFormEquiv (ckEval (horizProfileWord r')) =
        ⟨oddIndexSum r', evenIndexSum r' - oddIndexSum r', (r'.length : ℤ) - 1⟩ :=
      ckNormalFormEquiv_ckEval_horizProfileWord (by
        intro h
        simp only [h, List.length_nil] at hr'_len
        omega)
    rw [hstep_full.ckEval_eq, hnf_r] at hnf_r'
    have hk_eq : oddIndexSum r' = oddIndexSum r := (congrArg CKNormalForm.k hnf_r').symm
    have hm_eq := congrArg CKNormalForm.m hnf_r'
    simp only at hm_eq
    exact ⟨by omega, hk_eq⟩
  have hev_s' : ∀ i : ℕ, (h : 2 * i < r'.length) →
      (0 ≤ k + m → 0 ≤ r'[2 * i]) ∧ (k + m ≤ 0 → r'[2 * i] ≤ 0) := by
    intro i hi
    rw [hget_r' (2 * i) hi]
    rcases Nat.even_or_odd j₀ with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hi_lt : 2 * i < r.length := by omega
      have h0 := hev_s i hi_lt
      have hc_s := hev_s (q + 1) (by omega)
      have hc_val : r[2 * (q + 1)]'(by omega) = c := by dsimp only [c]; congr 1; omega
      rw [hc_val] at hc_s
      split_ifs with h1 h2
      · cases sb
        · have ha_le := ha_sgn.2 rfl
          have hc_lt := hc_strict.2 rfl
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun hkm ↦ absurd (hc_s.1 hkm) (by omega), fun _ ↦ by omega⟩
        · have ha_ge := ha_sgn.1 rfl
          have hc_gt := hc_strict.1 rfl
          simp only [hd, ↓reduceIte]
          exact ⟨fun _ ↦ by omega, fun hkm ↦ absurd (hc_s.2 hkm) (by omega)⟩
      · cases sb
        · have hc_le := hc'_sgn.2 rfl
          have hc_lt := hc_strict.2 rfl
          exact ⟨fun hkm ↦ absurd (hc_s.1 hkm) (by omega), fun _ ↦ hc_le⟩
        · have hc_ge := hc'_sgn.1 rfl
          have hc_gt := hc_strict.1 rfl
          exact ⟨fun _ ↦ hc_ge, fun hkm ↦ absurd (hc_s.2 hkm) (by omega)⟩
      · exact h0
    · have h1 : 2 * i ≠ j₀ := by omega
      have h2 : 2 * i ≠ j₀ + 2 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hev_s i (by omega)
  have hodd_s' : ∀ i : ℕ, (h : 2 * i + 1 < r'.length) →
      (0 ≤ k → 0 ≤ r'[2 * i + 1]) ∧ (k ≤ 0 → r'[2 * i + 1] ≤ 0) := by
    intro i hi
    rw [hget_r' (2 * i + 1) hi]
    rcases Nat.even_or_odd j₀ with ⟨q, hq⟩ | ⟨q, hq⟩
    · have h1 : 2 * i + 1 ≠ j₀ := by omega
      have h2 : 2 * i + 1 ≠ j₀ + 2 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hodd_s i (by omega)
    · have hi_lt : 2 * i + 1 < r.length := by omega
      have h0 := hodd_s i hi_lt
      have hc_s := hodd_s (q + 1) (by omega)
      have hc_val : r[2 * (q + 1) + 1]'(by omega) = c := by dsimp only [c]; congr 1; omega
      rw [hc_val] at hc_s
      split_ifs with h1 h2
      · cases sb
        · have ha_le := ha_sgn.2 rfl
          have hc_lt := hc_strict.2 rfl
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun hk ↦ absurd (hc_s.1 hk) (by omega), fun _ ↦ by omega⟩
        · have ha_ge := ha_sgn.1 rfl
          have hc_gt := hc_strict.1 rfl
          simp only [hd, ↓reduceIte]
          exact ⟨fun _ ↦ by omega, fun hk ↦ absurd (hc_s.2 hk) (by omega)⟩
      · cases sb
        · have hc_le := hc'_sgn.2 rfl
          have hc_lt := hc_strict.2 rfl
          exact ⟨fun hk ↦ absurd (hc_s.1 hk) (by omega), fun _ ↦ hc_le⟩
        · have hc_ge := hc'_sgn.1 rfl
          have hc_gt := hc_strict.1 rfl
          exact ⟨fun _ ↦ hc_ge, fun hk ↦ absurd (hc_s.2 hk) (by omega)⟩
      · exact h0
  have hnorm_lt : tailWeightedNorm r' < tailWeightedNorm r := by
    have hnorm_alt : ∀ L : List ℤ,
        tailWeightedNorm L =
          ((List.range L.length).map fun i ↦ if 2 ≤ i then i * L[i]!.natAbs else 0).sum := by
      intro L
      rcases L with _ | ⟨x₀, _ | ⟨x₁, tl⟩⟩
      · simp [tailWeightedNorm]
      · simp [tailWeightedNorm]
      · simp only [tailWeightedNorm, List.length_cons]
        clear * -
        have hmap : ∀ n : ℕ, ∀ f : ℕ → ℕ, f 0 = 0 → f 1 = 0 →
            ((List.range (n + 1 + 1)).map f).sum =
              ((List.range n).map (fun i ↦ f (i + 2))).sum := by
          intro n f h0 h1
          have hshift : ∀ m : ℕ, ∀ g : ℕ → ℕ,
              ((List.range (m + 1)).map g).sum =
                g 0 + ((List.range m).map (fun i ↦ g (i + 1))).sum := by
            intro m g
            induction m with
            | zero => simp
            | succ m ih =>
              have hlhs : ((List.range (m + 1 + 1)).map g).sum =
                  ((List.range (m + 1)).map g).sum + g (m + 1) := by
                rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton]
              have hrhs : ((List.range (m + 1)).map (fun i ↦ g (i + 1))).sum =
                  ((List.range m).map (fun i ↦ g (i + 1))).sum + g (m + 1) := by
                rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton]
              rw [hlhs, ih, hrhs, add_assoc]
          rw [hshift (n + 1) f, h0, zero_add, hshift n (fun i ↦ f (i + 1)), h1, zero_add]
        rw [hmap tl.length (fun i ↦ if 2 ≤ i then i * (x₀ :: x₁ :: tl)[i]!.natAbs else 0)
          (by simp) (by simp)]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        have hi_lt : i < tl.length := List.mem_range.mp hi
        have hi2 : i + 2 < (x₀ :: x₁ :: tl).length := by
          simp only [List.length_cons]
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          getElem!_pos (x₀ :: x₁ :: tl) (i + 2) hi2, getElem!_pos tl i hi_lt]
        rfl
    rw [hnorm_alt r', hnorm_alt r, hr'_len]
    have hc_abs : (c - hd).natAbs + 1 = c.natAbs := by
      cases sb
      · have hle : c - hd ≤ 0 := hc'_sgn.2 rfl
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hle ⊢; omega
      · have hge : 0 ≤ c - hd := hc'_sgn.1 rfl
        simp only [hd, ↓reduceIte] at hge ⊢; omega
    have ha_abs : (a + hd).natAbs ≤ a.natAbs + 1 := by
      cases sb
      · have hle : a ≤ 0 := ha_sgn.2 rfl
        simp only [hd, Bool.false_eq_true, ↓reduceIte]; omega
      · have hge : 0 ≤ a := ha_sgn.1 rfl
        simp only [hd, ↓reduceIte]; omega
    have hsum_split : ∀ (m : ℕ) (f : ℕ → ℕ),
        ((List.range m).map f).sum =
          ((List.range m).map (fun i ↦ if i = j₀ ∨ i = j₀ + 2 then 0 else f i)).sum +
            (if j₀ < m then f j₀ else 0) + (if j₀ + 2 < m then f (j₀ + 2) else 0) := by
      intro m f
      clear * -
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih]
        rcases eq_or_ne m j₀ with rfl | h1
        · split_ifs <;> omega
        · rcases eq_or_ne m (j₀ + 2) with rfl | h2
          · split_ifs <;> omega
          · split_ifs <;> omega
    rw [hsum_split r.length (fun i ↦ if 2 ≤ i then i * r'[i]!.natAbs else 0),
      hsum_split r.length (fun i ↦ if 2 ≤ i then i * r[i]!.natAbs else 0)]
    have hrest_eq :
        ((List.range r.length).map (fun i ↦ if i = j₀ ∨ i = j₀ + 2 then 0
          else if 2 ≤ i then i * r'[i]!.natAbs else 0)).sum =
        ((List.range r.length).map (fun i ↦ if i = j₀ ∨ i = j₀ + 2 then 0
          else if 2 ≤ i then i * r[i]!.natAbs else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have hi_lt : i < r.length := List.mem_range.mp hi
      have hi'_lt : i < r'.length := by omega
      split_ifs with h1 h2
      · rfl
      · rw [getElem!_pos r' i hi'_lt, getElem!_pos r i hi_lt, hget_r' i hi'_lt]
        have hne1 : i ≠ j₀ := fun h ↦ h1 (Or.inl h)
        have hne2 : i ≠ j₀ + 2 := fun h ↦ h1 (Or.inr h)
        simp [hne1, hne2]
      · rfl
    rw [hrest_eq]
    simp only [show j₀ < r.length by omega, hj₀_lt, ↓reduceIte]
    have hj0_r' : r'[j₀]! = a + hd := by
      have hi' : j₀ < r'.length := by omega
      rw [getElem!_pos r' j₀ hi', hget_r' j₀ hi']
      simp
    have hj2_r' : r'[j₀ + 2]! = c - hd := by
      have hi' : j₀ + 2 < r'.length := by omega
      rw [getElem!_pos r' (j₀ + 2) hi', hget_r' (j₀ + 2) hi']
      simp
    have hj0_r : r[j₀]! = a := getElem!_pos r j₀ (by omega)
    have hj2_r : r[j₀ + 2]! = c := getElem!_pos r (j₀ + 2) hj₀_lt
    rw [hj0_r', hj2_r', hj0_r, hj2_r]
    by_cases hj02 : 2 ≤ j₀
    · simp only [hj02, ↓reduceIte, show 2 ≤ j₀ + 2 by omega]
      have hsub : (j₀ + 2) * (c - hd).natAbs + (j₀ + 2) = (j₀ + 2) * c.natAbs := by
        rw [← hc_abs]; ring
      have hadd : j₀ * (a + hd).natAbs ≤ j₀ * a.natAbs + j₀ := by
        calc j₀ * (a + hd).natAbs ≤ j₀ * (a.natAbs + 1) := Nat.mul_le_mul_left j₀ ha_abs
          _ = j₀ * a.natAbs + j₀ := by ring
      omega
    · simp only [hj02, ↓reduceIte, show 2 ≤ j₀ + 2 by omega]
      have hsub : (j₀ + 2) * (c - hd).natAbs + (j₀ + 2) = (j₀ + 2) * c.natAbs := by
        rw [← hc_abs]; ring
      omega
  exact ⟨r', hr'_len, hr'_sums.1.trans hev_sum, hr'_sums.2.trans hodd_sum, hev_s', hodd_s',
    hnorm_lt, hstep_full⟩

/-- Every geodesic signed word `w` representing `(k, m, n)` with `1 ≤ n` is reachable from
`rawStandardWord k m n` (`b^{k+m} a b^k a^{n-1}`) by a finite sequence of `BasicMoveStep`s. -/
theorem reflTransGen_basicMoveStep_from_rawStandardWord (k m : ℤ) {n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    Relation.ReflTransGen BasicMoveStep (rawStandardWord k m n) w := by
  obtain ⟨_, _, _, r, ⟨hr_len, rfl, hev_sum, hodd_sum, _, _, hev_s, hodd_s⟩, _⟩ :=
    existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval
  have hreach_std : ∀ (N : ℕ) (r : List ℤ),
      tailWeightedNorm r = N →
      r.length = n.natAbs + 1 →
      evenIndexSum r = k + m → oddIndexSum r = k →
      (∀ i : ℕ, (h : 2 * i < r.length) →
        (0 ≤ k + m → 0 ≤ r[2 * i]) ∧ (k + m ≤ 0 → r[2 * i] ≤ 0)) →
      (∀ i : ℕ, (h : 2 * i + 1 < r.length) →
        (0 ≤ k → 0 ≤ r[2 * i + 1]) ∧ (k ≤ 0 → r[2 * i + 1] ≤ 0)) →
      Relation.ReflTransGen BasicMoveStep
        (horizProfileWord r)
        (horizProfileWord ((k + m) :: k :: List.replicate (n.natAbs - 1) 0)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro r hN hr_len' hev' hodd' hevs' hodds'
      by_cases h0 : N = 0
      · subst h0
        have hr_tail : ∀ j, 2 ≤ j → (hj : j < r.length) → r[j] = 0 :=
          tailWeightedNorm_eq_zero_iff.mp hN
        have hlen2 : 2 ≤ r.length := by omega
        rcases r with _ | ⟨r₀, _ | ⟨r₁, tl⟩⟩
        · simp at hlen2
        · simp at hlen2
        · have htl_zero : tl = List.replicate (n.natAbs - 1) 0 := by
            apply List.ext_getElem (by
              simp only [List.length_cons, List.length_replicate] at hr_len' ⊢
              omega)
            intro j hj1 hj2
            simp only [List.getElem_replicate]
            exact hr_tail (j + 2) (by omega) (by
              simp only [List.length_cons] at hr_len' ⊢
              omega)
          have htl_zero_sums : ∀ d : ℕ,
              evenIndexSum (List.replicate d 0) = 0 ∧ oddIndexSum (List.replicate d 0) = 0 := by
            intro d
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [List.replicate_succ, evenIndexSum_cons, oddIndexSum_cons, ihd.1, ihd.2, zero_add]
              exact ⟨rfl, rfl⟩
          have htl_ev : evenIndexSum tl = 0 := by
            rw [htl_zero]; exact (htl_zero_sums (n.natAbs - 1)).1
          have htl_odd : oddIndexSum tl = 0 := by
            rw [htl_zero]; exact (htl_zero_sums (n.natAbs - 1)).2
          have hr₀ : r₀ = k + m := by
            simp only [evenIndexSum_cons, oddIndexSum_cons, htl_ev] at hev'
            omega
          have hr₁ : r₁ = k := by
            simp only [oddIndexSum_cons, evenIndexSum_cons, htl_odd] at hodd'
            omega
          rw [hr₀, hr₁, htl_zero]
      · have hpos : 0 < tailWeightedNorm r := by omega
        obtain ⟨r', hr'_len, hev'', hodd'', hevs'', hodds'', hlt, hstep⟩ :=
          exists_shift_step_of_tailWeightedNorm_pos k m (by omega) hev' hodd' hevs' hodds' hpos
        have htail := ih (tailWeightedNorm r') (by omega) r' rfl (by omega) hev'' hodd'' hevs''
          hodds''
        exact Relation.ReflTransGen.head hstep htail
  have hfwd := hreach_std (tailWeightedNorm r) r rfl hr_len hev_sum hodd_sum hev_s hodd_s
  rw [horizProfileWord_stdProfile k m hn, ← rawStandardWord_def] at hfwd
  have hsymm : ∀ {u v : List (Gen × Bool)},
      FreeGroup.IsReduced u → Relation.ReflTransGen BasicMoveStep u v →
      Relation.ReflTransGen BasicMoveStep v u := by
    intro u v hu huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c h_ub hbc ih =>
      have hb_red : FreeGroup.IsReduced b := by
        clear hbc ih
        induction h_ub with
        | refl => exact hu
        | @tail x y _ hxy _ =>
          rcases hxy with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr
      exact Relation.ReflTransGen.head (BasicMoveStep.symm hb_red hbc) ih
  exact hsymm (isReduced_horizProfileWord r) hfwd

/-! ### Horizontal Sign Reflection and Negative-`n` Completeness -/

/-- Horizontal sign-reflection map on signed generator words, sending `(.a, s) ↦ (.a, !s)` and
fixing `(.b, s) ↦ (.b, s)`. -/
def reflectWord (w : List (Gen × Bool)) : List (Gen × Bool) :=
  w.map fun p : Gen × Bool ↦ match p with | (.a, s) => (.a, !s) | (.b, s) => (.b, s)

theorem reflectWord_def (w : List (Gen × Bool)) :
    reflectWord w =
      w.map fun p : Gen × Bool ↦ match p with | (.a, s) => (.a, !s) | (.b, s) => (.b, s) := by
  rfl

@[simp, grind =] theorem reflectWord_nil : reflectWord [] = [] := by rfl

@[simp, grind =] theorem reflectWord_cons_a (s : Bool) (w : List (Gen × Bool)) :
    reflectWord ((.a, s) :: w) = (.a, !s) :: reflectWord w := by rfl

@[simp, grind =] theorem reflectWord_cons_b (s : Bool) (w : List (Gen × Bool)) :
    reflectWord ((.b, s) :: w) = (.b, s) :: reflectWord w := by rfl

@[simp, grind =] theorem reflectWord_append (u v : List (Gen × Bool)) :
    reflectWord (u ++ v) = reflectWord u ++ reflectWord v := by
  simp [reflectWord_def]

@[simp, grind =] theorem length_reflectWord (w : List (Gen × Bool)) :
    (reflectWord w).length = w.length := by
  simp [reflectWord_def]

@[simp, grind =] theorem reflectWord_involutive (w : List (Gen × Bool)) :
    reflectWord (reflectWord w) = w := by
  induction w with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | _, s⟩ <;> simp [ih]

@[simp, grind =] theorem ckEval_reflectWord (w : List (Gen × Bool)) :
    ckEval (reflectWord w) = ckNegNAut (ckEval w) := by
  induction w with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨_ | _, _ | _⟩ <;>
      simp [ckEval_cons, ckLetter_at, ckLetter_af, ckLetter_bt, ckLetter_bf, ih]

@[simp, grind =] theorem reflectWord_genPowWord_b (z : ℤ) :
    reflectWord (genPowWord .b z) = genPowWord .b z := by
  rw [reflectWord_def, genPowWord_def]
  split_ifs <;> simp

@[simp, grind =] theorem reflectWord_genPowWord_a (z : ℤ) :
    reflectWord (genPowWord .a z) = genPowWord .a (-z) := by
  rw [reflectWord_def, genPowWord_def, genPowWord_def]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    simp
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    simp

/-- Under horizontal sign reflection `reflectWord`, `rawStandardWord k m (-n)` for `n < 0`
evaluates to the canonical standard word `standardWord ⟨k, m, n⟩`. -/
theorem reflectWord_rawStandardWord (k m : ℤ) {n : ℤ} (hn : n < 0) :
    standardWord ⟨k, m, n⟩ = reflectWord (rawStandardWord k m (-n)) := by
  rw [standardWord_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), rawStandardWord_def]
  simp [show -(-n - 1) = n + 1 by ring]

private lemma isReduced_reflectWord_iff (w : List (Gen × Bool)) :
    FreeGroup.IsReduced (reflectWord w) ↔ FreeGroup.IsReduced w := by
  have hred_step : ∀ u v, FreeGroup.Red.Step u v →
      FreeGroup.Red.Step (reflectWord u) (reflectWord v) := by
    intro u v h
    cases h with
    | @not l₁ l₂ x b =>
      cases x
      · rw [reflectWord_append, reflectWord_append, reflectWord_cons_a, reflectWord_cons_a]
        exact FreeGroup.Red.Step.not
      · rw [reflectWord_append, reflectWord_append, reflectWord_cons_b, reflectWord_cons_b]
        exact FreeGroup.Red.Step.not
  constructor
  · intro h
    rw [FreeGroup.isReduced_iff_not_step] at h ⊢
    intro v hv
    exact h (reflectWord v) (hred_step w v hv)
  · intro h
    rw [FreeGroup.isReduced_iff_not_step] at h ⊢
    intro v hv
    have h2 := hred_step (reflectWord w) v hv
    rw [reflectWord_involutive] at h2
    exact h (reflectWord v) h2

private lemma isGeodesic_reflectWord_iff (w : List (Gen × Bool)) :
    ckGenerators.IsGeodesic (reflectWord w) ↔ ckGenerators.IsGeodesic w := by
  rw [ckGenerators_isGeodesic_iff, ckGenerators_isGeodesic_iff, ckEval_reflectWord,
    wordLength_ckNegNAut, length_reflectWord]

private lemma horizPosCount_reflectWord (w : List (Gen × Bool)) :
    horizPosCount (reflectWord w) = horizPosCount w := by
  induction w with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | _, s⟩ <;> simp [ih]

private lemma basicMoveStep_reflectWord {w w' : List (Gen × Bool)} (h : BasicMoveStep w w') :
    BasicMoveStep (reflectWord w) (reflectWord w') := by
  rcases h with ⟨hr, u, v, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨hr, p, q, r, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨hr, p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂, hf₁, hf₂, hdk, hodd, rfl, rfl⟩
  · refine Or.inl ⟨(isReduced_reflectWord_iff _).mpr hr, reflectWord u, reflectWord v, !sa, sb,
      Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · refine Or.inl ⟨(isReduced_reflectWord_iff _).mpr hr, reflectWord u, reflectWord v, !sa, sb,
      Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · refine Or.inr (Or.inl ⟨(isReduced_reflectWord_iff _).mpr hr,
      reflectWord p, reflectWord q, reflectWord r, !sa, sb,
      Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩)
  · refine Or.inr (Or.inl ⟨(isReduced_reflectWord_iff _).mpr hr,
      reflectWord p, reflectWord q, reflectWord r, !sa, sb,
      Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩)
  · have hcf_refl : ∀ {sa : Bool} {pre post : List (Gen × Bool)} {dk : ℤ},
        IsCornerFlipPair sa pre post dk →
        IsCornerFlipPair (!sa) (reflectWord pre) (reflectWord post) dk := by
      intro sa pre post dk hcf
      rcases hcf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    refine Or.inr (Or.inr ⟨(isReduced_reflectWord_iff _).mpr hr,
      reflectWord p, reflectWord q, reflectWord r, !sa₁, !sa₂,
      reflectWord pre₁, reflectWord post₁, reflectWord pre₂, reflectWord post₂, dk₁, dk₂,
      hcf_refl hf₁, hcf_refl hf₂, hdk, ?_, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩)
    rw [← reflectWord_append, ← reflectWord_append, horizPosCount_reflectWord,
      horizPosCount_reflectWord]
    exact hodd

/-- For any `(k, m, n) ∈ ℤ^3` with `n ≠ 0`, every geodesic representative `w` of `(k, m, n)` is
reachable from `standardWord ⟨k, m, n⟩` by a finite sequence of `BasicMoveStep`s. -/
theorem reflTransGen_basicMoveStep_of_n_ne_zero (k m : ℤ) {n : ℤ} (hn : n ≠ 0)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    Relation.ReflTransGen BasicMoveStep (standardWord ⟨k, m, n⟩) w := by
  by_cases hn_pos : 1 ≤ n
  · have hstd : standardWord ⟨k, m, n⟩ = rawStandardWord k m n := by
      simp [standardWord_def, standardWordNonneg_def, show 0 ≤ n by omega,
        show ¬ (k = 0 ∧ n = 0) by omega]
    rw [hstd]
    exact reflTransGen_basicMoveStep_from_rawStandardWord k m hn_pos hw heval
  · have hn_lt : n < 0 := by omega
    have hn_neg : 1 ≤ -n := by omega
    rw [reflectWord_rawStandardWord k m hn_lt]
    have hw_refl : ckGenerators.IsGeodesic (reflectWord w) :=
      (isGeodesic_reflectWord_iff w).mpr hw
    have hev_refl : ckEval (reflectWord w) = ckNormalFormEquiv.symm ⟨k, m, -n⟩ := by
      rw [ckEval_reflectWord, heval]
      apply ckNormalFormEquiv.injective
      simp
    have hreach := reflTransGen_basicMoveStep_from_rawStandardWord k m hn_neg hw_refl hev_refl
    have hmap : ∀ {u v : List (Gen × Bool)}, Relation.ReflTransGen BasicMoveStep u v →
        Relation.ReflTransGen BasicMoveStep (reflectWord u) (reflectWord v) := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (basicMoveStep_reflectWord hstep)
    have hfinal := hmap hreach
    rwa [reflectWord_involutive] at hfinal

/-! ### Vertical-Fiber (`n = 0`) Loop Moves and Full Connectivity -/

private lemma isReduced_genPowWord_b (z : ℤ) : FreeGroup.IsReduced (genPowWord .b z) := by
  rw [FreeGroup.isReduced_iff_reduce_eq, genPowWord_def]
  split_ifs <;> exact FreeGroup.reduce_replicate _ _

private lemma isReduced_loopWord (r₀ r₁ r₂ : ℤ) (sa : Bool) (hr₁ : r₁ ≠ 0) :
    FreeGroup.IsReduced (genPowWord .b r₀ ++ [(.a, sa)] ++ genPowWord .b r₁ ++
      [(.a, !sa)] ++ genPowWord .b r₂) := by
  have hrel : ∀ A B : List (Gen × Bool),
      FreeGroup.IsReduced A → FreeGroup.IsReduced B →
      (∀ x ∈ A.getLast?, ∀ y ∈ B.head?, x.1 ≠ y.1) →
      FreeGroup.IsReduced (A ++ B) := by
    intro A B hA hB hne
    rw [FreeGroup.IsReduced] at hA hB ⊢
    exact hA.append hB fun x hx y hy hxy ↦ absurd hxy (hne x hx y hy)
  have hstep1 : FreeGroup.IsReduced ([(.a, !sa)] ++ genPowWord .b r₂) := by
    refine hrel [(.a, !sa)] (genPowWord .b r₂) (by simp [FreeGroup.IsReduced])
      (isReduced_genPowWord_b r₂) ?_
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx
    have hy_mem : y ∈ genPowWord .b r₂ := List.mem_of_mem_head? hy
    have hy_b : y.1 = .b := by
      rw [genPowWord_def] at hy_mem
      split_ifs at hy_mem <;> simp_all
    simp [hy_b]
  have hstep2 : FreeGroup.IsReduced (genPowWord .b r₁ ++ ([(.a, !sa)] ++ genPowWord .b r₂)) := by
    refine hrel (genPowWord .b r₁) ([(.a, !sa)] ++ genPowWord .b r₂)
      (isReduced_genPowWord_b r₁) hstep1 ?_
    intro x hx y hy
    have hx_mem : x ∈ genPowWord .b r₁ := List.mem_of_mem_getLast? hx
    have hx_b : x.1 = .b := by
      rw [genPowWord_def] at hx_mem
      split_ifs at hx_mem <;> simp_all
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hy
    subst hy
    simp [hx_b]
  have hr₁_ne_nil : genPowWord .b r₁ ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [hr₁] at hlen
  have hstep3 : FreeGroup.IsReduced
      ([(.a, sa)] ++ (genPowWord .b r₁ ++ ([(.a, !sa)] ++ genPowWord .b r₂))) := by
    refine hrel [(.a, sa)] _ (by simp [FreeGroup.IsReduced]) hstep2 ?_
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [List.head?_append_of_ne_nil _ hr₁_ne_nil] at hy
    have hy_mem : y ∈ genPowWord .b r₁ := List.mem_of_mem_head? hy
    have hy_b : y.1 = .b := by
      rw [genPowWord_def] at hy_mem
      split_ifs at hy_mem <;> simp_all
    simp [hy_b]
  have hstep4 : FreeGroup.IsReduced
      (genPowWord .b r₀ ++ ([(.a, sa)] ++
        (genPowWord .b r₁ ++ ([(.a, !sa)] ++ genPowWord .b r₂)))) := by
    refine hrel (genPowWord .b r₀) _ (isReduced_genPowWord_b r₀) hstep3 ?_
    intro x hx y hy
    have hx_mem : x ∈ genPowWord .b r₀ := List.mem_of_mem_getLast? hx
    have hx_b : x.1 = .b := by
      rw [genPowWord_def] at hx_mem
      split_ifs at hx_mem <;> simp_all
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hy
    subst hy
    simp [hx_b]
  simpa [List.append_assoc] using hstep4

private lemma reflTransGen_extendedBasicMoveStep_n_zero (k m : ℤ)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, 0⟩) :
    Relation.ReflTransGen ExtendedBasicMoveStep (standardWord ⟨k, m, 0⟩) w := by
  have hpar := (ckGenerators_isGeodesic_iff_parityDecomposition w).mp hw
  rw [heval, ckNormalFormEquiv.apply_symm_apply] at hpar
  dsimp only at hpar
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hpar
  by_cases hk0 : k = 0
  · subst hk0
    have hstd : standardWord ⟨0, m, 0⟩ = genPowWord .b m := by
      simp [standardWord_def, standardWordNonneg_def]
    rw [hstd]
    have hh_nil : horizLetters w = [] := by
      have h := hpar.2.2
      rwa [ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)] at h
    have hnoA : ∀ x ∈ w, x.1 = .b := by
      clear * - hh_nil
      induction w with
      | nil => intro x hx; simp at hx
      | cons x xs ih =>
        intro y hy
        rcases x with ⟨_ | _, s⟩
        · simp [horizLetters_cons_a] at hh_nil
        · rcases List.mem_cons.mp hy with rfl | htl
          · rfl
          · exact ih (by simpa [horizLetters_cons_b] using hh_nil) y htl
    obtain ⟨z, rfl, _, _⟩ := split_b_only_word hnoA (isReduced_of_isGeodesic hw)
    have hz : z = m := by
      have hnf := congrArg (fun g ↦ (ckNormalFormEquiv g).m) heval
      simpa using hnf
    subst hz
    exact Relation.ReflTransGen.refl
  · have hstd : standardWord ⟨k, m, 0⟩ =
        genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ [(.a, false)] := by
      have ha1 : genPowWord .a (-1) = [(.a, false)] := by
        rw [genPowWord_def]
        decide
      simp [standardWord_def, standardWordNonneg_def, hk0, rawStandardWord_def, ha1]
    rw [hstd]
    have hw_len : w.length = (k + m).natAbs + k.natAbs + 2 := by
      rw [← (ckGenerators_isGeodesic_iff w).mp hw, heval, wordLength_ckSymmGenSet_eq,
        ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_zero hk0 m]
    have h_a_list : horizLetters w = [true, false] ∨ horizLetters w = [false, true] := by
      have h := hpar.2.2
      rwa [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hk0)] at h
    have hsplit_two_a : ∀ (L : List (Gen × Bool)) (sa : Bool),
        horizLetters L = [sa, !sa] → FreeGroup.IsReduced L →
        ∃ r₀ r₁ r₂ : ℤ,
          L = genPowWord .b r₀ ++ [(.a, sa)] ++ genPowWord .b r₁ ++ [(.a, !sa)] ++
            genPowWord .b r₂ := by
      intro L sa haL hredL
      have hfirst : ∀ (M : List (Gen × Bool)) (x : Bool) (xs : List Bool),
          horizLetters M = x :: xs → FreeGroup.IsReduced M →
          ∃ r₀ : ℤ, ∃ tail : List (Gen × Bool),
            M = genPowWord .b r₀ ++ [(.a, x)] ++ tail ∧
            horizLetters tail = xs ∧ FreeGroup.IsReduced tail := by
        intro M x xs haM hredM
        induction M with
        | nil => simp [horizLetters_nil] at haM
        | cons c cs ihM =>
          rcases c with ⟨_ | _, sc⟩
          · simp only [horizLetters_cons_a, List.cons.injEq] at haM
            obtain ⟨rfl, htl⟩ := haM
            refine ⟨0, cs, by simp [genPowWord_def], htl, ?_⟩
            rw [FreeGroup.isReduced_iff_not_step] at hredM ⊢
            intro u hu
            exact hredM ((.a, sc) :: u) (FreeGroup.Red.Step.cons hu)
          · have hred_cs : FreeGroup.IsReduced cs := by
              rw [FreeGroup.isReduced_iff_not_step] at hredM ⊢
              intro u hu
              exact hredM ((.b, sc) :: u) (FreeGroup.Red.Step.cons hu)
            obtain ⟨r₀', tail, hcs_eq, htail_a, htail_red⟩ :=
              ihM (by simpa only [horizLetters_cons_b] using haM) hred_cs
            have hnot_opp : (sc = true → 0 ≤ r₀') ∧ (sc = false → r₀' ≤ 0) := by
              refine ⟨fun hsc ↦ ?_, fun hsc ↦ ?_⟩
              · subst hsc
                by_contra hneg
                push Not at hneg
                have hhead : genPowWord .b r₀' = (.b, false) :: genPowWord .b (r₀' + 1) := by
                  have h := genPowWord_b_add_front (r₀' + 1) false
                    ⟨fun hs ↦ absurd hs (by decide), fun _ ↦ by omega⟩
                  simpa [show (r₀' + 1) + -1 = r₀' by ring] using h
                rw [hhead, List.cons_append, List.cons_append] at hcs_eq
                rw [hcs_eq] at hredM
                have hstep : FreeGroup.Red.Step
                    ([] ++ (.b, true) :: (.b, !true) ::
                      (genPowWord .b (r₀' + 1) ++ [(.a, x)] ++ tail))
                    ([] ++ (genPowWord .b (r₀' + 1) ++ [(.a, x)] ++ tail)) :=
                  FreeGroup.Red.Step.not
                exact hredM.not_step hstep
              · subst hsc
                by_contra hpos
                push Not at hpos
                have hhead : genPowWord .b r₀' = (.b, true) :: genPowWord .b (r₀' - 1) := by
                  have h := genPowWord_b_add_front (r₀' - 1) true
                    ⟨fun _ ↦ by omega, fun hs ↦ absurd hs (by decide)⟩
                  simpa [show (r₀' - 1) + 1 = r₀' by ring] using h
                rw [hhead, List.cons_append, List.cons_append] at hcs_eq
                rw [hcs_eq] at hredM
                have hstep : FreeGroup.Red.Step
                    ([] ++ (.b, false) :: (.b, !false) ::
                      (genPowWord .b (r₀' - 1) ++ [(.a, x)] ++ tail))
                    ([] ++ (genPowWord .b (r₀' - 1) ++ [(.a, x)] ++ tail)) :=
                  FreeGroup.Red.Step.not
                exact hredM.not_step hstep
            refine ⟨r₀' + (if sc then 1 else -1), tail, ?_, htail_a, htail_red⟩
            rw [hcs_eq, genPowWord_b_add_front r₀' sc hnot_opp]
            simp [List.append_assoc]
      obtain ⟨r₀, tail₁, hL1, ha1, hred1⟩ := hfirst L sa [(!sa)] haL hredL
      obtain ⟨r₁, tail₂, hL2, ha2, hred2⟩ := hfirst tail₁ (!sa) [] ha1 hred1
      have hnoA2 : ∀ x ∈ tail₂, x.1 = .b := by
        intro ⟨g, sg⟩ hx
        cases g
        · clear * - ha2 hx
          induction tail₂ with
          | nil => simp at hx
          | cons y ys ih =>
            rcases List.mem_cons.mp hx with rfl | htl
            · simp [horizLetters_cons_a] at ha2
            · rcases y with ⟨_ | _, _⟩
              · simp [horizLetters_cons_a] at ha2
              · exact ih (by simpa only [horizLetters_cons_b] using ha2) htl
        · rfl
      obtain ⟨r₂, htail2, _, _⟩ := split_b_only_word hnoA2 hred2
      refine ⟨r₀, r₁, r₂, ?_⟩
      rw [hL1, hL2, htail2]
      simp [List.append_assoc]
    have heval_loop : ∀ (r₀ r₁ r₂ : ℤ) (sa : Bool),
        ckNormalFormEquiv (ckEval (genPowWord .b r₀ ++ [(.a, sa)] ++ genPowWord .b r₁ ++
          [(.a, !sa)] ++ genPowWord .b r₂)) =
        ⟨r₁, r₀ - r₁ + r₂, 0⟩ := by
      intro r₀ r₁ r₂ sa
      have h1 : ckLetter (.a, sa) * ckB ^ r₁ * ckLetter (.a, !sa) = ckT ^ r₁ * ckB ^ (-r₁) := by
        cases sa <;> simp only [ckLetter_at, ckLetter_af, Bool.not_false, Bool.not_true]
        · rw [ckA_inv_mul_ckB_zpow]; group
        · rw [ckA_mul_ckB_zpow]; group
      simp only [ckEval_append, ckEval_genPowWord_b, ckEval_singleton]
      have hprod : ckB ^ r₀ * ckLetter (.a, sa) * ckB ^ r₁ * ckLetter (.a, !sa) * ckB ^ r₂ =
          ckT ^ r₁ * ckB ^ (r₀ - r₁ + r₂) := by
        calc ckB ^ r₀ * ckLetter (.a, sa) * ckB ^ r₁ * ckLetter (.a, !sa) * ckB ^ r₂
            = ckB ^ r₀ * (ckLetter (.a, sa) * ckB ^ r₁ * ckLetter (.a, !sa)) * ckB ^ r₂ := by
                group
          _ = ckB ^ r₀ * (ckT ^ r₁ * ckB ^ (-r₁)) * ckB ^ r₂ := by rw [h1]
          _ = (ckB ^ r₀ * ckT ^ r₁) * (ckB ^ (-r₁) * ckB ^ r₂) := by group
          _ = ckT ^ r₁ * (ckB ^ r₀ * (ckB ^ (-r₁) * ckB ^ r₂)) := by
                rw [← ckT_zpow_comm]; group
          _ = ckT ^ r₁ * ckB ^ (r₀ - r₁ + r₂) := by
                rw [← zpow_add, ← zpow_add, show r₀ + (-r₁ + r₂) = r₀ - r₁ + r₂ by ring]
      rw [hprod, map_mul, ckNormalFormEquiv_ckT_zpow, ckNormalFormEquiv_ckB_zpow]
      have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
      ext <;> simp [hev0]
    have hloop_connect : ∀ (r₀ r₂ : ℤ) (sa : Bool),
        r₀.natAbs + r₂.natAbs = (k + m).natAbs →
        r₀ + r₂ = k + m →
        Relation.ReflTransGen ExtendedBasicMoveStep
          (genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ [(.a, false)])
          (genPowWord .b r₀ ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
            genPowWord .b r₂) := by
      intro r₀ r₂ sa hr_abs hr_sum
      have hsame_sign : (0 ≤ r₀ ∧ 0 ≤ r₂) ∨ (r₀ ≤ 0 ∧ r₂ ≤ 0) := by omega
      have hstep_sa : Relation.ReflTransGen ExtendedBasicMoveStep
          (genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ [(.a, false)])
          (genPowWord .b (k + m) ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
            genPowWord .b 0) := by
        cases sa
        · refine Relation.ReflTransGen.single (Or.inr ⟨isReduced_loopWord (k + m) k 0 false hk0,
            genPowWord .b (k + m), [], k, true, Or.inl ⟨by simp [List.append_assoc],
              by simp [genPowWord_def, List.append_assoc]⟩⟩)
        · rw [show genPowWord .b 0 = [] by simp [genPowWord_def], List.append_nil]
          exact Relation.ReflTransGen.refl
      have hmove_r2 : ∀ (d : ℕ) (x y : ℤ), y.natAbs = d →
          x + y = k + m → ((0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) →
          Relation.ReflTransGen ExtendedBasicMoveStep
            (genPowWord .b (k + m) ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
              genPowWord .b 0)
            (genPowWord .b x ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
              genPowWord .b y) := by
        intro d
        induction d with
        | zero =>
          intro x y hy hsum _
          have hy0 : y = 0 := Int.natAbs_eq_zero.mp hy
          subst hy0
          have hx : x = k + m := by omega
          subst hx
          exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro x y hy hsum hsgn
          rcases hsgn with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
          · have hx_eq : x + 1 + (y - 1) = k + m := by omega
            have hy_eq : (y - 1).natAbs = d := by omega
            have ih' := ih (x + 1) (y - 1) hy_eq hx_eq (Or.inl ⟨by omega, by omega⟩)
            have hstep : LoopCycleStep
                (genPowWord .b (x + 1) ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
                  genPowWord .b (y - 1))
                (genPowWord .b x ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
                  genPowWord .b y) := by
              refine ⟨isReduced_loopWord x k y sa hk0, genPowWord .b x, genPowWord .b (y - 1),
                k, sa, Or.inr ⟨true, Or.inl ⟨?_, ?_⟩⟩⟩
              · have hx1 : genPowWord .b (x + 1) = genPowWord .b x ++ [(.b, true)] :=
                  genPowWord_b_add_back x true ⟨fun _ ↦ hx0, fun hs ↦ absurd hs (by decide)⟩
                rw [hx1]; simp [List.append_assoc]
              · have hy1 : genPowWord .b y = [(.b, true)] ++ genPowWord .b (y - 1) := by
                  have h := genPowWord_b_add_front (y - 1) true
                    ⟨fun _ ↦ by omega, fun hs ↦ absurd hs (by decide)⟩
                  simpa [show (y - 1) + 1 = y by ring] using h
                rw [hy1]; simp [List.append_assoc]
            exact ih'.tail (Or.inr hstep)
          · have hx_eq : x - 1 + (y + 1) = k + m := by omega
            have hy_eq : (y + 1).natAbs = d := by omega
            have ih' := ih (x - 1) (y + 1) hy_eq hx_eq (Or.inr ⟨by omega, by omega⟩)
            have hstep : LoopCycleStep
                (genPowWord .b (x - 1) ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
                  genPowWord .b (y + 1))
                (genPowWord .b x ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++
                  genPowWord .b y) := by
              refine ⟨isReduced_loopWord x k y sa hk0, genPowWord .b x, genPowWord .b (y + 1),
                k, sa, Or.inr ⟨false, Or.inl ⟨?_, ?_⟩⟩⟩
              · have hx1 : genPowWord .b (x - 1) = genPowWord .b x ++ [(.b, false)] := by
                  have h := genPowWord_b_add_back x false
                    ⟨fun hs ↦ absurd hs (by decide), fun _ ↦ hx0⟩
                  simpa [show x + -1 = x - 1 by ring] using h
                rw [hx1]; simp [List.append_assoc]
              · have hy1 : genPowWord .b y = [(.b, false)] ++ genPowWord .b (y + 1) := by
                  have h := genPowWord_b_add_front (y + 1) false
                    ⟨fun hs ↦ absurd hs (by decide), fun _ ↦ by omega⟩
                  simpa [show (y + 1) + -1 = y by ring] using h
                rw [hy1]; simp [List.append_assoc]
            exact ih'.tail (Or.inr hstep)
      exact hstep_sa.trans (hmove_r2 r₂.natAbs r₀ r₂ rfl hr_sum hsame_sign)
    rcases h_a_list with ha_tf | ha_ft
    · obtain ⟨r₀, r₁, r₂, rfl⟩ := hsplit_two_a w true ha_tf (isReduced_of_isGeodesic hw)
      have hnf := heval_loop r₀ r₁ r₂ true
      rw [heval, ckNormalFormEquiv.apply_symm_apply] at hnf
      have hr1_eq : r₁ = k := (congrArg CKNormalForm.k hnf).symm
      have hm_eq := congrArg CKNormalForm.m hnf
      simp only at hm_eq
      subst r₁
      have hr02_sum : r₀ + r₂ = k + m := by omega
      have hlen_w : (genPowWord .b r₀ ++ [(Gen.a, true)] ++ genPowWord .b k ++ [(Gen.a, !true)] ++
          genPowWord .b r₂).length = r₀.natAbs + k.natAbs + r₂.natAbs + 2 := by
        simp only [List.length_append, List.length_singleton, length_genPowWord]
        omega
      rw [hlen_w] at hw_len
      exact hloop_connect r₀ r₂ true (by omega) hr02_sum
    · obtain ⟨r₀, r₁, r₂, rfl⟩ := hsplit_two_a w false ha_ft (isReduced_of_isGeodesic hw)
      have hnf := heval_loop r₀ r₁ r₂ false
      rw [heval, ckNormalFormEquiv.apply_symm_apply] at hnf
      have hr1_eq : r₁ = k := (congrArg CKNormalForm.k hnf).symm
      have hm_eq := congrArg CKNormalForm.m hnf
      simp only at hm_eq
      subst r₁
      have hr02_sum : r₀ + r₂ = k + m := by omega
      have hlen_w : (genPowWord .b r₀ ++ [(Gen.a, false)] ++ genPowWord .b k ++ [(Gen.a, !false)] ++
          genPowWord .b r₂).length = r₀.natAbs + k.natAbs + r₂.natAbs + 2 := by
        simp only [List.length_append, List.length_singleton, length_genPowWord]
        omega
      rw [hlen_w] at hw_len
      exact hloop_connect r₀ r₂ false (by omega) hr02_sum

/-- For every `(k, m, n) ∈ ℤ^3`, every geodesic representative `w` of `(k, m, n)` is reachable from
`standardWord ⟨k, m, n⟩` by a finite sequence of `ExtendedBasicMoveStep`s (using `BasicMoveStep`
when `n ≠ 0` and `LoopCycleStep` on the `n = 0` fiber). -/
theorem reflTransGen_extendedBasicMoveStep (k m n : ℤ)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    Relation.ReflTransGen ExtendedBasicMoveStep (standardWord ⟨k, m, n⟩) w := by
  by_cases hn0 : n = 0
  · subst hn0
    exact reflTransGen_extendedBasicMoveStep_n_zero k m hw heval
  · have hb := reflTransGen_basicMoveStep_of_n_ne_zero k m hn0 hw heval
    clear hw heval
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (Or.inl hstep)

end Papers.arxiv_2204_07383

end
