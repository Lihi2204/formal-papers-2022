/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10204.Appendix
public import Papers.arxiv_2204_10204.SquareBound

/-!
# Worked Square-Class, Injection, and Sharpness Examples

Formalizes the worked square-class examples, class-index disproof, local-to-global circuit
injection verification, and main-bound sharpness witness of Section 4 (`Injection from nonempty
squares to small circuits`) and Theorem 1 of S. Brlek and S. Li, *"On the
number of squares in a finite word"* (`arXiv:2204.10204v2`,
`Introduction.tex:43-46`,
`number-of-squares-2.tex:212-214` and `254-280`) under standard
Lean axioms.

## Main declarations

* Ternary word `r = abcabcabcabca` (`0 = a, 1 = b, 2 = c`):
  `Papers.arxiv_2204_10204.ex3Word`, `Papers.arxiv_2204_10204.ex3Word_def`,
  `Papers.arxiv_2204_10204.ex3Word_length`, `Papers.arxiv_2204_10204.ex3Word_erratum`,
  `Papers.arxiv_2204_10204.ex3Word_wordSquareClass`,
  `Papers.arxiv_2204_10204.ex3Word_lemma1_witness`.
* 22-letter binary word `w = baababaababbbabbabbbab` (`false = a`, `true = b`, reusing `ex4Word`
  from `Papers/arxiv_2204_10204/Appendix.lean`):
  `Papers.arxiv_2204_10204.ex4Word_squares`, `Papers.arxiv_2204_10204.ex4Word_squareClasses`,
  `Papers.arxiv_2204_10204.ex4Word_lemma2_witnesses`,
  `Papers.arxiv_2204_10204.ex4Word_injection_image`.
* Sharpness witness `aabb` (`[false, false, true, true]`):
  `Papers.arxiv_2204_10204.wordSquareCount_tight_witness`.

## Source correspondence

Corresponds to `Introduction.tex` and
`number-of-squares-2.tex`:
* Section 4 first example and higher-index local injection (`number-of-squares-2.tex:212-225`) —
  `ex3Word`, `ex3Word_erratum`, `ex3Word_wordSquareClass`, `ex3Word_lemma1_witness`.
* Section 4 second example and index-1 local-to-global injection
  (`number-of-squares-2.tex:227-280`) — `ex4Word_squares`, `ex4Word_squareClasses`,
  `ex4Word_lemma2_witnesses`, `ex4Word_injection_image`.
* Sharpness of Lemma 11 (`number-of-squares-2.tex:182-196`) and Theorem 1
  (`Introduction.tex:43-46`, `number-of-squares-2.tex:246-249`) —
  `wordSquareCount_tight_witness`.

## Formalization Notes

In `number-of-squares-2.tex:212-214`, for the 13-letter ternary word $r = abcabcabcabca$, the text
states that the index of $\mathrm{Class}(abc)$ is $4$. Under the definition
$\mathrm{Index}(v) = \max\{n \in \mathbb{N}^+ \mid \exists u \in [v],\, u^{2n} \in
\mathrm{Fac}(r)\}$ (`number-of-squares-2.tex:210`), $(abc)^4$ and $(bca)^4$ occur in $r$ while
any sixth power has length $18 > 13$, so $\mathrm{Index}(abc) = 2 \ne 4$ (with
$2 \cdot \mathrm{Index}(abc) = 4$); see `ex3Word_erratum` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Decidable Reflection Helpers for Concrete Words -/

section DecidableHelpers

private def isPrimitiveBool {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  !w.isEmpty && (List.range w.length).all fun d ↦ d == 0 || w.rotate d != w

private lemma isPrimitive_iff_isPrimitiveBool {α : Type*} [DecidableEq α] {w : List α} :
    w.IsPrimitive ↔ isPrimitiveBool w = true := by
  rw [isPrimitive_iff]
  simp only [isPrimitiveBool, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d hd0 hdl ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Or.inl rfl
    · exact Or.inr (h d hd0 hd)
  · exact fun hrot ↦ (h d hdl).elim (fun h0 ↦ by omega) (fun hne ↦ hne hrot)

private lemma isRotated_iff_exists_fin {α : Type*} {q p : List α} (hq : q ≠ []) :
    p ~r q ↔ ∃ d : Fin q.length, p = q.rotate d.1 :=
  ⟨fun hp ↦ by
    obtain ⟨d, hd⟩ := hp.symm
    exact ⟨⟨d % q.length, Nat.mod_lt d (length_pos_of_ne_nil hq)⟩, by rw [rotate_mod, hd]⟩,
    fun ⟨d, hp⟩ ↦ hp ▸ IsRotated.forall q d.1⟩

private def isRotatedBool {α : Type*} [DecidableEq α] (q s : List α) : Bool :=
  q.length == s.length && (List.range s.length).any fun d ↦ s.rotate d == q

private lemma isRotated_iff_isRotatedBool {α : Type*} [DecidableEq α] {q s : List α}
    (hs : s ≠ []) : q ~r s ↔ isRotatedBool q s = true := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hs).mp h
    simp only [isRotatedBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
    exact ⟨length_rotate s d.1, d.1, d.2, rfl⟩
  · intro h
    simp only [isRotatedBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      List.mem_range] at h
    obtain ⟨_, d, _, hrot⟩ := h
    exact hrot ▸ IsRotated.forall s d

private def squaresList {α : Type*} [DecidableEq α] (w : List α) : List (List α) :=
  (List.range (w.length / 2 + 1)).flatMap fun m ↦
    ((List.range (w.length + 1 - 2 * m)).map fun i ↦ (w.drop i).take (2 * m)).filter
      fun u ↦ u.take m ++ u.take m == u

private lemma mem_squaresList_iff_mem_wordSquares {α : Type*} [DecidableEq α]
    {w u : List α} : u ∈ squaresList w ↔ u ∈ wordSquares w := by
  simp only [squaresList, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    beq_iff_eq, mem_wordSquares, isSquareWord_iff]
  constructor
  · rintro ⟨m, _, ⟨i, _, rfl⟩, hsq⟩
    exact ⟨(take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix, ⟨_, hsq.symm⟩⟩
  · rintro ⟨huw, v, rfl⟩
    have hlen : (v ++ v).length ≤ w.length := huw.length_le
    have h2v : 2 * v.length ≤ w.length := by simpa [length_append, two_mul] using hlen
    obtain ⟨i, hi, hiv⟩ := mem_subwordSet_iff_exists_take_drop.mp
      ((mem_subwordSet (2 * v.length) w _).mpr ⟨huw, by simp [length_append, two_mul]⟩)
    exact ⟨v.length, by omega, ⟨i, hi, hiv⟩, by rw [take_left]⟩

private lemma wordSquares_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {T : List (List α)} (hnod : T.Nodup)
    (hmatch : ((squaresList w).all (· ∈ T) && T.all (· ∈ squaresList w)) = true) :
    wordSquares w = {u : List α | u ∈ T} ∧ wordSquareCount w = T.length := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmatch
  have hset : wordSquares w = {u : List α | u ∈ T} := by
    ext u
    rw [← mem_squaresList_iff_mem_wordSquares]
    exact ⟨hmatch.1 u, hmatch.2 u⟩
  have hcnt : wordSquareCount w = T.length := by
    have hcoe : wordSquares w = (T.toFinset : Set (List α)) := by rw [hset]; ext u; simp
    rw [wordSquareCount_def, hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]
  exact ⟨hset, hcnt⟩

private lemma wordClassIndex_eq_one_of {α : Type*} [DecidableEq α]
    {w v : List α} (hv : v.IsPrimitive)
    (h2 : (List.range v.length).any (fun d ↦ decide ((v.rotate d).wordPow 2 <:+: w)) = true)
    (hno4 : (List.range v.length).all
      (fun d ↦ !decide ((v.rotate d).wordPow 4 <:+: w)) = true) :
    (wordSquareClass w v).Nonempty ∧ wordClassIndex w v = 1 := by
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h2
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not] at hno4
  obtain ⟨d₀, _, h2w⟩ := h2
  have hne : (wordSquareClass w v).Nonempty :=
    ⟨(v.rotate d₀).wordPow 2, (mem_wordSquareClass_of_isPrimitive hv).mpr
      ⟨h2w, v.rotate d₀, IsRotated.forall v d₀, 1, le_rfl, rfl⟩⟩
  have hge : 1 ≤ wordClassIndex w v := one_le_wordClassIndex_of_nonempty hv hne
  have hle : wordClassIndex w v ≤ 1 := by
    by_contra hgt
    obtain ⟨u, huv, huw⟩ := exists_isRotated_wordPow_two_mul_wordClassIndex hv hne
    have h4w : u.wordPow 4 <:+: w :=
      (wordPow_isInfix_of_le u (by omega : 4 ≤ 2 * wordClassIndex w v)).trans huw
    obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hv.ne_nil).mp huv
    exact hno4 d.1 d.2 h4w
  exact ⟨hne, le_antisymm hle hge⟩

private def classSquaresList {α : Type*} [DecidableEq α] (w v : List α) : List (List α) :=
  ((List.range v.length).map fun d ↦ (v.rotate d).wordPow 2).filter fun y ↦ decide (y <:+: w)

private lemma wordSquareClass_eq_classSquaresList {α : Type*} [DecidableEq α]
    {w v : List α} (hv : v.IsPrimitive) (hidx : wordClassIndex w v = 1) :
    wordSquareClass w v = {x : List α | x ∈ classSquaresList w v} ∧
      (wordSquareClass w v).ncard = (classSquaresList w v).length := by
  have hset : wordSquareClass w v = {x : List α | x ∈ classSquaresList w v} := by
    ext x
    rw [mem_wordSquareClass_of_isPrimitive hv]
    simp only [Set.mem_ofPred_eq, classSquaresList, List.mem_filter, List.mem_map,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hxw, t, htv, n, hn, rfl⟩
      obtain rfl : n = 1 := le_antisymm (hidx ▸ le_wordClassIndex hv htv hxw) hn
      obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hv.ne_nil).mp htv
      exact ⟨⟨d.1, d.2, rfl⟩, hxw⟩
    · rintro ⟨⟨d, _, rfl⟩, hxw⟩
      exact ⟨hxw, v.rotate d, IsRotated.forall v d, 1, le_rfl, rfl⟩
  have hnod_map : ((List.range v.length).map fun d ↦ (v.rotate d).wordPow 2).Nodup := by
    have h1 : (((List.range v.length).map v.rotate).map fun u ↦ u.wordPow 2).Nodup := by
      refine hv.nodup_map_range_rotate.map_on fun u hu u' hu' heq ↦ ?_
      simp only [List.mem_map, List.mem_range] at hu hu'
      obtain ⟨d₁, _, rfl⟩ := hu
      obtain ⟨d₂, _, rfl⟩ := hu'
      exact ((hv.rotate d₁).eq_of_wordPow_eq_wordPow (hv.rotate d₂) (by omega)
        (by omega) heq).1
    have h2 : (List.range v.length).map (fun d ↦ (v.rotate d).wordPow 2) =
        ((List.range v.length).map v.rotate).map (fun u ↦ u.wordPow 2) := by
      rw [List.map_map]; rfl
    exact h2 ▸ h1
  have hnod : (classSquaresList w v).Nodup := hnod_map.filter _
  have hcoe : wordSquareClass w v = ((classSquaresList w v).toFinset : Set (List α)) := by
    rw [hset]; ext x; simp
  have hnc : (wordSquareClass w v).ncard = (classSquaresList w v).length := by
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]
  exact ⟨hset, hnc⟩

private lemma mem_wordSquareClass_of_isRotated_wordPow_two {α : Type*} [DecidableEq α]
    {w v x : List α} (hv : v.IsPrimitive) (hxw : x <:+: w)
    (hrot : (List.range v.length).any (fun d ↦ (v.rotate d).wordPow 2 == x) = true) :
    x ∈ wordSquareClass w v := by
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hrot
  obtain ⟨d, _, rfl⟩ := hrot
  exact (mem_wordSquareClass_of_isPrimitive hv).mpr
    ⟨hxw, v.rotate d, IsRotated.forall v d, 1, le_rfl, rfl⟩

end DecidableHelpers

/-! ### 2. Ternary Word `abcabcabcabca`, Class Index Disproof, and Higher-Index Witness -/

section TernaryHighIndexExample

/-- The 13-letter ternary word `abcabcabcabca`, encoded over `Fin 3` by `0 = a, 1 = b, 2 = c`. -/
def ex3Word : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]

/-- Unfolding characterization of `ex3Word`. -/
theorem ex3Word_def : ex3Word = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by rfl

/-- `ex3Word` has length `13`. -/
@[simp]
theorem ex3Word_length : ex3Word.length = 13 := by decide

/-- Length and class-index evaluation on `ex3Word = abcabcabcabca`: `ex3Word.length = 13` and
`wordClassIndex ex3Word [0, 1, 2] = 2`, disproving `wordClassIndex ex3Word [0, 1, 2] = 4`. -/
theorem ex3Word_erratum :
    ex3Word.length = 13 ∧
      wordClassIndex ex3Word [0, 1, 2] ≠ 4 ∧
      wordClassIndex ex3Word [0, 1, 2] = 2 := by
  let abc : List (Fin 3) := [0, 1, 2]
  have hprim : abc.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have h2_le : 2 ≤ wordClassIndex ex3Word abc :=
    le_wordClassIndex hprim (IsRotated.refl abc) (by decide : abc.wordPow (2 * 2) <:+: ex3Word)
  have hle_2 : wordClassIndex ex3Word abc ≤ 2 := by
    have hmul := two_mul_wordClassIndex_mul_length_le (w := ex3Word) hprim
    have hlen2 : abc.length = 3 := by decide
    rw [ex3Word_length, hlen2] at hmul
    omega
  have hidx : wordClassIndex ex3Word [0, 1, 2] = 2 := le_antisymm hle_2 h2_le
  exact ⟨ex3Word_length, by omega, hidx⟩

/-- Exact description of `wordSquareClass ex3Word [0, 1, 2]`: it consists of the `5` squares
`abc^2, bca^2, cab^2, abc^4, bca^4`, equals `wordSquareClass ex3Word bca` and
`wordSquareClass ex3Word cab` as sets, and satisfies `abc^(2 * Index) <:+: ex3Word` and
`bca^(2 * Index) <:+: ex3Word` while `¬ (cab^(2 * Index) <:+: ex3Word)` (`¬ (cab^4 <:+: ex3Word)`),
distinguishing the valid canonical representatives `abc` and `bca` from `cab`. -/
theorem ex3Word_wordSquareClass :
    let abc : List (Fin 3) := [0, 1, 2]
    let bca : List (Fin 3) := [1, 2, 0]
    let cab : List (Fin 3) := [2, 0, 1]
    wordSquareClass ex3Word abc =
      {abc.wordPow 2, bca.wordPow 2, cab.wordPow 2, abc.wordPow 4, bca.wordPow 4} ∧
    (wordSquareClass ex3Word abc).ncard = 5 ∧
    wordSquareClass ex3Word abc = wordSquareClass ex3Word bca ∧
    wordSquareClass ex3Word abc = wordSquareClass ex3Word cab ∧
    abc.wordPow (2 * wordClassIndex ex3Word abc) <:+: ex3Word ∧
    bca.wordPow (2 * wordClassIndex ex3Word abc) <:+: ex3Word ∧
    ¬ (cab.wordPow (2 * wordClassIndex ex3Word abc) <:+: ex3Word) ∧
    ¬ (cab.wordPow 4 <:+: ex3Word) := by
  intro abc bca cab
  have hprim : abc.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hidx : wordClassIndex ex3Word abc = 2 := ex3Word_erratum.2.2
  let T : List (List (Fin 3)) :=
    [abc.wordPow 2, bca.wordPow 2, cab.wordPow 2, abc.wordPow 4, bca.wordPow 4]
  have hcls : wordSquareClass ex3Word abc =
      {abc.wordPow 2, bca.wordPow 2, cab.wordPow 2, abc.wordPow 4, bca.wordPow 4} := by
    ext x
    rw [mem_wordSquareClass_of_isPrimitive hprim]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxw, t, htv, n, hn, rfl⟩
      have hn_le : n ≤ 2 := hidx ▸ le_wordClassIndex hprim htv hxw
      obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hprim.ne_nil).mp htv
      interval_cases n
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · fin_cases d
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exfalso; revert hxw; decide
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by decide, abc, IsRotated.refl _, 1, le_rfl, rfl⟩
      · exact ⟨by decide, bca, IsRotated.forall abc 1, 1, le_rfl, rfl⟩
      · exact ⟨by decide, cab, IsRotated.forall abc 2, 1, le_rfl, rfl⟩
      · exact ⟨by decide, abc, IsRotated.refl _, 2, by omega, rfl⟩
      · exact ⟨by decide, bca, IsRotated.forall abc 1, 2, by omega, rfl⟩
  have hcoe : wordSquareClass ex3Word abc = (T.toFinset : Set (List (Fin 3))) := by
    rw [hcls]; ext x; simp [T]
  have hnod : T.Nodup := by decide
  have hnc : (wordSquareClass ex3Word abc).ncard = 5 := by
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]; decide
  have hrot_b : abc ~r bca := (IsRotated.forall abc 1).symm
  have hrot_c : abc ~r cab := (IsRotated.forall abc 2).symm
  refine ⟨hcls, hnc, wordSquareClass_congr_isRotated ex3Word hrot_b,
    wordSquareClass_congr_isRotated ex3Word hrot_c, ?_, ?_, ?_, by decide⟩ <;>
    (rw [hidx]; decide)

/-- Joint higher-index witness on `(ex3Word, [0, 1, 2])`: `[0, 1, 2]` is a primitive factor of
`ex3Word` whose square class is nonempty with `wordClassIndex ex3Word [0, 1, 2] ≥ 2` and contains
`[0, 1, 2]^(2 * Index)`, all `6` canonical circuits `rauzySmallCircuit [0, 1, 2] (3 * j + i - 1)`
(`1 ≤ i ≤ 3`, `1 ≤ j ≤ 2`) are small circuits of `ex3Word`, and there exists an injective map
`f_abc` on `wordSquareClass ex3Word [0, 1, 2]` sending each `wordClassElem [0, 1, 2] i j` in the
class to `rauzySmallCircuit [0, 1, 2] (3 * j + i - 1)`. -/
theorem ex3Word_lemma1_witness :
    let abc : List (Fin 3) := [0, 1, 2]
    abc ∈ wordPrimitiveFactors ex3Word ∧
    (wordSquareClass ex3Word abc).Nonempty ∧
    2 ≤ wordClassIndex ex3Word abc ∧
    abc.wordPow (2 * wordClassIndex ex3Word abc) ∈ wordSquareClass ex3Word abc ∧
    (∀ i ∈ Set.Icc 1 3, ∀ j ∈ Set.Icc 1 2,
      IsRauzySmallCircuit ex3Word (3 * j + i - 1)
        (rauzySmallCircuit abc (3 * j + i - 1))) ∧
    ∃ f_abc : List (Fin 3) → Graph (List (Fin 3)) (List (Fin 3)),
      Set.MapsTo f_abc (wordSquareClass ex3Word abc)
        {rauzySmallCircuit abc (3 * j + i - 1) | (i ∈ Set.Icc 1 3) (j ∈ Set.Icc 1 2)} ∧
      Set.InjOn f_abc (wordSquareClass ex3Word abc) ∧
      (∀ i ∈ Set.Icc 1 3, ∀ j ∈ Set.Icc 1 2,
        wordClassElem abc i j ∈ wordSquareClass ex3Word abc →
          f_abc (wordClassElem abc i j) = rauzySmallCircuit abc (3 * j + i - 1)) := by
  intro abc
  have hprim : abc.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hv_fac : abc ∈ wordPrimitiveFactors ex3Word :=
    mem_wordPrimitiveFactors.mpr ⟨by decide, hprim⟩
  have hidx_eq : wordClassIndex ex3Word abc = 2 := ex3Word_erratum.2.2
  have hidx : 2 ≤ wordClassIndex ex3Word abc := by omega
  have hlen : abc.length = 3 := rfl
  have hpow : abc.wordPow (2 * wordClassIndex ex3Word abc) ∈ wordSquareClass ex3Word abc := by
    rw [hidx_eq, ex3Word_wordSquareClass.1]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hne : (wordSquareClass ex3Word abc).Nonempty := ⟨_, hpow⟩
  have hsc : ∀ i ∈ Set.Icc 1 3, ∀ j ∈ Set.Icc 1 2,
      IsRauzySmallCircuit ex3Word (3 * j + i - 1) (rauzySmallCircuit abc (3 * j + i - 1)) := by
    intro i hi j hj
    rw [Nat.mul_comm 3 j]
    exact smallCircuit_of_le_wordClassIndex hv_fac hidx hpow hi.1 hi.2 hj.1
      (by simpa [hidx_eq] using hj.2)
  obtain ⟨f_abc, hmaps, hinj, hform, _⟩ :=
    exists_injOn_wordSquareClass_of_two_le_wordClassIndex hv_fac hidx
  refine ⟨hv_fac, hne, hidx, hpow, hsc, f_abc, ?_, hinj, ?_⟩
  · refine hmaps.mono_right ?_
    rintro C ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, by simpa [hlen] using hi, j, by simpa [hidx_eq] using hj,
      by rw [hlen, Nat.mul_comm j 3]⟩
  · intro i hi j hj hx
    have hi' : i ∈ Set.Icc 1 abc.length := by rwa [hlen]
    have hj' : j ∈ Set.Icc 1 (wordClassIndex ex3Word abc) := by rwa [hidx_eq]
    simpa [hlen, Nat.mul_comm j 3] using hform i hi' j hj' hx

end TernaryHighIndexExample

/-! ### 3. Benchmark Word `baababaababbbabbabbbab`, Square Classes, and Injection Image -/

section BenchmarkSquareClasses

private def ex4NonemptySquaresList : List (List Bool) :=
  [[false, false], [true, true], [false, true, false, true], [true, false, true, false],
   [false, true, false, false, true, false], [true, true, false, true, true, false],
   [true, false, true, true, false, true], [false, true, true, false, true, true],
   [true, false, true, true, true, false, true, true],
   [true, true, false, true, true, true, false, true],
   [true, false, false, true, false, true, false, false, true, false],
   [false, false, true, false, true, false, false, true, false, true],
   [true, false, true, true, true, false, true, true, false, true, true, true, false, true]]

/-- Exact length (`22`), alphabet cardinality (`2`), 14-element square set (`false = a`,
`true = b`), and square count (`14 ≤ 22 - 2 + 1`) of `ex4Word = baababaababbbabbabbbab`. -/
theorem ex4Word_squares :
    ex4Word.length = 22 ∧
    (wordAlphabet ex4Word).ncard = 2 ∧
    wordSquares ex4Word =
      {[], [false, false], [true, true],
       [false, true, false, true], [true, false, true, false],
       [false, true, false, false, true, false], [true, true, false, true, true, false],
       [true, false, true, true, false, true], [false, true, true, false, true, true],
       [true, false, true, true, true, false, true, true],
       [true, true, false, true, true, true, false, true],
       [true, false, false, true, false, true, false, false, true, false],
       [false, false, true, false, true, false, false, true, false, true],
       [true, false, true, true, true, false, true, true, false, true, true, true, false,
        true]} ∧
    wordSquareCount ex4Word = 14 ∧
    wordSquareCount ex4Word ≤ ex4Word.length - (wordAlphabet ex4Word).ncard + 1 := by
  have hsq : wordSquares ex4Word = {u : List Bool | u ∈ [] :: ex4NonemptySquaresList} ∧
      wordSquareCount ex4Word = ([] :: ex4NonemptySquaresList).length := by
    rw [ex4Word_def]
    exact wordSquares_eq_of_list (by decide) (by decide)
  have halph : (wordAlphabet ex4Word).ncard = 2 := by
    rw [wordAlphabet_ncard_eq_card_toFinset, ex4Word_def]; decide
  refine ⟨ex4Word_length, halph, ?_, hsq.2.trans (by decide), wordSquareCount_le ex4Word⟩
  rw [hsq.1]
  ext u
  simp only [ex4NonemptySquaresList, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Partition of `wordNonemptySquares ex4Word` into the `8` pairwise disjoint nonempty square
classes generated by `![a, b, ab, aba, abb, babb, baaba, babbbab]` (`false = a`, `true = b`) of
exact sizes `![1, 1, 2, 1, 3, 2, 2, 1]`, each primitive and of `wordClassIndex` equal to `1`. -/
theorem ex4Word_squareClasses :
    let gens : Fin 8 → List Bool :=
      ![[false], [true], [false, true], [false, true, false], [false, true, true],
        [true, false, true, true], [true, false, false, true, false],
        [true, false, true, true, true, false, true]]
    wordNonemptySquares ex4Word = (⋃ i : Fin 8, wordSquareClass ex4Word (gens i)) ∧
    Set.Pairwise Set.univ
      (fun i j : Fin 8 ↦ _root_.Disjoint (wordSquareClass ex4Word (gens i))
        (wordSquareClass ex4Word (gens j))) ∧
    Set.Pairwise Set.univ
      (fun i j : Fin 8 ↦ wordSquareClass ex4Word (gens i) ≠
        wordSquareClass ex4Word (gens j)) ∧
    (fun i : Fin 8 ↦ (wordSquareClass ex4Word (gens i)).ncard) = ![1, 1, 2, 1, 3, 2, 2, 1] ∧
    (∀ i : Fin 8, (gens i).IsPrimitive ∧
      gens i ∈ wordPrimitiveFactors ex4Word ∧
      (wordSquareClass ex4Word (gens i)).Nonempty ∧
      wordClassIndex ex4Word (gens i) = 1) := by
  intro gens
  have hprim : ∀ i : Fin 8, (gens i).IsPrimitive := fun i ↦ by
    have hall : (List.ofFn gens).all isPrimitiveBool = true := by decide
    exact isPrimitive_iff_isPrimitiveBool.mpr
      (List.all_eq_true.mp hall (gens i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hne_idx : ∀ i : Fin 8,
      (wordSquareClass ex4Word (gens i)).Nonempty ∧ wordClassIndex ex4Word (gens i) = 1 :=
    fun i ↦ by
      have hall2 : (List.ofFn gens).all (fun v ↦
          (List.range v.length).any (fun d ↦ decide ((v.rotate d).wordPow 2 <:+: ex4Word))) =
          true := by rw [ex4Word_def]; decide
      have hall4 : (List.ofFn gens).all (fun v ↦
          (List.range v.length).all (fun d ↦ !decide ((v.rotate d).wordPow 4 <:+: ex4Word))) =
          true := by rw [ex4Word_def]; decide
      exact wordClassIndex_eq_one_of (hprim i)
        (List.all_eq_true.mp hall2 (gens i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
        (List.all_eq_true.mp hall4 (gens i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hpart : wordNonemptySquares ex4Word = ⋃ i : Fin 8, wordSquareClass ex4Word (gens i) := by
    have hsq : wordSquares ex4Word = {u : List Bool | u ∈ [] :: ex4NonemptySquaresList} := by
      rw [ex4Word_def]
      exact (wordSquares_eq_of_list (by decide) (by decide)).1
    have hne_set : wordNonemptySquares ex4Word = {u : List Bool | u ∈ ex4NonemptySquaresList} := by
      ext u
      rw [mem_wordNonemptySquares]
      have hmem : u ∈ wordSquares ex4Word ↔ u = [] ∨ u ∈ ex4NonemptySquaresList := by
        rw [hsq]; simp
      rw [mem_wordSquares] at hmem
      refine ⟨fun ⟨huw, husq, hune⟩ ↦ (hmem.mp ⟨huw, husq⟩).resolve_left hune, fun hu ↦ ?_⟩
      have hus : u <:+: ex4Word ∧ IsSquareWord u := hmem.mpr (Or.inr hu)
      have hune : u ≠ [] := fun hnil ↦ by
        have : [] ∈ ex4NonemptySquaresList := hnil ▸ hu
        revert this; decide
      exact ⟨hus.1, hus.2, hune⟩
    have hcover : ex4NonemptySquaresList.all (fun x ↦
        (List.finRange 8).any (fun i ↦
          decide (x <:+: ex4Word) &&
          (List.range (gens i).length).any fun d ↦ ((gens i).rotate d).wordPow 2 == x)) =
        true := by rw [ex4Word_def]; decide
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx⟩ ↦ mem_wordNonemptySquares_of_mem_wordSquareClass hx⟩
    rw [hne_set] at hx
    obtain ⟨i, _, hbi⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcover x hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    exact ⟨i, mem_wordSquareClass_of_isRotated_wordPow_two (hprim i) hbi.1 hbi.2⟩
  have hdisj : Set.Pairwise Set.univ (fun i j : Fin 8 ↦
      _root_.Disjoint (wordSquareClass ex4Word (gens i))
        (wordSquareClass ex4Word (gens j))) := by
    intro i _ j _ hij
    have hnot : (List.finRange 8).all (fun a ↦ (List.finRange 8).all fun b ↦
        !isRotatedBool (gens a) (gens b) || a == b) = true := by decide
    have hbool := List.all_eq_true.mp
      (List.all_eq_true.mp hnot i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hbool
    have hnr : ¬ (gens i ~r gens j) := fun hrot ↦ by
      have hb := (isRotated_iff_isRotatedBool (hprim j).ne_nil).mp hrot
      rcases hbool with hfalse | heq
      · simp [hb] at hfalse
      · exact hij heq
    exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      hnr (isRotated_of_mem_wordSquareClass_inter hxi hxj)
  have hne_cls : Set.Pairwise Set.univ (fun i j : Fin 8 ↦
      wordSquareClass ex4Word (gens i) ≠ wordSquareClass ex4Word (gens j)) :=
    fun i hi j hj hij heq ↦ by
      obtain ⟨x, hx⟩ := (hne_idx i).1
      exact (Set.disjoint_left.mp (hdisj hi hj hij)) hx (heq ▸ hx)
  have hcards :
      (fun i : Fin 8 ↦ (wordSquareClass ex4Word (gens i)).ncard) = ![1, 1, 2, 1, 3, 2, 2, 1] := by
    funext i
    rw [(wordSquareClass_eq_classSquaresList (hprim i) (hne_idx i).2).2, ex4Word_def]
    fin_cases i <;> decide
  exact ⟨hpart, hdisj, hne_cls, hcards, fun i ↦
    ⟨hprim i, mem_wordPrimitiveFactors_of_nonempty_wordSquareClass (hprim i) (hne_idx i).1,
      (hne_idx i).1, (hne_idx i).2⟩⟩

/-- Joint index-`1` small-circuit and class-bijection witnesses on `ex4Word`, covering class sizes
`1`, `2`, and `3` (`[false]`, `[false, true]`, `[false, true, true]`) and all `8` primitive class
generators across orders `|v| + k - 1`. -/
theorem ex4Word_lemma2_witnesses :
    let gens : Fin 8 → List Bool :=
      ![[false], [true], [false, true], [false, true, false], [false, true, true],
        [true, false, true, true], [true, false, false, true, false],
        [true, false, true, true, true, false, true]]
    [false] ∈ wordPrimitiveFactors ex4Word ∧ wordClassIndex ex4Word [false] = 1 ∧
      (wordSquareClass ex4Word [false]).ncard = 1 ∧
    [false, true] ∈ wordPrimitiveFactors ex4Word ∧
      wordClassIndex ex4Word [false, true] = 1 ∧
      (wordSquareClass ex4Word [false, true]).ncard = 2 ∧
    [false, true, true] ∈ wordPrimitiveFactors ex4Word ∧
      wordClassIndex ex4Word [false, true, true] = 1 ∧
      (wordSquareClass ex4Word [false, true, true]).ncard = 3 ∧
    (∀ i : Fin 8, ∀ k : ℕ, 1 ≤ k → k ≤ (wordSquareClass ex4Word (gens i)).ncard →
      IsRauzySmallCircuit ex4Word ((gens i).length + k - 1)
        (rauzySmallCircuit (gens i) ((gens i).length + k - 1))) ∧
    (∀ i : Fin 8, ∃ f_i : List Bool → Graph (List Bool) (List Bool),
      Set.BijOn f_i (wordSquareClass ex4Word (gens i))
        {rauzySmallCircuit (gens i) ((gens i).length + k - 1) |
          k ∈ Set.Icc 1 (wordSquareClass ex4Word (gens i)).ncard}) := by
  intro gens
  obtain ⟨_, _, _, hcards, hprops⟩ := ex4Word_squareClasses
  have h0 := hprops 0
  have h2 := hprops 2
  have h4 := hprops 4
  have hc0 : (wordSquareClass ex4Word [false]).ncard = 1 := by
    simpa [gens] using congrFun hcards 0
  have hc2 : (wordSquareClass ex4Word [false, true]).ncard = 2 := by
    simpa [gens] using congrFun hcards 2
  have hc4 : (wordSquareClass ex4Word [false, true, true]).ncard = 3 := by
    simpa [gens] using congrFun hcards 4
  refine ⟨h0.2.1, h0.2.2.2, hc0, h2.2.1, h2.2.2.2, hc2, h4.2.1, h4.2.2.2, hc4,
    fun i k hk1 hkt ↦ smallCircuit_of_wordClassIndex_eq_one (hprops i).2.1 (hprops i).2.2.2 hk1
      hkt,
    fun i ↦ ?_⟩
  obtain ⟨f_i, hbij, _⟩ :=
    exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one (hprops i).2.1 (hprops i).2.2.2
  exact ⟨f_i, hbij⟩

/-- Global class-by-class injection `f` on `wordNonemptySquares ex4Word` into
`rauzyTotalSmallCircuits ex4Word`: `f` restricts on each of the `8` square classes
`wordSquareClass ex4Word (gens i)` to a bijection onto
`{rauzySmallCircuit (gens i) (|gens i| + k - 1) | 1 ≤ k ≤ (wordSquareClass ex4Word (gens i)).ncard}`
and has exact 13-circuit image `{C(a,1), C(b,1), C(ab,2), C(ab,3), C(aba,3), C(abb,3), C(abb,4),
C(abb,5), C(babb,4), C(babb,5), C(baaba,5), C(baaba,6), C(babbbab,7)}`. -/
theorem ex4Word_injection_image :
    let gens : Fin 8 → List Bool :=
      ![[false], [true], [false, true], [false, true, false], [false, true, true],
        [true, false, true, true], [true, false, false, true, false],
        [true, false, true, true, true, false, true]]
    ∃ f : List Bool → Graph (List Bool) (List Bool),
      Set.MapsTo f (wordNonemptySquares ex4Word) (rauzyTotalSmallCircuits ex4Word) ∧
      Set.InjOn f (wordNonemptySquares ex4Word) ∧
      (∀ i : Fin 8, Set.BijOn f (wordSquareClass ex4Word (gens i))
        {rauzySmallCircuit (gens i) ((gens i).length + k - 1) |
          k ∈ Set.Icc 1 (wordSquareClass ex4Word (gens i)).ncard}) ∧
      f '' wordNonemptySquares ex4Word =
        {rauzySmallCircuit [false] 1, rauzySmallCircuit [true] 1,
         rauzySmallCircuit [false, true] 2, rauzySmallCircuit [false, true] 3,
         rauzySmallCircuit [false, true, false] 3,
         rauzySmallCircuit [false, true, true] 3, rauzySmallCircuit [false, true, true] 4,
         rauzySmallCircuit [false, true, true] 5,
         rauzySmallCircuit [true, false, true, true] 4,
         rauzySmallCircuit [true, false, true, true] 5,
         rauzySmallCircuit [true, false, false, true, false] 5,
         rauzySmallCircuit [true, false, false, true, false] 6,
         rauzySmallCircuit [true, false, true, true, true, false, true] 7} ∧
      (f '' wordNonemptySquares ex4Word).ncard = 13 := by
  classical
  intro gens
  obtain ⟨hpart, hdisj, hne_cls, hcards, hprops⟩ := ex4Word_squareClasses
  have hloc : ∀ i : Fin 8, ∃ f_i : List Bool → Graph (List Bool) (List Bool),
      Set.BijOn f_i (wordSquareClass ex4Word (gens i))
        {rauzySmallCircuit (gens i) ((gens i).length + k - 1) |
          k ∈ Set.Icc 1 (wordSquareClass ex4Word (gens i)).ncard} ∧
      ∀ x ∈ wordSquareClass ex4Word (gens i),
        ∃ k ∈ Set.Icc 1 (wordSquareClass ex4Word (gens i)).ncard,
          f_i x = rauzySmallCircuit (gens i) ((gens i).length + k - 1) ∧
          IsRauzySmallCircuit ex4Word ((gens i).length + k - 1) (f_i x) :=
    fun i ↦ exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one (hprops i).2.1 (hprops i).2.2.2
  choose f_loc hbij_loc hsc_loc using hloc
  have hex_idx : ∀ x ∈ wordNonemptySquares ex4Word, ∃ i : Fin 8,
      x ∈ wordSquareClass ex4Word (gens i) := fun x hx ↦ Set.mem_iUnion.mp (hpart ▸ hx)
  let idxOf : (x : List Bool) → x ∈ wordNonemptySquares ex4Word → Fin 8 :=
    fun x hx ↦ Classical.choose (hex_idx x hx)
  have hidxOf_mem : ∀ (x : List Bool) (hx : x ∈ wordNonemptySquares ex4Word),
      x ∈ wordSquareClass ex4Word (gens (idxOf x hx)) :=
    fun x hx ↦ Classical.choose_spec (hex_idx x hx)
  have hidxOf_eq : ∀ (x : List Bool) (hx : x ∈ wordNonemptySquares ex4Word) (i : Fin 8),
      x ∈ wordSquareClass ex4Word (gens i) → idxOf x hx = i := fun x hx i hxi ↦ by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj trivial trivial hne)) (hidxOf_mem x hx) hxi
  let f : List Bool → Graph (List Bool) (List Bool) := fun x ↦
    if hx : x ∈ wordNonemptySquares ex4Word then f_loc (idxOf x hx) x else ⊥
  have heq_on : ∀ i : Fin 8, Set.EqOn (f_loc i) f (wordSquareClass ex4Word (gens i)) :=
    fun i x hxi ↦ by
      have hx : x ∈ wordNonemptySquares ex4Word :=
        mem_wordNonemptySquares_of_mem_wordSquareClass hxi
      simp only [f, hx, ↓reduceDIte, hidxOf_eq x hx i hxi]
  have hbij : ∀ i : Fin 8, Set.BijOn f (wordSquareClass ex4Word (gens i))
      {rauzySmallCircuit (gens i) ((gens i).length + k - 1) |
        k ∈ Set.Icc 1 (wordSquareClass ex4Word (gens i)).ncard} :=
    fun i ↦ (hbij_loc i).congr (heq_on i)
  have hmaps : Set.MapsTo f (wordNonemptySquares ex4Word) (rauzyTotalSmallCircuits ex4Word) :=
    fun x hx ↦ by
      set i := idxOf x hx
      obtain ⟨k, _, _, hsc⟩ := hsc_loc i x (hidxOf_mem x hx)
      have hfx : f x = f_loc i x := by simp only [f, hx, ↓reduceDIte, i]
      exact mem_rauzyTotalSmallCircuits.mpr ⟨(gens i).length + k - 1, hfx ▸ hsc⟩
  have hinj : Set.InjOn f (wordNonemptySquares ex4Word) := fun x hx y hy hxy ↦ by
    set i := idxOf x hx
    set j := idxOf y hy
    have hxi : x ∈ wordSquareClass ex4Word (gens i) := hidxOf_mem x hx
    have hyj : y ∈ wordSquareClass ex4Word (gens j) := hidxOf_mem y hy
    obtain ⟨kx, hkx, hfx_eq, _⟩ := hsc_loc i x hxi
    obtain ⟨ky, hky, hfy_eq, _⟩ := hsc_loc j y hyj
    have hfx : f x = rauzySmallCircuit (gens i) ((gens i).length + kx - 1) :=
      (heq_on i hxi).symm.trans hfx_eq
    have hfy : f y = rauzySmallCircuit (gens j) ((gens j).length + ky - 1) :=
      (heq_on j hyj).symm.trans hfy_eq
    have hli : (gens i).length ≤ (gens i).length + kx - 1 := by have := hkx.1; omega
    have hlj : (gens j).length ≤ (gens j).length + ky - 1 := by have := hky.1; omega
    have hrot : gens i ~r gens j :=
      ((rauzySmallCircuit_eq_iff (hprops i).1 (hprops j).1 hli hlj).mp
        (hfx.symm.trans (hxy.trans hfy))).1
    have hij : i = j := by
      by_contra hne
      exact hne_cls trivial trivial hne (wordSquareClass_congr_isRotated ex4Word hrot)
    exact (hbij i).injOn hxi (hij ▸ hyj) hxy
  have hnc_ne : (wordNonemptySquares ex4Word).ncard = 13 := by
    have h1 := wordSquareCount_eq_wordNonemptySquares_ncard_add_one ex4Word
    have h2 := ex4Word_squares.2.2.2.1
    omega
  refine ⟨f, hmaps, hinj, hbij, ?_, hinj.ncard_image.trans hnc_ne⟩
  rw [hpart, Set.image_iUnion]
  have hcls_img : ∀ i : Fin 8, f '' wordSquareClass ex4Word (gens i) =
      {rauzySmallCircuit (gens i) ((gens i).length + k - 1) |
        k ∈ Set.Icc 1 (![1, 1, 2, 1, 3, 2, 2, 1] i)} := fun i ↦ by
    have hc : (wordSquareClass ex4Word (gens i)).ncard = ![1, 1, 2, 1, 3, 2, 2, 1] i :=
      congrFun hcards i
    simpa only [hc] using (hbij i).image_eq
  rw [iUnion_congr hcls_img]
  have hIcc1 : ∀ k : ℕ, k ∈ Set.Icc 1 1 ↔ k = 1 := fun k ↦ by simp
  have hIcc2 : ∀ k : ℕ, k ∈ Set.Icc 1 2 ↔ k = 1 ∨ k = 2 := fun k ↦ by rw [Set.mem_Icc]; omega
  have hIcc3 : ∀ k : ℕ, k ∈ Set.Icc 1 3 ↔ k = 1 ∨ k = 2 ∨ k = 3 := fun k ↦ by
    rw [Set.mem_Icc]; omega
  ext C
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, k, hk, rfl⟩
    fin_cases i
    · dsimp [gens] at hk ⊢; rw [hIcc1] at hk; subst hk; simp
    · dsimp [gens] at hk ⊢; rw [hIcc1] at hk; subst hk; simp
    · dsimp [gens] at hk ⊢; rw [hIcc2] at hk; rcases hk with rfl | rfl <;> simp
    · dsimp [gens] at hk ⊢; rw [hIcc1] at hk; subst hk; simp
    · dsimp [gens] at hk ⊢; rw [hIcc3] at hk; rcases hk with rfl | rfl | rfl <;> simp
    · dsimp [gens] at hk ⊢; rw [hIcc2] at hk; rcases hk with rfl | rfl <;> simp
    · dsimp [gens] at hk ⊢; rw [hIcc2] at hk; rcases hk with rfl | rfl <;> simp
    · dsimp [gens] at hk ⊢; rw [hIcc1] at hk; subst hk; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, 1, by simp, rfl⟩, ⟨1, 1, by simp, rfl⟩, ⟨2, 1, by simp, rfl⟩,
      ⟨2, 2, by simp, rfl⟩, ⟨3, 1, by simp, rfl⟩, ⟨4, 1, by simp, rfl⟩, ⟨4, 2, by simp, rfl⟩,
      ⟨4, 3, by simp, rfl⟩, ⟨5, 1, by simp, rfl⟩, ⟨5, 2, by simp, rfl⟩, ⟨6, 1, by simp, rfl⟩,
      ⟨6, 2, by simp, rfl⟩, ⟨7, 1, by simp, rfl⟩]

end BenchmarkSquareClasses

/-! ### 4. Sharpness Witness for the Small-Circuit and Square-Complexity Bounds -/

section SharpnessWitness

/-- Tightness witness on the 4-letter binary word `aabb` (`[false, false, true, true]`):
`w.length = 4`, `(wordAlphabet w).ncard = 2`, `(rauzyTotalSmallCircuits w).ncard = 2 = 4 - 2`,
`wordSquares w = {[], [false, false], [true, true]}`, and
`wordSquareCount w = 3 = w.length - (wordAlphabet w).ncard + 1`, establishing sharpness of both
`(rauzyTotalSmallCircuits w).ncard ≤ w.length - (wordAlphabet w).ncard` and
`wordSquareCount w ≤ w.length - (wordAlphabet w).ncard + 1` on a multi-letter word. -/
theorem wordSquareCount_tight_witness :
    let w : List Bool := [false, false, true, true]
    w.length = 4 ∧
    (wordAlphabet w).ncard = 2 ∧
    (rauzyTotalSmallCircuits w).ncard = 2 ∧
    (rauzyTotalSmallCircuits w).ncard = w.length - (wordAlphabet w).ncard ∧
    wordSquares w = {[], [false, false], [true, true]} ∧
    wordSquareCount w = 3 ∧
    wordSquareCount w = w.length - (wordAlphabet w).ncard + 1 := by
  intro w
  have hlen : w.length = 4 := rfl
  have halph : (wordAlphabet w).ncard = 2 := by
    rw [wordAlphabet_ncard_eq_card_toFinset]; decide
  have hsq := wordSquares_eq_of_list (w := w) (T := [[], [false, false], [true, true]])
    (by decide) (by decide)
  have hset : wordSquares w = {[], [false, false], [true, true]} := by
    rw [hsq.1]; ext u; simp
  have hcnt : wordSquareCount w = 3 := hsq.2
  have hne_cnt : (wordNonemptySquares w).ncard = 2 := by
    have := wordSquareCount_eq_wordNonemptySquares_ncard_add_one w
    omega
  have hsc_lo : 2 ≤ (rauzyTotalSmallCircuits w).ncard :=
    hne_cnt ▸ wordNonemptySquares_ncard_le_totalSmallCircuits w
  have hsc_hi : (rauzyTotalSmallCircuits w).ncard ≤ w.length - (wordAlphabet w).ncard :=
    rauzyTotalSmallCircuits_ncard_le w
  have hsc_eq : (rauzyTotalSmallCircuits w).ncard = 2 := by omega
  exact ⟨hlen, halph, hsc_eq, by omega, hset, hcnt, by omega⟩

end SharpnessWitness

end Papers.arxiv_2204_10204
