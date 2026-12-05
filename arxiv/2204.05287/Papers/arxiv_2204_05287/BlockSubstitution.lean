module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Papers.arxiv_2204_05287.GeneralPatternBound

/-!
# Block Substitutions and Length-2 Subword Calculation of $A_v(d)$ (`arxiv-2204.05287`)

Formalization of Section 7 of Bartosz Sobolewski, *On monochromatic arithmetic progressions in
binary words associated with pattern sequences* (`arXiv:2204.05287v2`) under standard Lean axioms.

## Source correspondence
-  (`true ∈ v`): `patternBlockAlphabet_eq_of_mem_true`,
  `patternBlockMorphism`, `patternBlockMorphism_fixedPoint`,
  `flattenBlocks_iterWord_patternBlockMorphism`, `patternBlockMorphism_wordBlock_bitNotBlock`.
-  (erratum at $v = 1, d = 6$, repair, filter, negation):
  `blockSubwordMaxProgLen`, `patternProgLen_eq_blockSubwordMaxProgLen_of_bound`,
  `patternProgLen_eq_blockSubwordMaxProgLen_of_filter`,
  `patternProgLen_eq_blockSubwordMaxProgLen_of_two_le_length`,
  `patternProgLen_singleton_true_eq_blockSubwordMaxProgLen`,
  `not_prop_progressions_in_subwords_singleton_true_six`,
  `mem_subwords_two_patternBlock_iff_bitNot`.
- $\mathrm{Sub}_2$ stabilization: `iterLengthTwoSubwords`, `iterLengthTwoSubwords_mono`,
  `oneSidedLanguageOfLength_two_fixedPoint_eq_of_succ_eq`, `exists_iterLengthTwoSubwords_succ_eq`.
-  ($v = 0^i, i \ge 1$) & failure remark:
  `patternBlock_replicate_false_zero_eq_one`, `patternBlock_replicate_false_zero_ne_two`,
  `patternBlockAlphabet_replicate_false`, `zeroPatternBlockMorphism`,
  `decodeZeroBlock_zeroPatternBlockMorphism_fixedPoint`,
  `zeroPatternBlockMorphism_wordBlock_some_bitNotZeroBlock`.

## Formalization Notes
In `arXiv:2204.05287v2`,  excludes only $d = 2^k - 1$ for
$v = 1$. At $v = [true], d = 6$, $6 \ne 2^k - 1$ and $s = 5$, yet every $\gamma_1^5(GH)$ has max
diff-$6$ progression length $\le 7 < 8 = A_1(6)$
(`not_prop_progressions_in_subwords_singleton_true_six`). The sharp condition holds for all
$|v| \ge 2, d \ge 1$ and for $v = [true]$ when $d / 2^{\nu_2(d)} \ne 2^m - 1$ for even $m \ge 2$. -/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Word-Occurrence Helpers and Block Substitution for Patterns Containing `1` -/

private lemma decide_mod_two_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = bne (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.add_mod, ha, hb]
private lemma decide_mod_two_of_add_eq {a b c d : ℕ} (h : a + c = b + d) :
    decide (a % 2 = 1) =
      bne (bne (decide (b % 2 = 1)) (decide (c % 2 = 1))) (decide (d % 2 = 1)) := by
  have hmod : (a + c) % 2 = (b + d) % 2 := congrArg (· % 2) h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> simp [Nat.add_mod, ha, hb, hc, hd] at hmod ⊢
private lemma decide_ite_mod_two (P : Prop) [Decidable P] :
    decide P = decide ((if P then 1 else 0) % 2 = 1) := by by_cases h : P <;> simp [h]
private lemma drop_append_add {α : Type*} (a b : List α) (j : ℕ) :
    (a ++ b).drop (a.length + j) = b.drop j := by simp [List.drop_append]
private lemma drop_append_left_eq {α : Type*} (a b : List α) : (a ++ b).drop a.length = b := by simp
private lemma infSlice_two {α : Type*} (w : ℕ → α) (n : ℕ) :
    InfiniteWord.infSlice w n 2 = [w n, w (n + 1)] := by
  rw [InfiniteWord.infSlice_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; simp
private lemma paddedBinWord_zero (k : ℕ) : paddedBinWord k 0 = List.replicate k false := by
  simpa using paddedBinWord_eq_replicate_append_binExpansion (k := k) (n := 0) (by positivity)
private lemma isSuffix_iff_drop_eq {α : Type*} {v u : List α} (hle : v.length ≤ u.length) :
    v <:+ u ↔ u.drop (u.length - v.length) = v := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨u.take (u.length - v.length), by
    have := List.take_append_drop (u.length - v.length) u; rwa [h] at this⟩⟩
  have ht_len : t.length = u.length - v.length := by
    have := congrArg List.length ht; simp at this; omega
  rw [← ht_len, ← ht, drop_append_left_eq]
private lemma isSuffix_snoc_iff {α : Type*} {v w : List α} (hv : v ≠ [])
    (hlen : v.length - 1 ≤ w.length) (b : α) :
    v <:+ w ++ [b] ↔ v = w.drop (w.length - (v.length - 1)) ++ [b] := by
  have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  rw [isSuffix_iff_drop_eq (by simp; omega), List.length_append, List.length_singleton,
    show w.length + 1 - v.length = w.length - (v.length - 1) by omega,
    List.drop_append_of_le_length (by omega), eq_comm]
private lemma wordOccurrenceCount_drop_prefix_eq {α : Type*} [DecidableEq α] {v a b : List α}
    (hno : ∀ p < a.length, ((a ++ b).drop p).take v.length ≠ v) :
    InfiniteWord.wordOccurrenceCount v (a ++ b) = InfiniteWord.wordOccurrenceCount v b := by
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, List.length_append, Finset.sum_range_add,
    Finset.sum_eq_zero fun p hp ↦ by simp [hno p (Finset.mem_range.mp hp)], zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [drop_append_add]; simp [Nat.add_assoc]
private lemma wordOccurrenceCount_snoc {α : Type*} [DecidableEq α] {v : List α} (hv : v ≠ [])
    (w : List α) (b : α) : InfiniteWord.wordOccurrenceCount v (w ++ [b]) =
      InfiniteWord.wordOccurrenceCount v w + if v <:+ w ++ [b] then 1 else 0 := by
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  by_cases hlen : w.length + 1 < v.length
  · have hns : ¬ v <:+ w ++ [b] := fun h ↦ by have := h.length_le; simp at this; omega
    simp [wordOccurrenceCount_eq_zero_of_lt (v := v) (w := w ++ [b]) (by simp; omega),
      wordOccurrenceCount_eq_zero_of_lt (v := v) (w := w) (by omega), hns]
  · let p := w.length + 1 - v.length
    rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
      Finset.card_filter, Finset.card_filter, List.length_append, List.length_singleton]
    have hsub : ∀ i ∈ Finset.range (w.length + 1),
        (if i + v.length ≤ w.length + 1 ∧ ((w ++ [b]).drop i).take v.length = v then 1 else 0) =
        (if i + v.length ≤ w.length ∧ (w.drop i).take v.length = v then 1 else 0) +
        (if i = p ∧ ((w ++ [b]).drop p).take v.length = v then 1 else 0) := fun i _ ↦ by
      rcases lt_trichotomy i p with hlt | rfl | hgt
      · have htake : ((w ++ [b]).drop i).take v.length = (w.drop i).take v.length := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        simp [show i + v.length ≤ w.length by omega, show i + v.length ≤ w.length + 1 by omega,
          hlt.ne, htake]
      · simp [show p + v.length ≤ w.length + 1 by omega, show ¬ p + v.length ≤ w.length by omega]
      · simp [show ¬ i + v.length ≤ w.length + 1 by omega,
          show ¬ i + v.length ≤ w.length by omega, hgt.ne']
    have hsum_p : (∑ i ∈ Finset.range (w.length + 1),
        if i = p ∧ ((w ++ [b]).drop p).take v.length = v then 1 else 0) =
        if v <:+ w ++ [b] then 1 else 0 := by
      rw [Finset.sum_eq_single p (fun _ _ h ↦ by simp [h])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      have htake : ((w ++ [b]).drop p).take v.length = (w ++ [b]).drop p :=
        List.take_of_length_le (by simp [p]; omega)
      refine if_congr ?_ rfl rfl
      rw [htake, show p = (w ++ [b]).length - v.length by simp [p],
        ← isSuffix_iff_drop_eq (by simp; omega)]; simp
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_range_succ, hsum_p]
    simp only [show ¬ w.length + v.length ≤ w.length by omega, false_and, ↓reduceIte, add_zero]
private lemma wordOccurrenceCount_append_replicate_ne_last {α : Type*} [DecidableEq α]
    {v : List α} (hv : v ≠ []) {c : α} (hc : v.getLast hv ≠ c) (r : ℕ) (t : List α) :
    InfiniteWord.wordOccurrenceCount v (t ++ List.replicate r c) =
      InfiniteWord.wordOccurrenceCount v t := by
  induction r with | zero => simp | succ r ih =>
    rw [List.replicate_succ', ← List.append_assoc, wordOccurrenceCount_snoc hv, ih]
    have hns : ¬ v <:+ (t ++ List.replicate r c) ++ [c] := fun ⟨_, hu⟩ ↦ by
      have hlast := congrArg (·.getLast?) hu
      rw [List.getLast?_append_of_ne_nil _ hv, List.getLast?_eq_getLast_of_ne_nil hv,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact hc hlast
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns, add_zero]
private lemma wordOccurrenceCount_replicate_ne_head_append {α : Type*} [DecidableEq α]
    {v : List α} (hv : v ≠ []) {c : α} (hc : v.head hv ≠ c) (r : ℕ) (t : List α) :
    InfiniteWord.wordOccurrenceCount v (List.replicate r c ++ t) =
      InfiniteWord.wordOccurrenceCount v t := by
  refine wordOccurrenceCount_drop_prefix_eq fun p hp heq ↦ ?_
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hget := congrArg (·[0]?) heq
  rw [List.getElem?_take_of_lt hv_pos, List.getElem?_drop, add_zero, List.getElem?_append_left hp,
    List.getElem?_replicate, List.getElem?_eq_getElem hv_pos] at hget
  simp only [show p < r by simpa using hp, ↓reduceIte, Option.some.injEq] at hget
  exact hc (by rw [List.head_eq_getElem_zero]; exact hget.symm)
private lemma getElem_leadingZeros_spec {v : List Bool} (hv : true ∈ v) :
    ∃ h : leadingZeros v < v.length, v[leadingZeros v]'h = true ∧
      ∀ q (hq : q < leadingZeros v), v[q]'(lt_trans hq h) = false := by
  set i := leadingZeros v; set j := trailingZeros v
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp hv
  change v = List.replicate i false ++ u ++ List.replicate j false at hv_eq
  have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
  have hv_len : i < v.length := by have := congrArg List.length hv_eq; simp at this; omega
  refine ⟨hv_len, ?_, fun q hq ↦ ?_⟩
  · have h2 : v[i]? = some true := by
      rw [hv_eq, List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
        Nat.sub_self, List.getElem?_append_left hu_pos]
      cases u with | nil => simp at hu_head | cons b bs => simpa using hu_head
    exact Option.some.inj (by rwa [List.getElem?_eq_getElem hv_len] at h2)
  · have h2 : v[q]? = some false := by
      rw [hv_eq, List.append_assoc, List.getElem?_append_left (by simp [hq]),
        List.getElem?_replicate]; simp [hq]
    exact Option.some.inj (by rwa [List.getElem?_eq_getElem (lt_trans hq hv_len)] at h2)
private lemma wordOccurrenceCount_replicate_false_ge {v : List Bool} (hv : true ∈ v) {r : ℕ}
    (hr : leadingZeros v ≤ r) (t : List Bool) :
    InfiniteWord.wordOccurrenceCount v (List.replicate r false ++ t) =
      InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ t) := by
  set i := leadingZeros v; obtain ⟨hv_len, hv_i, _⟩ := getElem_leadingZeros_spec hv
  have hr_eq : List.replicate r false ++ t =
      List.replicate (r - i) false ++ (List.replicate i false ++ t) := by
    rw [← List.append_assoc, ← List.replicate_add, show r - i + i = r by omega]
  rw [hr_eq]; refine wordOccurrenceCount_drop_prefix_eq fun p hp heq ↦ ?_
  have hp_lt : p < r - i := by simpa using hp
  have hget := congrArg (·[i]?) heq
  rw [List.getElem?_take_of_lt hv_len, List.getElem?_drop, ← hr_eq,
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
    List.getElem?_eq_getElem hv_len, hv_i] at hget; simp at hget
private lemma wordOccurrenceCount_paddedBinWord_append {v : List Bool} (hv : true ∈ v)
    {l j : ℕ} (hl : l < 2 ^ (v.length - 1)) (hj : j < 2 ^ (v.length - 1)) :
    InfiniteWord.wordOccurrenceCount v
        (paddedBinWord (v.length - 1) l ++ paddedBinWord (v.length - 1) j) +
      patternCount v l = patternCount v (2 ^ (v.length - 1) * l + j) := by
  set k := v.length - 1; set i := leadingZeros v
  have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hv
  obtain ⟨hv_len, _, hv_lt_false⟩ := getElem_leadingZeros_spec hv
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [patternCount_zero hv_ne, add_zero, mul_zero, zero_add, paddedBinWord_zero,
      paddedBinWord_eq_replicate_append_binExpansion hj, ← List.append_assoc, ← List.replicate_add,
      patternCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    exact wordOccurrenceCount_replicate_false_ge hv (by omega) (binExpansion j)
  · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
    have hl_len : binLength l ≤ k := by
      have := congrArg List.length (paddedBinWord_eq_replicate_append_binExpansion hl)
      simp at this; omega
    rw [paddedBinWord_eq_replicate_append_binExpansion hl, length_binExpansion,
      patternCount_def, patternCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      ite_eq_left_iff.mpr fun h ↦ absurd hv h, binExpansion_two_pow_mul_add hl_pos hj,
      List.append_assoc]
    by_cases hpad : i ≤ k - binLength l
    · rw [wordOccurrenceCount_eq_zero_of_lt (w := List.replicate i false ++ binExpansion l)
        (by simp; omega), add_zero]
      exact wordOccurrenceCount_replicate_false_ge hv hpad _
    · push Not at hpad; have hhead_true := head?_binExpansion_of_pos hl_pos
      have hbl_pos : 0 < (binExpansion l).length := by
        rw [length_binExpansion]; exact binLength_pos_iff.mpr hl_pos
      have hno : ∀ (r : ℕ) (w : List Bool) (p : ℕ), r ≤ i → p < r → 0 < p ∨ r < i →
          ((List.replicate r false ++ (binExpansion l ++ w)).drop p).take v.length ≠ v := by
        intro r w p hri hpr _ heq; have hget := congrArg (·[r - p]?) heq
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show p + (r - p) = r by omega, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self, List.getElem?_append_left hbl_pos,
          List.getElem?_eq_getElem (l := v) (by omega), hv_lt_false (r - p) (by omega)] at hget
        cases hbl : binExpansion l with
        | nil => simp [hbl] at hhead_true
        | cons b _ =>
          simp only [hbl, List.head?_cons, List.getElem?_cons_zero, Option.some.injEq]
            at hhead_true hget
          rw [hhead_true] at hget; exact Bool.noConfusion hget
      have hsplit_i : ∀ (w : List Bool),
          InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ (binExpansion l ++ w)) =
            (if (List.replicate i false ++ binExpansion l).take v.length = v then 1 else 0) +
              InfiniteWord.wordOccurrenceCount v (binExpansion l ++ w) := fun w ↦ by
        rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
          Finset.card_filter, Finset.card_filter, List.length_append, List.length_replicate,
          Finset.sum_range_add]; congr 1
        · rw [Finset.sum_eq_single 0
            (fun p hp hp0 ↦ by
              simp [hno i w p le_rfl (Finset.mem_range.mp hp) (Or.inl (Nat.pos_of_ne_zero hp0))])
            (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
          rw [← List.append_assoc, List.drop_zero,
            List.take_append_of_le_length (by simp; omega)]
          simp [show v.length ≤ i + (binLength l + w.length) by omega]
        · exact Finset.sum_congr rfl fun p _ ↦ by
            have := drop_append_add (List.replicate i false) (binExpansion l ++ w) p
            simp [List.length_replicate] at this; simp [this, Nat.add_assoc]
      have hl_val := hsplit_i []
      rw [List.append_nil, wordOccurrenceCount_eq_zero_of_lt (w := binExpansion l)
        (by rw [length_binExpansion]; omega), add_zero] at hl_val
      rw [wordOccurrenceCount_drop_prefix_eq (fun p hp ↦
        hno (k - binLength l) (paddedBinWord k j) p (by omega) (by simpa using hp) (Or.inr hpad)),
        hsplit_i (paddedBinWord k j), hl_val, add_comm]
private lemma patternCount_block_congruence {v : List Bool} (hv : true ∈ v) {m l j : ℕ}
    (hl : l < 2 ^ (v.length - 1)) (hj : j < 2 ^ (v.length - 1)) :
    patternCount v (2 ^ (v.length - 1) * (2 ^ (v.length - 1) * m + l) + j) + patternCount v l =
      patternCount v (2 ^ (v.length - 1) * m + l) +
        patternCount v (2 ^ (v.length - 1) * l + j) := by
  set k := v.length - 1; rcases eq_or_ne k 0 with hk0 | hk0
  · rw [show l = 0 by rw [hk0, pow_zero] at hl; omega,
      show j = 0 by rw [hk0, pow_zero] at hj; omega]; simp [hk0]
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [add_comm]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hml_pos : 0 < 2 ^ k * m + l := Nat.add_pos_left (Nat.mul_pos (by positivity) hm_pos) l
      have hsplit : patternCount v (2 ^ k * (2 ^ k * m + l) + j) =
          patternCount v (2 ^ k * m + l) + InfiniteWord.wordOccurrenceCount v
            (paddedBinWord k l ++ paddedBinWord k j) := by
        simp only [patternCount_def, hv, ↓reduceIte, binExpansion_two_pow_mul_add hml_pos hj,
          binExpansion_two_pow_mul_add hm_pos hl]
        simpa [List.append_assoc] using wordOccurrenceCount_append_mid_of_length_eq (v := v)
          (z := paddedBinWord k l) (by omega) (by simp [k])
          (List.replicate (leadingZeros v) false ++ binExpansion m) (paddedBinWord k j)
      have hpad := wordOccurrenceCount_paddedBinWord_append hv hl hj
      change InfiniteWord.wordOccurrenceCount v (paddedBinWord k l ++ paddedBinWord k j) +
        patternCount v l = patternCount v (2 ^ k * l + j) at hpad
      change patternCount v (2 ^ k * (2 ^ k * m + l) + j) + patternCount v l =
        patternCount v (2 ^ k * m + l) + patternCount v (2 ^ k * l + j); omega
private lemma exists_patternWord_ne_mod_two_pow {v : List Bool} (hv : true ∈ v) {l : ℕ}
    (hl : l < 2 ^ (v.length - 1)) :
    ∃ n : ℕ, n % 2 ^ (v.length - 1) = l ∧ patternWord v n = !patternWord v l := by
  set k := v.length - 1; have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hv
  rcases eq_or_ne k 0 with hk0 | hk0
  · rcases v with _ | ⟨b, _ | ⟨c, cs⟩⟩
    · exact absurd rfl hv_ne
    · have hb : b = true := by simpa using hv
      subst hb; rw [show l = 0 by rw [hk0, pow_zero] at hl; omega]
      exact ⟨1, by simp [k], by simp [thueMorse_one]⟩
    · simp [k] at hk0
  · have hv2 : 2 ≤ v.length := by omega
    set i := leadingZeros v; set j₀ := trailingZeros v
    obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp hv
    obtain ⟨hv_len_i, _, _⟩ := getElem_leadingZeros_spec hv
    set z := List.replicate k (!(v.getLast hv_ne))
    have hz_len : z.length = k := List.length_replicate
    have hno_end : ∀ t, InfiniteWord.wordOccurrenceCount v (t ++ z) =
        InfiniteWord.wordOccurrenceCount v t :=
      wordOccurrenceCount_append_replicate_ne_last hv_ne
        (by generalize v.getLast hv_ne = x; cases x <;> decide) k
    have hu_ne : u ≠ [] := by cases u with | nil => simp at hu_head | cons _ _ => simp
    set u' := u ++ List.replicate j₀ false; have hu'_ne : u' ≠ [] := by simp [u', hu_ne]
    have hu'_head : u'.head? = some true := by
      rw [List.head?_append_of_ne_nil _ hu_ne]; exact hu_head
    have hv_u' : List.replicate i false ++ u' = v := by rw [hv_eq, List.append_assoc]
    have hpair : ∃ p₂ : List Bool, p₂.head? = some true ∧
        InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ p₂ ++ z) % 2 = 0 := by
      have hhd_cat : ∀ s, (u' ++ z ++ s).head? = some true := fun s ↦ by
        rw [List.append_assoc, List.head?_append_of_ne_nil _ hu'_ne]; exact hu'_head
      have htwo : ∀ s, InfiniteWord.wordOccurrenceCount v (z ++ s ++ z) = 1 →
          InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ (u' ++ z ++ s) ++ z) % 2
            = 0 := fun s hs ↦ by
        rw [show List.replicate i false ++ (u' ++ z ++ s) ++ z = v ++ z ++ (s ++ z) by
            rw [← hv_u']; simp [List.append_assoc],
          wordOccurrenceCount_append_mid_of_length_eq hv2 hz_len, hno_end,
          wordOccurrenceCount_self hv_ne, ← List.append_assoc, hs]
      cases hb : v.getLast hv_ne
      · have hz_eq : z = List.replicate k true := by simp [z, hb]
        cases hv0 : v.head hv_ne
        · exact ⟨u' ++ z ++ v, hhd_cat v, htwo v <| by
            rw [List.append_assoc, hz_eq,
              wordOccurrenceCount_replicate_ne_head_append hv_ne (by simp [hv0]),
              ← hz_eq, hno_end, wordOccurrenceCount_self hv_ne]⟩
        · have hi0 : i = 0 := by
            rw [leadingZeros_eq_zero_iff, List.head?_eq_some_head hv_ne, hv0]; decide
          refine ⟨[true], rfl, by rw [show InfiniteWord.wordOccurrenceCount v
              (List.replicate i false ++ [true] ++ z) = 0 by
            rw [hi0, List.replicate_zero, List.nil_append, hz_eq,
              InfiniteWord.wordOccurrenceCount_def, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro p _ ⟨_, heq⟩
            have hmem : false ∈ [true] ++ List.replicate k true :=
              List.mem_of_mem_drop (List.mem_of_mem_take (heq.symm ▸ hb ▸ List.getLast_mem hv_ne))
            simp at hmem]⟩
      · have hz_eq : z = List.replicate k false := by simp [z, hb]
        exact ⟨u' ++ z ++ u', hhd_cat u', htwo u' <| by
          rw [List.append_assoc, hz_eq, wordOccurrenceCount_replicate_false_ge hv (by omega),
            ← List.append_assoc, hv_u', ← hz_eq, hno_end, wordOccurrenceCount_self hv_ne]⟩
    obtain ⟨p₂, hp₂, hp₂_even⟩ := hpair
    let nOf : List Bool → ℕ := fun p ↦ binWordVal (p ++ z ++ paddedBinWord k l)
    have hspec : ∀ p : List Bool, p.head? = some true →
        nOf p % 2 ^ k = l ∧ patternCount v (nOf p) =
          InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ p ++ z) +
            InfiniteWord.wordOccurrenceCount v (z ++ paddedBinWord k l) := fun p hp ↦ by
      have hp_ne : p ≠ [] := by cases p <;> simp at hp ⊢
      refine ⟨by simp only [nOf, binWordVal_append, length_paddedBinWord, binWordVal_paddedBinWord,
          Nat.mod_eq_of_lt hl, Nat.mul_add_mod], ?_⟩
      rw [patternCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
        binExpansion_binWordVal_of_head_true (by
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hp_ne]; exact hp)]
      simpa [List.append_assoc] using wordOccurrenceCount_append_mid_of_length_eq (v := v)
        hv2 hz_len (List.replicate i false ++ p) (paddedBinWord k l)
    obtain ⟨hmod₁, hcnt₁⟩ := hspec u' hu'_head; obtain ⟨hmod₂, hcnt₂⟩ := hspec p₂ hp₂
    have hne : patternWord v (nOf u') ≠ patternWord v (nOf p₂) := by
      rw [patternWord_def, patternWord_def, hcnt₁, hcnt₂, decide_mod_two_add, decide_mod_two_add,
        hno_end, hv_u', wordOccurrenceCount_self hv_ne, hp₂_even]
      cases decide (InfiniteWord.wordOccurrenceCount v (z ++ paddedBinWord k l) % 2 = 1) <;> decide
    by_cases h1 : patternWord v (nOf u') = !patternWord v l
    · exact ⟨nOf u', hmod₁, h1⟩
    · refine ⟨nOf p₂, hmod₂, ?_⟩
      cases hu1 : patternWord v (nOf u') <;> cases hp2 : patternWord v (nOf p₂) <;>
        cases hl1 : patternWord v l <;> simp [hu1, hp2, hl1] at hne h1 ⊢

/-- The $n$-th block $G_v(n)$ packaged as an element of `patternBlockAlphabet v`. -/
def patternBlockElem (v : List Bool) (n : ℕ) : patternBlockAlphabet v :=
  ⟨patternBlock v n, mem_patternBlockAlphabet_iff.mpr ⟨n, rfl⟩⟩
theorem patternBlockElem_def (v n) :
    patternBlockElem v n = ⟨patternBlock v n, mem_patternBlockAlphabet_iff.mpr ⟨n, rfl⟩⟩ := by rfl
@[simp, grind =] theorem val_patternBlockElem (v n) :
    (patternBlockElem v n).1 = patternBlock v n := by rfl
/-- The initial block $G_v(0)$ as an element of `patternBlockAlphabet v`. -/
def patternBlockZero (v : List Bool) : patternBlockAlphabet v := patternBlockElem v 0
theorem patternBlockZero_def (v) : patternBlockZero v = patternBlockElem v 0 := by rfl
@[simp, grind =] theorem val_patternBlockZero (v) :
    (patternBlockZero v).1 = patternBlock v 0 := by rfl
/-- Flatten a list of blocks in `patternBlockAlphabet v` into a binary word `List Bool`. -/
def flattenBlocks {v : List Bool} (w : List (patternBlockAlphabet v)) : List Bool :=
  (w.map Subtype.val).flatten
theorem flattenBlocks_def {v} (w : List (patternBlockAlphabet v)) :
    flattenBlocks w = (w.map Subtype.val).flatten := by rfl
@[simp, grind =] theorem flattenBlocks_nil {v} :
    flattenBlocks ([] : List (patternBlockAlphabet v)) = [] := by rfl
@[simp, grind =] theorem flattenBlocks_cons {v} (G : patternBlockAlphabet v)
    (w : List (patternBlockAlphabet v)) : flattenBlocks (G :: w) = G.1 ++ flattenBlocks w := by rfl
@[simp, grind =] theorem flattenBlocks_append {v} (u w : List (patternBlockAlphabet v)) :
    flattenBlocks (u ++ w) = flattenBlocks u ++ flattenBlocks w := by simp [flattenBlocks]
@[simp, grind =] theorem length_flattenBlocks {v} (w : List (patternBlockAlphabet v)) :
    (flattenBlocks w).length = w.length * 2 ^ (v.length - 1) := by
  induction w with
  | nil => simp
  | cons G w ih =>
    obtain ⟨n, hn⟩ := mem_patternBlockAlphabet_iff.mp G.2
    simp only [flattenBlocks_cons, List.length_append, ih, List.length_cons, ← hn,
      length_patternBlock]; ring
private lemma patternBlock_eq_or_bitNot_of_mod {v : List Bool} (hv : true ∈ v) {n l : ℕ}
    (hmod : n % 2 ^ (v.length - 1) = l) :
    patternBlock v n = if patternWord v n = patternWord v l then patternBlock v l
      else bitNotWord (patternBlock v l) := by
  set k := v.length - 1; have hl : l < 2 ^ k := hmod ▸ Nat.mod_lt n (by positivity)
  have hn_eq : n = 2 ^ k * (n / 2 ^ k) + l := by have := Nat.div_add_mod n (2 ^ k); omega
  refine List.ext_getElem (by split_ifs <;> simp) fun j hj _ ↦ ?_
  have hj' : j < 2 ^ k := by simpa [k] using hj
  have hcong := patternCount_block_congruence hv hl hj' (m := n / 2 ^ k); rw [← hn_eq] at hcong
  split_ifs with hpar <;>
    simp only [getElem_bitNotWord, getElem_patternBlock, patternWord_def] at hpar ⊢ <;>
    rw [decide_mod_two_of_add_eq hcong]
  · rw [hpar]; cases decide (patternCount v l % 2 = 1) <;>
      cases decide (patternCount v (2 ^ k * l + j) % 2 = 1) <;> rfl
  · cases h1 : decide (patternCount v n % 2 = 1) <;>
      cases h2 : decide (patternCount v l % 2 = 1) <;>
      cases decide (patternCount v (2 ^ k * l + j) % 2 = 1) <;>
      first | rfl | exact absurd (h1.trans h2.symm) hpar
/-- For any binary pattern `v` containing `true`, the block alphabet $\Sigma_v$ consists precisely
of $G_v(l)$ and $\overline{G_v(l)}$ for $0 \le l < 2^{|v| - 1}$. -/
theorem patternBlockAlphabet_eq_of_mem_true {v : List Bool} (hv : true ∈ v) :
    patternBlockAlphabet v = {G | ∃ l < 2 ^ (v.length - 1),
      G = patternBlock v l ∨ G = bitNotWord (patternBlock v l)} := by
  ext G; simp only [mem_patternBlockAlphabet_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨n, rfl⟩; refine ⟨n % 2 ^ (v.length - 1), Nat.mod_lt n (by positivity), ?_⟩
    have h := patternBlock_eq_or_bitNot_of_mod hv rfl (n := n)
    split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
  · rintro ⟨l, hl, rfl | rfl⟩
    · exact ⟨l, rfl⟩
    · obtain ⟨n, hmod, hne⟩ := exists_patternWord_ne_mod_two_pow hv hl
      have hneq : patternWord v n ≠ patternWord v l := by rw [hne]; cases patternWord v l <;> decide
      exact ⟨n, by simpa [hneq] using patternBlock_eq_or_bitNot_of_mod hv hmod⟩
/-- When `true ∈ v`, the block alphabet $\Sigma_v$ is closed under bitwise negation. -/
theorem bitNotWord_mem_patternBlockAlphabet_of_mem_true {v : List Bool} (hv : true ∈ v)
    {G : List Bool} (hG : G ∈ patternBlockAlphabet v) :
    bitNotWord G ∈ patternBlockAlphabet v := by
  rw [patternBlockAlphabet_eq_of_mem_true hv] at hG ⊢
  rcases hG with ⟨l, hl, rfl | rfl⟩
  · exact ⟨l, hl, Or.inr rfl⟩
  · exact ⟨l, hl, Or.inl (bitNotWord_bitNotWord _)⟩
/-- Bitwise negation on the block alphabet `patternBlockAlphabet v` when `true ∈ v`. -/
def bitNotBlock {v : List Bool} (hv : true ∈ v) (G : patternBlockAlphabet v) :
    patternBlockAlphabet v :=
  ⟨bitNotWord G.1, bitNotWord_mem_patternBlockAlphabet_of_mem_true hv G.2⟩
theorem bitNotBlock_def {v} (hv : true ∈ v) (G : patternBlockAlphabet v) : bitNotBlock hv G =
    ⟨bitNotWord G.1, bitNotWord_mem_patternBlockAlphabet_of_mem_true hv G.2⟩ := by rfl
@[simp, grind =] theorem val_bitNotBlock {v} (hv : true ∈ v) (G : patternBlockAlphabet v) :
    (bitNotBlock hv G).1 = bitNotWord G.1 := by rfl
@[simp, grind =] theorem bitNotBlock_bitNotBlock {v} (hv : true ∈ v) (G : patternBlockAlphabet v) :
    bitNotBlock hv (bitNotBlock hv G) = G := Subtype.ext (bitNotWord_bitNotWord G.1)
@[simp, grind =] theorem flattenBlocks_map_bitNotBlock {v} (hv : true ∈ v)
    (w : List (patternBlockAlphabet v)) :
    flattenBlocks (w.map (bitNotBlock hv)) = bitNotWord (flattenBlocks w) := by
  induction w with | nil => simp | cons G w ih => simp [ih]
private lemma binExpansion_two_mul_add_toNat {m : ℕ} (hm : 0 < m) (b : Bool) :
    binExpansion (2 * m + b.toNat) = binExpansion m ++ [b] := by
  cases b with | false => simpa using binExpansion_two_mul_of_pos hm | true => simp
private lemma patternCount_two_mul_add_of_mem_true {v : List Bool} (hv : true ∈ v) (n : ℕ)
    {j : ℕ} (hj : j < 2 ^ (v.length - 1)) (b : Bool) :
    patternCount v (2 * (2 ^ (v.length - 1) * n + j) + b.toNat) =
      patternCount v (2 ^ (v.length - 1) * n + j) +
        if v = paddedBinWord (v.length - 1) j ++ [b] then 1 else 0 := by
  set k := v.length - 1; set i := leadingZeros v; set m := 2 ^ k * n + j
  have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hv
  obtain ⟨hv_len_i, hv_i, _⟩ := getElem_leadingZeros_spec hv
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hj0 : j = 0 := by omega
    subst hj0; rw [hm0, mul_zero, zero_add, patternCount_zero hv_ne, zero_add, paddedBinWord_zero]
    cases b with
    | false =>
      have hne : v ≠ List.replicate k false ++ [false] := fun h ↦ by rw [h] at hv; simp at hv
      simp [patternCount_zero hv_ne, hne]
    | true =>
      simp only [Bool.toNat_true, patternCount_def, hv, ↓reduceIte, binExpansion_one]
      change InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ [true]) = _
      by_cases hveq : v = List.replicate k false ++ [true]
      · have hik : i = k := by
          change leadingZeros v = k; rw [hveq]; clear hveq
          induction k with | zero => simp | succ k ih =>
            rw [List.replicate_succ, List.cons_append, leadingZeros_cons_false, ih]
        simp only [hveq, ↓reduceIte]; rw [hik, ← hveq, wordOccurrenceCount_self hv_ne]
      · simp only [hveq, ↓reduceIte]; by_cases hik : i = k
        · rw [InfiniteWord.wordOccurrenceCount_def, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro p _ ⟨hle, htake⟩; have hp0' : p = 0 := by simp [hik] at hle; omega
          subst hp0'; rw [List.drop_zero, List.take_of_length_le (by simp [hik]; omega), hik]
            at htake; exact hveq htake.symm
        · exact wordOccurrenceCount_eq_zero_of_lt (by simp; omega)
  · rw [patternCount_def, patternCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      binExpansion_two_mul_add_toNat (Nat.pos_of_ne_zero hm0) b, ← List.append_assoc,
      wordOccurrenceCount_snoc hv_ne]; congr 1; refine if_congr ?_ rfl rfl
    set w := List.replicate i false ++ binExpansion m
    by_cases hlen : k ≤ w.length
    · rw [isSuffix_snoc_iff hv_ne hlen]
      have hw_tail : w.drop (w.length - k) = paddedBinWord k j := by
        rcases eq_or_ne n 0 with rfl | hn0
        · have hmj : m = j := by simp [m]
          have hpad := paddedBinWord_eq_replicate_append_binExpansion hj
          have hj_len : binLength j ≤ k := by have := congrArg List.length hpad; simp at this; omega
          have hw_eq : w = List.replicate (i - (k - binLength j)) false ++ paddedBinWord k j := by
            rw [hpad, length_binExpansion, ← List.append_assoc, ← List.replicate_add]
            simp only [w, hmj]; congr 2; simp [w, hmj] at hlen; omega
          rw [show w.length - k = (List.replicate (i - (k - binLength j)) false).length by
              simp [w, hmj] at hlen ⊢; omega, hw_eq, drop_append_left_eq]
        · have hw_eq : w = (List.replicate i false ++ binExpansion n) ++ paddedBinWord k j := by
            simp [w, m, binExpansion_two_pow_mul_add (Nat.pos_of_ne_zero hn0) hj, List.append_assoc]
          rw [show w.length - k = (List.replicate i false ++ binExpansion n).length by
              rw [hw_eq, List.length_append, length_paddedBinWord, Nat.add_sub_cancel],
            hw_eq, drop_append_left_eq]
      rw [hw_tail]
    · push Not at hlen
      have hns : ¬ v <:+ w ++ [b] := fun h ↦ by have := h.length_le; simp at this; omega
      have hne : v ≠ paddedBinWord k j ++ [b] := fun hveq ↦ by
        have hn0 : n = 0 := by
          by_contra hn0; have hbm := binExpansion_two_pow_mul_add (Nat.pos_of_ne_zero hn0) hj
          have : k ≤ w.length := by
            rw [show w = List.replicate i false ++ binExpansion m from rfl, hbm]; simp; omega
          omega
        have hmj : m = j := by simp [m, hn0]
        have hi_lt : i < k - binLength j := by simp [w, hmj] at hlen; omega
        have hget := congrArg (·[i]?) hveq
        rw [List.getElem?_eq_getElem hv_len_i, hv_i,
          paddedBinWord_eq_replicate_append_binExpansion hj, length_binExpansion, List.append_assoc,
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
        simp [hi_lt] at hget
      simp [hns, hne]
/-- Explicit computable block-substitution step $\gamma_v(G)_d$ for `v` containing `true`. -/
def patternBlockStep (v : List Bool) (G : List Bool) (d : Fin 2) : List Bool :=
  List.ofFn fun r : Fin (2 ^ (v.length - 1)) ↦
    let idx := d.1 * 2 ^ (v.length - 1) + r.1
    bne (G[idx / 2]?.getD false)
      (decide (v = paddedBinWord (v.length - 1) (idx / 2) ++ [decide (idx % 2 = 1)]))
theorem patternBlockStep_def (v G d) :
    patternBlockStep v G d = List.ofFn fun r : Fin (2 ^ (v.length - 1)) ↦
      let idx := d.1 * 2 ^ (v.length - 1) + r.1
      bne (G[idx / 2]?.getD false)
        (decide (v = paddedBinWord (v.length - 1) (idx / 2) ++ [decide (idx % 2 = 1)])) := by rfl
private lemma idx_div_two_lt {k r : ℕ} (hr : r < 2 ^ k) (d : Fin 2) :
    (d.1 * 2 ^ k + r) / 2 < 2 ^ k := by
  have : d.1 * 2 ^ k ≤ 2 ^ k := by simpa using Nat.mul_le_mul_right (2 ^ k) (show d.1 ≤ 1 by omega)
  omega
private lemma block_arg_eq (k n r : ℕ) (d : Fin 2) :
    2 ^ k * (2 * n + d.1) + r =
      2 * (2 ^ k * n + (d.1 * 2 ^ k + r) / 2) + (decide ((d.1 * 2 ^ k + r) % 2 = 1)).toNat := by
  set idx := d.1 * 2 ^ k + r; have hdiv := Nat.div_add_mod idx 2
  have h1 : 2 ^ k * (2 * n + d.1) + r = 2 * (2 ^ k * n) + idx := by simp only [idx]; ring
  rcases Nat.mod_two_eq_zero_or_one idx with hm | hm <;> simp [hm, h1] <;> omega
private lemma ofFn_bne_bitNotWord {k : ℕ} {G : List Bool} (hG : G.length = 2 ^ k) (d : Fin 2)
    (f : ℕ → Bool) :
    (List.ofFn fun r : Fin (2 ^ k) ↦
        bne ((bitNotWord G)[(d.1 * 2 ^ k + r.1) / 2]?.getD false) (f (d.1 * 2 ^ k + r.1))) =
      bitNotWord (List.ofFn fun r : Fin (2 ^ k) ↦
        bne (G[(d.1 * 2 ^ k + r.1) / 2]?.getD false) (f (d.1 * 2 ^ k + r.1))) := by
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  have hj_lt := idx_div_two_lt (by simpa using hr) d
  simp only [getElem_bitNotWord, List.getElem_ofFn]
  rw [List.getElem?_eq_getElem (by rw [length_bitNotWord, hG]; exact hj_lt),
    List.getElem?_eq_getElem (by rw [hG]; exact hj_lt), Option.getD_some, Option.getD_some,
    getElem_bitNotWord]
  cases G[(d.1 * 2 ^ k + r) / 2]'(by rw [hG]; exact hj_lt) <;> cases f (d.1 * 2 ^ k + r) <;> rfl
private lemma patternBlockStep_patternBlock {v : List Bool} (hv : true ∈ v) (n : ℕ) (d : Fin 2) :
    patternBlockStep v (patternBlock v n) d = patternBlock v (2 * n + d.1) := by
  set k := v.length - 1; refine List.ext_getElem (by simp [patternBlockStep]) fun r hr _ ↦ ?_
  have hj_lt := idx_div_two_lt (by simpa [patternBlockStep, k] using hr) d
  simp only [patternBlockStep, List.getElem_ofFn, getElem_patternBlock]
  rw [List.getElem?_eq_getElem (by simpa [k] using hj_lt), Option.getD_some, getElem_patternBlock,
    block_arg_eq k n r d, patternWord_def, patternWord_def,
    patternCount_two_mul_add_of_mem_true hv n hj_lt, decide_mod_two_add (patternCount _ _)]
  exact congrArg (bne _) (decide_ite_mod_two _)
private lemma patternBlockStep_bitNotWord (v : List Bool) {G : List Bool}
    (hG : G.length = 2 ^ (v.length - 1)) (d : Fin 2) :
    patternBlockStep v (bitNotWord G) d = bitNotWord (patternBlockStep v G d) :=
  ofFn_bne_bitNotWord hG d fun idx ↦
    decide (v = paddedBinWord (v.length - 1) (idx / 2) ++ [decide (idx % 2 = 1)])
/-- The $2$-uniform block substitution $\gamma_v$ on $\Sigma_v$ for `v` containing `true`. -/
def patternBlockMorphism (v : List Bool) (hv : true ∈ v) :
    UniformMorphism 2 (patternBlockAlphabet v) where
  block G d := ⟨patternBlockStep v G.1 d, mem_patternBlockAlphabet_iff.mpr <| by
    obtain ⟨n, hn⟩ := mem_patternBlockAlphabet_iff.mp G.2
    exact ⟨2 * n + d.1, by rw [← hn, patternBlockStep_patternBlock hv n d]⟩⟩
theorem patternBlockMorphism_block_val (v : List Bool) (hv : true ∈ v)
    (G : patternBlockAlphabet v) (d : Fin 2) :
    ((patternBlockMorphism v hv).block G d).1 = patternBlockStep v G.1 d := by rfl
@[simp, grind =] theorem patternBlockMorphism_block_patternBlockElem {v : List Bool}
    (hv : true ∈ v) (n : ℕ) (d : Fin 2) :
    (patternBlockMorphism v hv).block (patternBlockElem v n) d =
      patternBlockElem v (2 * n + d.1) := Subtype.ext (patternBlockStep_patternBlock hv n d)
/-- Block substitution identity $\gamma_v(G_v(n)) = G_v(2n) G_v(2n + 1)$ for all $n$. -/
@[simp, grind =] theorem patternBlockMorphism_wordBlock_patternBlockElem {v : List Bool}
    (hv : true ∈ v) (n : ℕ) : (patternBlockMorphism v hv).wordBlock (patternBlockElem v n) =
      [patternBlockElem v (2 * n), patternBlockElem v (2 * n + 1)] := by
  rw [UniformMorphism.wordBlock_def]; simp [List.finRange_succ]
/-- The block substitution $\gamma_v$ is prolongable at $G_v(0)$. -/
theorem isProlongable_patternBlockMorphism {v : List Bool} (hv : true ∈ v) :
    (patternBlockMorphism v hv).IsProlongable (patternBlockZero v) := by
  rw [UniformMorphism.isProlongable_iff, patternBlockZero_def,
    patternBlockMorphism_block_patternBlockElem]; simp
/-- The fixed point of $\gamma_v$ starting at $G_v(0)$ is $n \mapsto G_v(n)$. -/
@[simp, grind =] theorem patternBlockMorphism_fixedPoint {v : List Bool} (hv : true ∈ v) (n : ℕ) :
    (patternBlockMorphism v hv).fixedPoint (patternBlockZero v) n = patternBlockElem v n := by
  have heq : patternBlockElem v = (patternBlockMorphism v hv).fixedPoint (patternBlockZero v) := by
    rw [(isProlongable_patternBlockMorphism hv).eq_fixedPoint_iff le_rfl]
    exact ⟨rfl, fun m d ↦ (patternBlockMorphism_block_patternBlockElem hv m d).symm⟩
  exact (congrFun heq n).symm
private lemma expandWord_iterate_append {α : Type*} (φ : UniformMorphism 2 α) (s : ℕ)
    (u w : List α) : φ.expandWord^[s] (u ++ w) = φ.expandWord^[s] u ++ φ.expandWord^[s] w := by
  induction s with | zero => rfl | succ s ih =>
    simp only [Function.iterate_succ_apply', ih, UniformMorphism.expandWord_append]
private lemma flattenBlocks_map_patternBlockElem (v : List Bool) (N M : ℕ) :
    flattenBlocks ((List.range M).map fun r ↦ patternBlockElem v (N + r)) =
      InfiniteWord.infSlice (patternWord v) (2 ^ (v.length - 1) * N) (M * 2 ^ (v.length - 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, flattenBlocks_append, ih,
      flattenBlocks_cons, flattenBlocks_nil, List.append_nil, val_patternBlockElem,
      show (M + 1) * 2 ^ (v.length - 1) = M * 2 ^ (v.length - 1) + 2 ^ (v.length - 1) by ring,
      InfiniteWord.infSlice_add]
    congr 1; refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [getElem_patternBlock, InfiniteWord.getElem_infSlice]; congr 1; ring
private lemma expandWord_iterate_patternBlockElem {v : List Bool} (hv : true ∈ v) (s n : ℕ) :
    (patternBlockMorphism v hv).expandWord^[s] [patternBlockElem v n] =
      (List.range (2 ^ s)).map fun r ↦ patternBlockElem v (2 ^ s * n + r) := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, UniformMorphism.expandWord_singleton,
      patternBlockMorphism_wordBlock_patternBlockElem,
      show [patternBlockElem v (2 * n), patternBlockElem v (2 * n + 1)] =
        [patternBlockElem v (2 * n)] ++ [patternBlockElem v (2 * n + 1)] from rfl,
      expandWord_iterate_append, ih (2 * n), ih (2 * n + 1),
      show 2 ^ (s + 1) = 2 ^ s + 2 ^ s by rw [pow_succ', two_mul],
      List.range_add, List.map_append, List.map_map]; congr 1
    · exact List.map_congr_left fun r _ ↦ by congr 1; ring
    · exact List.map_congr_left fun r _ ↦ by simp only [Function.comp_apply]; congr 1; ring
private lemma flattenBlocks_expandWord_iterate_pair {v : List Bool} (hv : true ∈ v) (s n : ℕ) :
    flattenBlocks ((patternBlockMorphism v hv).expandWord^[s]
        [patternBlockElem v n, patternBlockElem v (n + 1)]) =
      InfiniteWord.infSlice (patternWord v)
        (2 ^ (s + (v.length - 1)) * n) (2 * 2 ^ (s + (v.length - 1))) := by
  rw [show [patternBlockElem v n, patternBlockElem v (n + 1)] =
      [patternBlockElem v n] ++ [patternBlockElem v (n + 1)] from rfl,
    expandWord_iterate_append, flattenBlocks_append, expandWord_iterate_patternBlockElem hv s n,
    expandWord_iterate_patternBlockElem hv s (n + 1), flattenBlocks_map_patternBlockElem,
    flattenBlocks_map_patternBlockElem,
    show 2 * 2 ^ (s + (v.length - 1)) = 2 ^ s * 2 ^ (v.length - 1) + 2 ^ s * 2 ^ (v.length - 1) by
      rw [pow_add]; ring, InfiniteWord.infSlice_add]
  congr 1 <;> congr 1 <;> rw [pow_add] <;> ring
/-- Flattening $\gamma_v^s(G_v(0))$ gives the length-$2^{s + |v| - 1}$ prefix of `patternWord v`. -/
theorem flattenBlocks_iterWord_patternBlockMorphism {v : List Bool} (hv : true ∈ v) (s : ℕ) :
    flattenBlocks ((patternBlockMorphism v hv).iterWord (patternBlockZero v) s) =
      InfiniteWord.infSlice (patternWord v) 0 (2 ^ (s + (v.length - 1))) := by
  rw [UniformMorphism.iterWord_def, patternBlockZero_def,
    expandWord_iterate_patternBlockElem hv s 0, flattenBlocks_map_patternBlockElem, mul_zero,
    mul_zero, pow_add]
/-- $\gamma_v$ commutes with bitwise block negation on letters. -/
@[simp, grind =] theorem patternBlockMorphism_block_bitNotBlock {v : List Bool} (hv : true ∈ v)
    (G : patternBlockAlphabet v) (d : Fin 2) :
    (patternBlockMorphism v hv).block (bitNotBlock hv G) d =
      bitNotBlock hv ((patternBlockMorphism v hv).block G d) := by
  obtain ⟨n, hn⟩ := mem_patternBlockAlphabet_iff.mp G.2
  exact Subtype.ext (patternBlockStep_bitNotWord v (by rw [← hn, length_patternBlock]) d)
/-- $\gamma_v(\overline{G}) = \overline{\gamma_v(G)}$ on length-$2$ block words. -/
@[simp, grind =] theorem patternBlockMorphism_wordBlock_bitNotBlock {v : List Bool}
    (hv : true ∈ v) (G : patternBlockAlphabet v) :
    (patternBlockMorphism v hv).wordBlock (bitNotBlock hv G) =
      ((patternBlockMorphism v hv).wordBlock G).map (bitNotBlock hv) := by
  rw [UniformMorphism.wordBlock_def, UniformMorphism.wordBlock_def, List.map_map]
  exact List.map_congr_left fun d _ ↦ by simp [Function.comp_apply]
/-- Iterates $\gamma_v^s$ commute with letterwise block negation on block words. -/
theorem patternBlockMorphism_expandWord_iterate_map_bitNotBlock {v : List Bool} (hv : true ∈ v)
    (s : ℕ) (w : List (patternBlockAlphabet v)) :
    (patternBlockMorphism v hv).expandWord^[s] (w.map (bitNotBlock hv)) =
      ((patternBlockMorphism v hv).expandWord^[s] w).map (bitNotBlock hv) := by
  have hstep : ∀ u : List (patternBlockAlphabet v),
      (patternBlockMorphism v hv).expandWord (u.map (bitNotBlock hv)) =
        ((patternBlockMorphism v hv).expandWord u).map (bitNotBlock hv) := fun u ↦ by
    induction u with | nil => simp | cons G u ih =>
      simp [UniformMorphism.expandWord_cons, ih, patternBlockMorphism_wordBlock_bitNotBlock]
  induction s with | zero => rfl | succ s ih => simp only [Function.iterate_succ_apply', ih, hstep]

/-! ### 2. Monochromatic Progressions in Block Subwords, Erratum at $v = 1, d = 6$, and Repair -/

/-- Monochromatic progression run length of `c`, step `d`, from `idx` in `w` (bounded by `fuel`). -/
def wordMonoRunFrom {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) (c : α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, idx => match w[idx]? with
    | some x => if x = c then 1 + wordMonoRunFrom w d c fuel (idx + d) else 0 | none => 0
theorem wordMonoRunFrom_zero {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) (c : α) (idx : ℕ) :
    wordMonoRunFrom w d c 0 idx = 0 := by rfl
theorem wordMonoRunFrom_succ {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) (c : α)
    (fuel idx : ℕ) : wordMonoRunFrom w d c (fuel + 1) idx = match w[idx]? with
      | some x => if x = c then 1 + wordMonoRunFrom w d c fuel (idx + d) else 0
      | none => 0 := by rfl
/-- Maximal length of a monochromatic arithmetic progression of difference `d` in `w`. -/
def maxMonoProgLenInWord {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) : ℕ :=
  (List.range w.length).foldl (fun acc i ↦
    max acc (match w[i]? with | some c => wordMonoRunFrom w d c w.length i | none => 0)) 0
theorem maxMonoProgLenInWord_def {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) :
    maxMonoProgLenInWord w d = (List.range w.length).foldl (fun acc i ↦ max acc (match w[i]? with
      | some c => wordMonoRunFrom w d c w.length i | none => 0)) 0 := by rfl
private lemma foldl_congr {α β : Type*} (f g : β → α → β) (xs : List α) (init : β)
    (h : ∀ acc x, x ∈ xs → f acc x = g acc x) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with | nil => rfl | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h init x List.mem_cons_self]
    exact ih _ fun acc y hy ↦ h acc y (List.mem_cons_of_mem x hy)
private lemma le_wordMonoRunFrom_iff {α : Type*} [DecidableEq α] (w : List α) (d : ℕ) (c : α)
    (fuel idx l : ℕ) :
    l ≤ wordMonoRunFrom w d c fuel idx ↔ l ≤ fuel ∧ ∀ t < l, w[idx + t * d]? = some c := by
  induction fuel generalizing idx l with
  | zero =>
    simp only [wordMonoRunFrom_zero, Nat.le_zero]; exact ⟨fun h ↦ ⟨h, by omega⟩, fun h ↦ h.1⟩
  | succ fuel ih =>
    rw [wordMonoRunFrom_succ]; cases l with | zero => simp | succ l => cases hget : w[idx]? with
      | none => exact ⟨fun h ↦ absurd h (Nat.not_succ_le_zero _), fun ⟨_, hall⟩ ↦ by
          have := hall 0 (Nat.zero_lt_succ l); simp [hget] at this⟩
      | some x =>
        by_cases hxc : x = c
        · subst hxc; simp only [↓reduceIte, Nat.add_comm 1, Nat.add_le_add_iff_right, ih]
          refine ⟨fun ⟨hlf, hall⟩ ↦ ⟨hlf, fun t ht ↦ ?_⟩, fun ⟨hlf, hall⟩ ↦ ⟨hlf, fun t ht ↦ ?_⟩⟩
          · cases t with | zero => simpa using hget | succ t =>
              have := hall t (Nat.lt_of_succ_lt_succ ht)
              rwa [show idx + d + t * d = idx + (t + 1) * d by ring] at this
          · have := hall (t + 1) (Nat.succ_lt_succ ht)
            rwa [show idx + (t + 1) * d = idx + d + t * d by ring] at this
        · simp only [hxc, ↓reduceIte]
          exact ⟨fun h ↦ absurd h (Nat.not_succ_le_zero _), fun ⟨_, hall⟩ ↦ by
            have := hall 0 (Nat.zero_lt_succ l); simp [hget, hxc] at this⟩
private lemma foldl_max_eq {α : Type*} (xs : List α) (f : α → ℕ) (init l : ℕ) :
    l ≤ xs.foldl (fun acc x ↦ max acc (f x)) init ↔ l ≤ init ∨ ∃ x ∈ xs, l ≤ f x := by
  induction xs generalizing init with | nil => simp | cons x xs ih =>
    simp only [List.foldl_cons, ih, le_max_iff, List.mem_cons, exists_eq_or_imp, or_assoc]
/-- Exact characterization of `l ≤ maxMonoProgLenInWord w d` for `1 ≤ d` and `1 ≤ l`. -/
theorem le_maxMonoProgLenInWord_iff {α : Type*} [DecidableEq α] {w : List α} {d l : ℕ}
    (hd : 1 ≤ d) (hl : 1 ≤ l) :
    l ≤ maxMonoProgLenInWord w d ↔
      ∃ i : ℕ, ∀ t < l, ∃ h : i + t * d < w.length,
        w[i + t * d]'h = w[i]'(by have := Nat.zero_le (t * d); omega) := by
  rw [maxMonoProgLenInWord_def, foldl_max_eq]; constructor
  · rintro (h0 | ⟨i, hi, hle⟩)
    · omega
    · have hi_lt : i < w.length := List.mem_range.mp hi
      rw [List.getElem?_eq_getElem hi_lt, le_wordMonoRunFrom_iff] at hle
      refine ⟨i, fun t ht ↦ ?_⟩; have hget := hle.2 t ht
      have hlt : i + t * d < w.length := by
        by_contra! hge; rw [List.getElem?_eq_none hge] at hget; simp at hget
      rw [List.getElem?_eq_getElem hlt] at hget; exact ⟨hlt, Option.some.inj hget⟩
  · rintro ⟨i, hall⟩; right
    obtain ⟨hi_lt, _⟩ := hall 0 (by omega); simp only [zero_mul, add_zero] at hi_lt
    have hl_le : l ≤ w.length := by
      obtain ⟨hlast, _⟩ := hall (l - 1) (by omega)
      have := Nat.le_mul_of_pos_right (l - 1) hd; omega
    refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
    rw [List.getElem?_eq_getElem hi_lt, le_wordMonoRunFrom_iff]
    exact ⟨hl_le, fun t ht ↦ by
      obtain ⟨hlt, heq⟩ := hall t ht; rw [List.getElem?_eq_getElem hlt, heq]⟩
/-- Bitwise negation preserves `maxMonoProgLenInWord` on binary words. -/
@[simp, grind =] theorem maxMonoProgLenInWord_bitNotWord (w : List Bool) (d : ℕ) :
    maxMonoProgLenInWord (bitNotWord w) d = maxMonoProgLenInWord w d := by
  have hrun : ∀ c fuel idx,
      wordMonoRunFrom (bitNotWord w) d (!c) fuel idx = wordMonoRunFrom w d c fuel idx := by
    intro c fuel; induction fuel with | zero => intro _; rfl | succ fuel ih =>
      intro idx; rw [wordMonoRunFrom_succ, wordMonoRunFrom_succ]
      by_cases h : idx < w.length
      · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem?_eq_getElem h,
          getElem_bitNotWord]
        cases w[idx]'h <;> cases c <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false] <;> exact congrArg (1 + ·) (ih (idx + d))
      · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]
  rw [maxMonoProgLenInWord_def, maxMonoProgLenInWord_def, length_bitNotWord]
  refine foldl_congr _ _ (List.range w.length) 0 fun acc i hi ↦ ?_
  have hi_lt : i < w.length := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem (by simpa using hi_lt), List.getElem?_eq_getElem hi_lt,
    getElem_bitNotWord]; dsimp only; rw [hrun]
/-- Supremum over $GH \in \mathrm{Sub}_2(\mathbf{G}_v)$ of the maximal length of a monochromatic
arithmetic progression of difference `d` in $\gamma_v^s(GH)$. -/
noncomputable def blockSubwordMaxProgLen (v : List Bool) (hv : true ∈ v) (s d : ℕ) : ℕ∞ :=
  sSup ((fun w : List (patternBlockAlphabet v) ↦
      (maxMonoProgLenInWord (flattenBlocks ((patternBlockMorphism v hv).expandWord^[s] w)) d : ℕ∞))
    '' InfiniteWord.oneSidedLanguageOfLength
        ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2)
theorem blockSubwordMaxProgLen_def (v : List Bool) (hv : true ∈ v) (s d : ℕ) :
    blockSubwordMaxProgLen v hv s d =
      sSup ((fun w : List (patternBlockAlphabet v) ↦
          (maxMonoProgLenInWord
            (flattenBlocks ((patternBlockMorphism v hv).expandWord^[s] w)) d : ℕ∞))
        '' InfiniteWord.oneSidedLanguageOfLength
            ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2) := by rfl
private lemma mem_subwords_two_fixedPoint_iff {v : List Bool} (hv : true ∈ v)
    {w : List (patternBlockAlphabet v)} :
    w ∈ InfiniteWord.oneSidedLanguageOfLength
        ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2 ↔
      ∃ n : ℕ, w = [patternBlockElem v n, patternBlockElem v (n + 1)] := by
  simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, infSlice_two,
    patternBlockMorphism_fixedPoint, eq_comm]
/-- Every monochromatic progression in $\gamma_v^s(GH)$ lies in `patternWord v`, so
`blockSubwordMaxProgLen v hv s d ≤ patternProgLen v d`. -/
theorem blockSubwordMaxProgLen_le_patternProgLen {v : List Bool} (hv : true ∈ v) {s d : ℕ}
    (hd : 1 ≤ d) : blockSubwordMaxProgLen v hv s d ≤ patternProgLen v d := by
  rw [blockSubwordMaxProgLen_def, sSup_le_iff]; rintro _ ⟨w, hw, rfl⟩
  obtain ⟨n, rfl⟩ := (mem_subwords_two_fixedPoint_iff hv).mp hw
  dsimp only; rw [flattenBlocks_expandWord_iterate_pair hv s n]
  set L := maxMonoProgLenInWord (InfiniteWord.infSlice (patternWord v)
    (2 ^ (s + (v.length - 1)) * n) (2 * 2 ^ (s + (v.length - 1)))) d
  rcases eq_or_ne L 0 with hL0 | hL0
  · simp [hL0]
  · obtain ⟨i, hall⟩ := (le_maxMonoProgLenInWord_iff hd (Nat.pos_of_ne_zero hL0)).mp le_rfl
    rw [patternProgLen_def, natCast_le_monoProgLen_iff]
    refine ⟨2 ^ (s + (v.length - 1)) * n + i, natCast_le_monoProgLenFrom_iff.mpr fun t ht ↦ ?_⟩
    obtain ⟨_, heq⟩ := hall t ht
    simp only [InfiniteWord.getElem_infSlice] at heq; rwa [← Nat.add_assoc] at heq
private lemma natCast_le_blockSubwordMaxProgLen_of_span {v : List Bool} (hv : true ∈ v)
    {s d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hspan : (L - 1) * d ≤ 2 ^ (s + (v.length - 1)))
    (hprog : (L : ℕ∞) ≤ patternProgLen v d) : (L : ℕ∞) ≤ blockSubwordMaxProgLen v hv s d := by
  rw [patternProgLen_def, natCast_le_monoProgLen_iff] at hprog
  obtain ⟨m, hm⟩ := hprog; rw [natCast_le_monoProgLenFrom_iff] at hm
  set B := 2 ^ (s + (v.length - 1)); set n := m / B; set r := m % B
  have hr_lt : r < B := Nat.mod_lt m (by positivity)
  have hmn : 2 ^ (s + (v.length - 1)) * n + r = m := Nat.div_add_mod m B
  refine le_trans ?_ (le_sSup (Set.mem_image_of_mem _
    ((mem_subwords_two_fixedPoint_iff hv).mpr ⟨n, rfl⟩)))
  rw [Nat.cast_le, flattenBlocks_expandWord_iterate_pair hv s n, le_maxMonoProgLenInWord_iff hd hL]
  refine ⟨r, fun t ht ↦ ?_⟩; have := Nat.mul_le_mul_right d (show t ≤ L - 1 by omega)
  refine ⟨by simp only [InfiniteWord.length_infSlice]; omega, ?_⟩
  simp only [InfiniteWord.getElem_infSlice, ← Nat.add_assoc, hmn]; exact hm t ht
/-- If `patternProgLen v d ≤ M` and `(M - 1) * d ≤ 2 ^ (s + (v.length - 1))`, then
`patternProgLen v d = blockSubwordMaxProgLen v hv s d`. -/
theorem patternProgLen_eq_blockSubwordMaxProgLen_of_bound {v : List Bool} (hv : true ∈ v)
    {s d M : ℕ} (hd : 1 ≤ d) (hM : patternProgLen v d ≤ (M : ℕ∞))
    (hspan : (M - 1) * d ≤ 2 ^ (s + (v.length - 1))) :
    patternProgLen v d = blockSubwordMaxProgLen v hv s d := by
  refine le_antisymm ?_ (blockSubwordMaxProgLen_le_patternProgLen hv hd)
  cases hA : patternProgLen v d with
  | top => rw [hA] at hM; simp at hM
  | coe L =>
    have hL1 : 1 ≤ L := by
      have := one_le_monoProgLen (patternWord v) d
      rw [← patternProgLen_def, hA] at this; exact_mod_cast this
    have hLM : L ≤ M := by rw [hA] at hM; exact_mod_cast hM
    exact natCast_le_blockSubwordMaxProgLen_of_span hv hd hL1
      ((Nat.mul_le_mul_right d (by omega)).trans hspan) hA.ge
/-- Filtering criterion: if `M * d ≤ 2 ^ (s + (v.length - 1))` and
`blockSubwordMaxProgLen v hv s d ≤ M`, then `patternProgLen v d ≤ M` and equality holds. -/
theorem patternProgLen_eq_blockSubwordMaxProgLen_of_filter {v : List Bool} (hv : true ∈ v)
    {s d M : ℕ} (hd : 1 ≤ d) (hspan : M * d ≤ 2 ^ (s + (v.length - 1)))
    (hfilt : blockSubwordMaxProgLen v hv s d ≤ (M : ℕ∞)) :
    patternProgLen v d ≤ (M : ℕ∞) ∧ patternProgLen v d = blockSubwordMaxProgLen v hv s d := by
  have hle : patternProgLen v d ≤ (M : ℕ∞) := by
    by_contra! hgt
    have hsucc : ((M + 1 : ℕ) : ℕ∞) ≤ patternProgLen v d := by
      cases hA : patternProgLen v d with
      | top => simp
      | coe L => rw [hA] at hgt; exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hgt)
    exact absurd (Nat.cast_le.mp ((natCast_le_blockSubwordMaxProgLen_of_span hv hd (by omega)
      (by simpa using hspan) hsucc).trans hfilt)) (by omega)
  exact ⟨hle, patternProgLen_eq_blockSubwordMaxProgLen_of_bound hv hd hle
    ((Nat.mul_le_mul_right d (Nat.sub_le M 1)).trans hspan)⟩
private lemma padicValNat_two_lt_binLength {d : ℕ} (hd : 1 ≤ d) :
    padicValNat 2 d < binLength d := by
  by_contra! hge; have := Nat.pow_le_pow_right Nat.zero_lt_two hge
  have := Nat.le_of_dvd (by omega)
    ⟨d.divMaxPow 2, ((mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 d)).symm⟩
  have := lt_two_pow_binLength d; omega
/-- Sharp subword reduction when $A_v(d) \le 2^{\ell(d) + |v| - \nu_2(d) - 1}$. -/
theorem patternProgLen_eq_blockSubwordMaxProgLen_of_le_a_priori {v : List Bool} (hv : true ∈ v)
    {d : ℕ} (hd : 1 ≤ d)
    (hbound : patternProgLen v d ≤ (2 ^ (binLength d + v.length - padicValNat 2 d - 1) : ℕ∞)) :
    patternProgLen v d = blockSubwordMaxProgLen v hv (2 * binLength d - padicValNat 2 d) d := by
  have hval_lt := padicValNat_two_lt_binLength hd
  have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil (fun h ↦ by simp [h] at hv)
  refine patternProgLen_eq_blockSubwordMaxProgLen_of_bound hv hd hbound ?_
  calc (2 ^ (binLength d + v.length - padicValNat 2 d - 1) - 1) * d
      ≤ 2 ^ (binLength d + v.length - padicValNat 2 d - 1) * 2 ^ binLength d :=
        Nat.mul_le_mul (Nat.sub_le _ 1) (lt_two_pow_binLength d).le
    _ = 2 ^ (2 * binLength d - padicValNat 2 d + (v.length - 1)) := by
        rw [← pow_add]; congr 1; omega
/-- Unconditional subword reduction for $|v| \ge 2$, `true ∈ v`, and $d \ge 1$. -/
theorem patternProgLen_eq_blockSubwordMaxProgLen_of_two_le_length {v : List Bool}
    (hv2 : 2 ≤ v.length) (hv : true ∈ v) {d : ℕ} (hd : 1 ≤ d) :
    patternProgLen v d = blockSubwordMaxProgLen v hv (2 * binLength d - padicValNat 2 d) d :=
  patternProgLen_eq_blockSubwordMaxProgLen_of_le_a_priori hv hd
    (patternProgLen_le_two_pow_binLength_add_length hv2 hd)
/-- Sharp subword reduction for $v = 1$ when $d / 2^{\nu_2(d)} \ne 2^m - 1$ for even $m \ge 2$. -/
theorem patternProgLen_singleton_true_eq_blockSubwordMaxProgLen {d : ℕ} (hd : 1 ≤ d)
    (hodd_part : ∀ m ≥ 2, Even m → d / 2 ^ padicValNat 2 d ≠ 2 ^ m - 1) :
    patternProgLen [true] d =
      blockSubwordMaxProgLen [true] (by simp) (2 * binLength d - padicValNat 2 d) d := by
  have hval_lt := padicValNat_two_lt_binLength hd
  refine patternProgLen_eq_blockSubwordMaxProgLen_of_le_a_priori (by simp) hd ?_
  rw [patternProgLen_singleton_true,
    show binLength d + [true].length - padicValNat 2 d - 1 = binLength d - padicValNat 2 d by
      simp only [List.length_singleton]; omega]
  exact thueMorse_progLen_le_two_pow_binLength_sub_padicValNat hd hodd_part
/-- `6` is not of the form `2 ^ k - 1` for any `k : ℕ`. -/
theorem six_ne_two_pow_sub_one (k : ℕ) : 6 ≠ 2 ^ k - 1 := by
  cases k with | zero => decide | succ k =>
    intro h; have := pow_succ' 2 k; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
/-- Exact value $A_1(6) = A_{\mathbf{t}}(3) = 8$. -/
theorem patternProgLen_singleton_true_six : patternProgLen [true] 6 = 8 := by
  have h6 := patternProgLen_singleton_true_two_mul 3
  have h3 := patternProgLen_singleton_true_two_pow_sub_one (k := 2) (by decide)
  norm_num at h6 h3 ⊢; rw [h6, h3]
private def tmIterBool : ℕ → Bool → List Bool
  | 0, b => [b]
  | s + 1, b => (tmIterBool s b).flatMap fun c ↦ [c, !c]
private lemma tmIterBool_succ_eq_append (s : ℕ) (b : Bool) :
    tmIterBool (s + 1) b = tmIterBool s b ++ tmIterBool s (!b) := by
  induction s with | zero => rfl | succ s ih =>
    conv_lhs => rw [tmIterBool, ih, List.flatMap_append]
    rfl
private lemma flattenBlocks_expandWord_singleton_true (s n : ℕ) :
    flattenBlocks ((patternBlockMorphism [true] (by simp)).expandWord^[s]
        [patternBlockElem [true] n]) = tmIterBool s (TauCeti.thueMorse n) := by
  induction s generalizing n with | zero => simp [tmIterBool, patternBlock_def] | succ s ih =>
    rw [Function.iterate_succ_apply, UniformMorphism.expandWord_singleton,
      patternBlockMorphism_wordBlock_patternBlockElem,
      show [patternBlockElem [true] (2 * n), patternBlockElem [true] (2 * n + 1)] =
        [patternBlockElem [true] (2 * n)] ++ [patternBlockElem [true] (2 * n + 1)] from rfl,
      expandWord_iterate_append, flattenBlocks_append, ih, ih, tmIterBool_succ_eq_append]; simp
private lemma tmIterBool_five_pair_no_eight (a b : Bool) :
    ∀ i : Fin 22, ∃ t : Fin 8, (tmIterBool 5 a ++ tmIterBool 5 b)[i.1 + t.1 * 6]? ≠
        (tmIterBool 5 a ++ tmIterBool 5 b)[i.1]? := by cases a <;> cases b <;> decide
private lemma tmIterBool_five_pair_maxProg_le_seven (a b : Bool) :
    maxMonoProgLenInWord (tmIterBool 5 a ++ tmIterBool 5 b) 6 ≤ 7 := by
  by_contra! hgt
  obtain ⟨i, hall⟩ := (le_maxMonoProgLenInWord_iff (by decide : 1 ≤ 6) (by decide : 1 ≤ 8)).mp hgt
  have hlen : (tmIterBool 5 a ++ tmIterBool 5 b).length = 64 := by cases a <;> cases b <;> decide
  obtain ⟨hlast, _⟩ := hall 7 (by decide)
  obtain ⟨t, ht⟩ := tmIterBool_five_pair_no_eight a b ⟨i, by omega⟩
  obtain ⟨ht_lt, hteq⟩ := hall t.1 t.2
  exact ht (by rw [List.getElem?_eq_getElem ht_lt, List.getElem?_eq_getElem (by omega), hteq])
/-- At `v = [true]`, `d = 6`, every length-$64$ iterate $\gamma_1^5(GH)$ has diff-$6$
progression length $\le 7$. -/
theorem blockSubwordMaxProgLen_singleton_true_six_le_seven :
    blockSubwordMaxProgLen [true] (by simp) (2 * binLength 6 - padicValNat 2 6) 6 ≤ 7 := by
  have hs : 2 * binLength 6 - padicValNat 2 6 = 5 := by
    have hbl : binLength 6 = 3 := binLength_eq_of_Ico_two_pow (k := 2) (by decide) (by decide)
    have hv : padicValNat 2 6 = 1 := by
      rw [Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv,
        Nat.maxPowDvdDiv_of_pow_mul_eq (show 6 ≠ 0 by decide) (show 2 ^ 1 * 3 = 6 by decide)
          (show ¬ 2 ∣ 3 by decide)]
    omega
  rw [hs, blockSubwordMaxProgLen_def, sSup_le_iff]; rintro _ ⟨w, hw, rfl⟩
  obtain ⟨n, rfl⟩ := (mem_subwords_two_fixedPoint_iff (v := [true]) (by simp)).mp hw
  dsimp only
  rw [show [patternBlockElem [true] n, patternBlockElem [true] (n + 1)] =
      [patternBlockElem [true] n] ++ [patternBlockElem [true] (n + 1)] from rfl,
    expandWord_iterate_append, flattenBlocks_append, flattenBlocks_expandWord_singleton_true,
    flattenBlocks_expandWord_singleton_true]
  exact_mod_cast tmIterBool_five_pair_maxProg_le_seven _ _
/-- Counterexample at `v = [true]`, `d = 6`: $6 \ne 2^k - 1$, yet $A_1(6) = 8 > 7$. -/
theorem not_prop_progressions_in_subwords_singleton_true_six :
    1 ≤ (6 : ℕ) ∧ (∀ k : ℕ, 6 ≠ 2 ^ k - 1) ∧
      patternProgLen [true] 6 ≠
        blockSubwordMaxProgLen [true] (by simp) (2 * binLength 6 - padicValNat 2 6) 6 := by
  refine ⟨by decide, six_ne_two_pow_sub_one, fun heq ↦ ?_⟩
  have hle := blockSubwordMaxProgLen_singleton_true_six_le_seven
  rw [← heq, patternProgLen_singleton_true_six] at hle
  exact absurd (show (8 : ℕ) ≤ 7 by exact_mod_cast hle) (by decide)
/-- Negation-halving symmetry: $GH \in \mathrm{Sub}_2(\mathbf{G}_v)$ if and only if
$\overline{GH} \in \mathrm{Sub}_2(\mathbf{G}_v)$. -/
theorem mem_subwords_two_patternBlock_iff_bitNot {v : List Bool} (hv : true ∈ v)
    {w : List (patternBlockAlphabet v)} :
    w ∈ InfiniteWord.oneSidedLanguageOfLength
        ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2 ↔
      w.map (bitNotBlock hv) ∈ InfiniteWord.oneSidedLanguageOfLength
        ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2 := by
  set L := InfiniteWord.oneSidedLanguageOfLength
    ((patternBlockMorphism v hv).fixedPoint (patternBlockZero v)) 2
  suffices hfwd : ∀ n : ℕ, ([patternBlockElem v n, patternBlockElem v (n + 1)]).map (bitNotBlock hv)
      ∈ L by
    have hdir : ∀ u ∈ L, u.map (bitNotBlock hv) ∈ L := fun u hu ↦ by
      obtain ⟨n, rfl⟩ := (mem_subwords_two_fixedPoint_iff hv).mp hu; exact hfwd n
    exact ⟨hdir w, fun h ↦ by simpa [List.map_map, Function.comp_def] using hdir _ h⟩
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    rw [mem_subwords_two_fixedPoint_iff hv]
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul]
      obtain ⟨r', hr'⟩ := mem_patternBlockAlphabet_iff.mp (bitNotBlock hv (patternBlockElem v r)).2
      have h0 := patternBlockMorphism_block_bitNotBlock hv (patternBlockElem v r) 0
      have h1 := patternBlockMorphism_block_bitNotBlock hv (patternBlockElem v r) 1
      rw [← show patternBlockElem v r' = bitNotBlock hv (patternBlockElem v r) from Subtype.ext hr']
        at h0 h1
      simp only [patternBlockMorphism_block_patternBlockElem, Fin.val_zero, add_zero, Fin.val_one]
        at h0 h1
      exact ⟨2 * r', by simp [h0, h1]⟩
    · obtain ⟨r', hr'⟩ := (mem_subwords_two_fixedPoint_iff hv).mp (ih r (by omega))
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hr'
      have h1 := patternBlockMorphism_block_bitNotBlock hv (patternBlockElem v r) 1
      have h0 := patternBlockMorphism_block_bitNotBlock hv (patternBlockElem v (r + 1)) 0
      rw [hr'.1] at h1; rw [hr'.2] at h0
      simp only [patternBlockMorphism_block_patternBlockElem, Fin.val_one, Fin.val_zero, add_zero]
        at h1 h0
      exact ⟨2 * r' + 1, by simp [h1.symm, show 2 * r' + 1 + 1 = 2 * (r' + 1) by ring,
        show 2 * r + 1 + 1 = 2 * (r + 1) by ring, h0]⟩
/-- Negating a block word leaves the maximal monochromatic progression length in its flattened
$\gamma_v^s$-iterate unchanged. -/
theorem maxMonoProgLenInWord_flattenBlocks_expandWord_map_bitNot {v : List Bool} (hv : true ∈ v)
    (s d : ℕ) (w : List (patternBlockAlphabet v)) :
    maxMonoProgLenInWord
        (flattenBlocks ((patternBlockMorphism v hv).expandWord^[s] (w.map (bitNotBlock hv)))) d =
      maxMonoProgLenInWord (flattenBlocks ((patternBlockMorphism v hv).expandWord^[s] w)) d := by
  rw [patternBlockMorphism_expandWord_iterate_map_bitNotBlock, flattenBlocks_map_bitNotBlock,
    maxMonoProgLenInWord_bitNotWord]

/-! ### 3. Stabilization and Termination of Length-$2$ Subwords -/

/-- The set $\mathrm{Sub}_2(u)$ of length-$2$ contiguous subwords of a finite word `u`. -/
def lengthTwoSubwords {α : Type*} (u : List α) : Set (List α) := {w | w.length = 2 ∧ w <:+: u}
theorem lengthTwoSubwords_def {α : Type*} (u : List α) :
    lengthTwoSubwords u = {w : List α | w.length = 2 ∧ w <:+: u} := by rfl
@[simp, grind =] theorem mem_lengthTwoSubwords_iff {α : Type*} {u w : List α} :
    w ∈ lengthTwoSubwords u ↔ w.length = 2 ∧ w <:+: u := by rfl
/-- The set $S_k = \mathrm{Sub}_2(\varphi^k(a_0))$ of length-$2$ subwords of the $k$-th iterate of
a $2$-uniform morphism `φ` at `a₀`. -/
def iterLengthTwoSubwords {α : Type*} (φ : UniformMorphism 2 α) (a₀ : α) (k : ℕ) : Set (List α) :=
  lengthTwoSubwords (φ.iterWord a₀ k)
theorem iterLengthTwoSubwords_def {α : Type*} (φ : UniformMorphism 2 α) (a₀ : α) (k : ℕ) :
    iterLengthTwoSubwords φ a₀ k = lengthTwoSubwords (φ.iterWord a₀ k) := by rfl
@[simp, grind =] theorem mem_iterLengthTwoSubwords_iff {α : Type*} {φ : UniformMorphism 2 α}
    {a₀ : α} {k : ℕ} {w : List α} :
    w ∈ iterLengthTwoSubwords φ a₀ k ↔ w.length = 2 ∧ w <:+: φ.iterWord a₀ k := by rfl
/-- Monotonicity $S_{k_1} \subseteq S_{k_2}$ for $k_1 \le k_2$ when `φ` is prolongable at `a₀`. -/
theorem iterLengthTwoSubwords_mono {α : Type*} {φ : UniformMorphism 2 α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    iterLengthTwoSubwords φ a₀ k₁ ⊆ iterLengthTwoSubwords φ a₀ k₂ :=
  fun _ ⟨hlen, hinf⟩ ↦ ⟨hlen, hinf.trans (hφ.iterWord_isPrefix_of_le le_rfl hk).isInfix⟩
private lemma mem_lengthTwoSubwords_iff_exists_index {α : Type*} {u w : List α} :
    w ∈ lengthTwoSubwords u ↔
      ∃ i : ℕ, ∃ hi : i + 2 ≤ u.length, w = [u[i]'(by omega), u[i + 1]'(by omega)] := by
  rw [mem_lengthTwoSubwords_iff]; constructor
  · rintro ⟨hlen, s, t, hst⟩
    refine ⟨s.length, by rw [← hst]; simp [hlen], List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_⟩
    have hj' : j < 2 := by simpa [hlen] using hj
    have hget : u[s.length + j]'(by rw [← hst]; simp [hlen]; omega) = w[j] := by
      simp [← hst, List.getElem_append_right, List.getElem_append_left, hlen, hj']
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simpa using hget.symm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨rfl, u.take i, u.drop (i + 2), List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    by_cases h1 : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · by_cases h2 : j < i + 2
      · have hi_le : i ≤ u.length := by omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        rcases show j = i ∨ j = i + 1 by omega with rfl | rfl <;> simp [hi_le]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]; congr 1; simp; omega
private lemma lengthTwoSubwords_expandWord {α : Type*} (φ : UniformMorphism 2 α) {u : List α}
    (hu : 2 ≤ u.length) :
    lengthTwoSubwords (φ.expandWord u) =
      ⋃ v ∈ lengthTwoSubwords u, lengthTwoSubwords (φ.expandWord v) := by
  ext w; simp only [Set.mem_iUnion, exists_prop]; constructor
  · intro hw; obtain ⟨p, hp, rfl⟩ := mem_lengthTwoSubwords_iff_exists_index.mp hw
    rw [UniformMorphism.length_expandWord] at hp
    have h2 : ∀ q, (2 * q) / 2 = q ∧ (2 * q) % 2 = 0 ∧ (2 * q + 1) / 2 = q ∧ (2 * q + 1) % 2 = 1 :=
      fun q ↦ by omega
    have mk := @mem_lengthTwoSubwords_iff_exists_index α
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hpair : [(φ.expandWord u)[p], (φ.expandWord u)[p + 1]] =
          [φ.block (u[q]'(by omega)) 0, φ.block (u[q]'(by omega)) 1] := by
        simp only [UniformMorphism.getElem_expandWord, show p = 2 * q by omega, (h2 q).1,
          (h2 q).2.1, (h2 q).2.2.1, (h2 q).2.2.2]; rfl
      by_cases hq1 : q + 1 < u.length
      · exact ⟨[u[q]'(by omega), u[q + 1]'hq1], mk.mpr ⟨q, by omega, rfl⟩,
          mk.mpr ⟨0, by simp, by rw [hpair]; simp only [UniformMorphism.getElem_expandWord]; rfl⟩⟩
      · exact ⟨[u[q - 1]'(by omega), u[q]'(by omega)],
          mk.mpr ⟨q - 1, by omega, by simp [show q - 1 + 1 = q by omega]⟩,
          mk.mpr ⟨2, by simp, by rw [hpair]; simp only [UniformMorphism.getElem_expandWord]; rfl⟩⟩
    · refine ⟨[u[q]'(by omega), u[q + 1]'(by omega)], mk.mpr ⟨q, by omega, rfl⟩,
        mk.mpr ⟨1, by simp, ?_⟩⟩
      simp only [UniformMorphism.getElem_expandWord, hq, (h2 q).2.2.1, (h2 q).2.2.2,
        show 2 * q + 1 + 1 = 2 * (q + 1) by ring, (h2 (q + 1)).1, (h2 (q + 1)).2.1]; rfl
  · rintro ⟨v, ⟨_, s, t, rfl⟩, ⟨hw_len, hw_inf⟩⟩
    exact ⟨hw_len, hw_inf.trans ⟨φ.expandWord s, φ.expandWord t, by
      simp [UniformMorphism.expandWord_append]⟩⟩
/-- The length-$2$ subwords of the fixed point `φ.fixedPoint a₀` equal $\bigcup_{k \ge 1} S_k$. -/
theorem oneSidedLanguageOfLength_two_fixedPoint_eq_iUnion {α : Type*} {φ : UniformMorphism 2 α}
    {a₀ : α} (hφ : φ.IsProlongable a₀) :
    InfiniteWord.oneSidedLanguageOfLength (φ.fixedPoint a₀) 2 =
      ⋃ k : ℕ, iterLengthTwoSubwords φ a₀ (k + 1) := by
  ext w; simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, infSlice_two, Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, mem_lengthTwoSubwords_iff_exists_index.mpr ⟨i, by
      rw [UniformMorphism.length_iterWord]; have := Nat.lt_two_pow_self (n := i + 1); rw [pow_succ']
      omega, by simp [← hi, hφ.getElem_iterWord le_rfl]⟩⟩, fun ⟨k, hw⟩ ↦ by
    obtain ⟨i, _, rfl⟩ := mem_lengthTwoSubwords_iff_exists_index.mp hw
    exact ⟨i, by simp [hφ.getElem_iterWord le_rfl]⟩⟩
/-- Stabilization criterion: if $S_{K + 1} = S_K$ for some $K \ge 1$, then
$\mathrm{Sub}_2(\mathbf{a}) = S_K$. -/
theorem oneSidedLanguageOfLength_two_fixedPoint_eq_of_succ_eq {α : Type*}
    {φ : UniformMorphism 2 α} {a₀ : α} (hφ : φ.IsProlongable a₀) {K : ℕ} (hK : 1 ≤ K)
    (heq : iterLengthTwoSubwords φ a₀ (K + 1) = iterLengthTwoSubwords φ a₀ K) :
    InfiniteWord.oneSidedLanguageOfLength (φ.fixedPoint a₀) 2 = iterLengthTwoSubwords φ a₀ K := by
  have hstep : ∀ m ≥ 1, iterLengthTwoSubwords φ a₀ (m + 1) =
      ⋃ v ∈ iterLengthTwoSubwords φ a₀ m, lengthTwoSubwords (φ.expandWord v) := fun m hm ↦ by
    have h2m : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right Nat.zero_lt_two hm)
    rw [iterLengthTwoSubwords_def, UniformMorphism.iterWord_succ,
      lengthTwoSubwords_expandWord φ (by rw [UniformMorphism.length_iterWord]; exact h2m),
      iterLengthTwoSubwords_def]
  have hconst : ∀ n : ℕ, iterLengthTwoSubwords φ a₀ (K + n) = iterLengthTwoSubwords φ a₀ K := by
    intro n; induction n with | zero => rfl | succ n ih =>
      rw [show K + (n + 1) = (K + n) + 1 by omega, hstep _ (by omega), ih, ← hstep K hK, heq]
  rw [oneSidedLanguageOfLength_two_fixedPoint_eq_iUnion hφ]; ext w; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hw ↦ ⟨K - 1, by rwa [show K - 1 + 1 = K by omega]⟩⟩
  rcases le_or_gt (k + 1) K with hle | hgt
  · exact iterLengthTwoSubwords_mono hφ hle hk
  · rw [show k + 1 = K + (k + 1 - K) by omega, hconst] at hk; exact hk
/-- Termination of $\mathrm{Sub}_2$ stabilization: over any finite alphabet `α`, there exists
$K \ge 1$ with $S_{K + 1} = S_K$ and $\mathrm{Sub}_2(\mathbf{a}) = S_K$. -/
theorem exists_iterLengthTwoSubwords_succ_eq {α : Type*} [Finite α] {φ : UniformMorphism 2 α}
    {a₀ : α} (hφ : φ.IsProlongable a₀) :
    ∃ K : ℕ, 1 ≤ K ∧ iterLengthTwoSubwords φ a₀ (K + 1) = iterLengthTwoSubwords φ a₀ K ∧
      InfiniteWord.oneSidedLanguageOfLength (φ.fixedPoint a₀) 2 =
        iterLengthTwoSubwords φ a₀ K := by
  let U : Set (List α) := Set.range fun p : α × α ↦ [p.1, p.2]
  have hU_fin : U.Finite := Set.finite_range _
  have hsub : ∀ k, iterLengthTwoSubwords φ a₀ k ⊆ U := fun k w ⟨hlen, _⟩ ↦ by
    rcases w with _ | ⟨a, _ | ⟨b, _ | ws⟩⟩ <;> simp at hlen
    exact ⟨(a, b), rfl⟩
  by_contra! hall
  have hstrict : ∀ k ≥ 1,
      (iterLengthTwoSubwords φ a₀ k).ncard + 1 ≤ (iterLengthTwoSubwords φ a₀ (k + 1)).ncard :=
    fun k hk ↦ Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr
      ⟨iterLengthTwoSubwords_mono hφ (Nat.le_succ k), fun heq ↦ hall k hk heq.symm
        (oneSidedLanguageOfLength_two_fixedPoint_eq_of_succ_eq hφ hk heq.symm)⟩)
      (hU_fin.subset (hsub (k + 1)))
  have hgrow : ∀ n : ℕ, n ≤ (iterLengthTwoSubwords φ a₀ (n + 1)).ncard := fun n ↦ by
    induction n with | zero => exact Nat.zero_le _ | succ n ih =>
      exact (Nat.add_le_add_right ih 1).trans (hstrict (n + 1) (by omega))
  have := Set.ncard_le_ncard (hsub (U.ncard + 1 + 1)) hU_fin; have := hgrow (U.ncard + 1); omega

/-! ### 4. All-Zero Patterns $v = 0^i$ ($i \ge 1$) -/

private lemma patternCount_replicate_false_eq {i : ℕ} (n : ℕ) :
    patternCount (List.replicate i false) n =
      InfiniteWord.wordOccurrenceCount (List.replicate i false) (binExpansion n) := by
  rw [patternCount_def, ite_eq_right_iff.mpr fun h ↦ by simp at h]
private lemma head_replicate_false_ne_true {i : ℕ} (hi : 1 ≤ i) :
    (List.replicate i false).head (List.ne_nil_of_length_pos (by simp; omega)) ≠ true := by
  cases i with | zero => omega | succ i => simp [List.replicate_succ]
private lemma patternCount_replicate_false_lt_two_pow {i j : ℕ} (hi : 1 ≤ i)
    (hj : j < 2 ^ (i - 1)) : patternCount (List.replicate i false) j = 0 := by
  rw [patternCount_replicate_false_eq]; refine wordOccurrenceCount_eq_zero_of_lt ?_
  rw [length_binExpansion, List.length_replicate]; rcases eq_or_ne j 0 with rfl | hj0
  · simp [binLength_zero]; omega
  · by_contra! hge; have := two_pow_pred_le_of_pos (Nat.pos_of_ne_zero hj0)
    have := Nat.pow_le_pow_right Nat.zero_lt_two (show i - 1 ≤ binLength j - 1 by omega); omega
private lemma patternCount_replicate_false_one_block {i j : ℕ} (hi : 1 ≤ i)
    (hj : j < 2 ^ (i - 1)) : patternCount (List.replicate i false) (2 ^ (i - 1) + j) = 0 := by
  rw [patternCount_replicate_false_eq, show 2 ^ (i - 1) + j = 2 ^ (i - 1) * 1 + j by ring,
    binExpansion_two_pow_mul_add Nat.zero_lt_one hj, binExpansion_one,
    show [true] ++ paddedBinWord (i - 1) j = List.replicate 1 true ++ paddedBinWord (i - 1) j
      from rfl, wordOccurrenceCount_replicate_ne_head_append _ (head_replicate_false_ne_true hi)]
  exact wordOccurrenceCount_eq_zero_of_lt (by simp; omega)
/-- Explicit formula $G_{0^i}(0) = 0^{2^{i - 1}}$ for $i \ge 1$. -/
theorem patternBlock_replicate_false_zero_eq {i : ℕ} (hi : 1 ≤ i) :
    patternBlock (List.replicate i false) 0 = List.replicate (2 ^ (i - 1)) false :=
  List.ext_getElem (by simp) fun j hj _ ↦ by
    simp [getElem_patternBlock, patternWord_def,
      patternCount_replicate_false_lt_two_pow hi (by simpa using hj)]
/-- For all-zero patterns $v = 0^i$ ($i \ge 1$), $G_{0^i}(0) = G_{0^i}(1)$. -/
theorem patternBlock_replicate_false_zero_eq_one {i : ℕ} (hi : 1 ≤ i) :
    patternBlock (List.replicate i false) 0 = patternBlock (List.replicate i false) 1 := by
  rw [patternBlock_replicate_false_zero_eq hi]
  exact List.ext_getElem (by simp) fun j hj _ ↦ by
    simp [getElem_patternBlock, patternWord_def,
      patternCount_replicate_false_one_block hi (by simpa using hj)]
private lemma patternCount_replicate_false_two_pow {i : ℕ} (hi : 1 ≤ i) :
    patternCount (List.replicate i false) (2 ^ i) = 1 := by
  have hne : List.replicate i false ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  rw [patternCount_replicate_false_eq, binExpansion_two_pow,
    show true :: List.replicate i false = List.replicate 1 true ++ List.replicate i false from rfl,
    wordOccurrenceCount_replicate_ne_head_append hne (head_replicate_false_ne_true hi),
    wordOccurrenceCount_self hne]
/-- For all-zero patterns $v = 0^i$ ($i \ge 1$), $G_{0^i}(0) \ne G_{0^i}(2)$ even though
$G_{0^i}(0) = G_{0^i}(1)$, showing no $2$-uniform substitution on $\Sigma_{0^i}$ alone generates
$\mathbf{G}_{0^i}$. -/
theorem patternBlock_replicate_false_zero_ne_two {i : ℕ} (hi : 1 ≤ i) :
    patternBlock (List.replicate i false) 0 ≠ patternBlock (List.replicate i false) 2 := by
  intro heq; have h0 := congrArg (·[0]?) heq
  have hne : List.replicate i false ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_patternBlock, getElem_patternBlock, List.length_replicate, mul_zero, add_zero, add_zero,
    show 2 ^ (i - 1) * 2 = 2 ^ i by conv_rhs => rw [← Nat.sub_add_cancel hi, pow_succ],
    patternWord_zero hne, patternWord_def, patternCount_replicate_false_two_pow hi] at h0
  simp at h0
private lemma wordOccurrenceCount_replicate_false_true_mid {i : ℕ} (hi : 1 ≤ i) (u w : List Bool) :
    InfiniteWord.wordOccurrenceCount (List.replicate i false) (u ++ [true] ++ w) =
      InfiniteWord.wordOccurrenceCount (List.replicate i false) u +
        InfiniteWord.wordOccurrenceCount (List.replicate i false) w := by
  set v := List.replicate i false
  have hne : v ≠ [] := List.ne_nil_of_length_pos (by simp [v]; omega)
  rw [List.append_assoc, InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, List.length_append, Finset.sum_range_add]
  have hright : ∑ p ∈ Finset.range ([true] ++ w).length,
      (if u.length + p + v.length ≤ u.length + ([true] ++ w).length ∧
          ((u ++ ([true] ++ w)).drop (u.length + p)).take v.length = v then 1 else 0) =
      InfiniteWord.wordOccurrenceCount v w := by
    rw [← wordOccurrenceCount_replicate_ne_head_append hne (head_replicate_false_ne_true hi) 1 w,
      InfiniteWord.wordOccurrenceCount_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [drop_append_add]; simp [Nat.add_assoc]
  rw [hright]; congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_lt : p < u.length := Finset.mem_range.mp hp
  have hiff : (p + i ≤ u.length + (1 + w.length) ∧ ((u ++ ([true] ++ w)).drop p).take i = v) ↔
      (p + i ≤ u.length ∧ (u.drop p).take i = v) := by
    refine ⟨fun ⟨_, htake⟩ ↦ ?_, fun ⟨hle, htake⟩ ↦ ⟨by omega, by
      rwa [List.drop_append_of_le_length hp_lt.le, List.take_append_of_le_length (by simp; omega)]⟩⟩
    have hle : p + i ≤ u.length := by
      by_contra! hgt; have hget := congrArg (·[u.length - p]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show p + (u.length - p) = u.length by omega, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_replicate] at hget
      simp [show u.length - p < i by omega] at hget
    exact ⟨hle, by rwa [List.drop_append_of_le_length hp_lt.le,
      List.take_append_of_le_length (by simp; omega)] at htake⟩
  simp only [v, List.length_replicate, List.length_append, List.length_singleton, hiff]
private lemma patternCount_replicate_false_block_pos {i m l j : ℕ} (hi : 2 ≤ i) (hm : 0 < m)
    (hl0 : 0 < l) (hl : l < 2 ^ (i - 1)) (hj : j < 2 ^ (i - 1)) :
    patternCount (List.replicate i false) (2 ^ (i - 1) * (2 ^ (i - 1) * m + l) + j) =
      patternCount (List.replicate i false) (2 ^ (i - 1) * m + l) +
        patternCount (List.replicate i false) (2 ^ (i - 1) * l + j) := by
  set k := i - 1
  rw [patternCount_replicate_false_eq, patternCount_replicate_false_eq,
    patternCount_replicate_false_eq, binExpansion_two_pow_mul_add (by positivity) hj,
    binExpansion_two_pow_mul_add hm hl, binExpansion_two_pow_mul_add hl0 hj,
    wordOccurrenceCount_append_mid_of_length_eq (by simpa using hi) (by simp [k])]
  congr 1; rw [paddedBinWord_eq_replicate_append_binExpansion hl, length_binExpansion,
    List.append_assoc]
  have hhead := head?_binExpansion_of_pos hl0
  cases hbl : binExpansion l with
  | nil => simp [hbl] at hhead
  | cons b bs =>
    simp only [hbl, List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have h1 := wordOccurrenceCount_replicate_false_true_mid (by omega : 1 ≤ i)
      (List.replicate (k - binLength l) false) (bs ++ paddedBinWord k j)
    have h2 := wordOccurrenceCount_replicate_false_true_mid (by omega : 1 ≤ i)
      [] (bs ++ paddedBinWord k j)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at h1 h2
    rw [List.cons_append, h1, h2,
      wordOccurrenceCount_eq_zero_of_lt (w := List.replicate (k - binLength l) false)
        (by simp [k]; omega), wordOccurrenceCount_eq_zero_of_lt (w := []) (by simp; omega)]
private lemma patternCount_replicate_false_block_zero {i m j : ℕ} (hi : 2 ≤ i) (hm : 0 < m)
    (hj : j < 2 ^ (i - 1)) :
    patternCount (List.replicate i false) (2 ^ (i - 1) * (2 ^ (i - 1) * m) + j) =
      patternCount (List.replicate i false) (2 ^ (i - 1) * m) +
        patternCount (List.replicate i false) (2 ^ (i - 1) * 2 ^ (i - 1) + j) := by
  set k := i - 1
  rw [patternCount_replicate_false_eq, patternCount_replicate_false_eq,
    patternCount_replicate_false_eq, binExpansion_two_pow_mul_add (by positivity) hj,
    show binExpansion (2 ^ k * m) = binExpansion m ++ paddedBinWord k 0 by
      simpa using binExpansion_two_pow_mul_add hm (by positivity : 0 < 2 ^ k),
    show binExpansion (2 ^ k * 2 ^ k + j) = [true] ++ paddedBinWord k 0 ++ paddedBinWord k j by
      rw [binExpansion_two_pow_mul_add (by positivity) hj, binExpansion_two_pow, paddedBinWord_zero]
      simp, wordOccurrenceCount_append_mid_of_length_eq (by simpa using hi) (by simp [k])]
  congr 1; simpa [List.append_assoc] using (wordOccurrenceCount_replicate_ne_head_append
    (List.ne_nil_of_length_pos (by simp; omega)) (head_replicate_false_ne_true (by omega))
    1 (paddedBinWord k 0 ++ paddedBinWord k j)).symm
private lemma patternCount_replicate_false_witness {i j : ℕ} (hi : 2 ≤ i) (hj : j < 2 ^ (i - 1)) :
    patternCount (List.replicate i false) (2 ^ (i - 1) * (2 ^ (i + 1) + 1) + j) = 1 := by
  have hne : List.replicate i false ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  rw [patternCount_replicate_false_eq, binExpansion_two_pow_mul_add (by positivity) hj,
    show binExpansion (2 ^ (i + 1) + 1) = [true] ++ List.replicate i false ++ [true] by
      rw [show 2 ^ (i + 1) + 1 = 2 * 2 ^ i + 1 by rw [pow_succ'], binExpansion_two_mul_add_one,
        binExpansion_two_pow]; rfl,
    wordOccurrenceCount_replicate_false_true_mid (by omega : 1 ≤ i),
    wordOccurrenceCount_eq_zero_of_lt (w := paddedBinWord (i - 1) j) (by simp; omega), add_zero,
    show [true] ++ List.replicate i false =
      List.replicate 1 true ++ List.replicate i false from rfl,
    wordOccurrenceCount_replicate_ne_head_append hne (head_replicate_false_ne_true (by omega)),
    wordOccurrenceCount_self hne]
private lemma patternBlock_eq_of_count_add {v : List Bool} {n l : ℕ}
    (hcnt : ∀ j < 2 ^ (v.length - 1), patternCount v (2 ^ (v.length - 1) * n + j) =
      patternCount v n + patternCount v (2 ^ (v.length - 1) * l + j)) :
    patternBlock v n = if patternWord v n then bitNotWord (patternBlock v l)
      else patternBlock v l := by
  refine List.ext_getElem (by split_ifs <;> simp) fun j hj _ ↦ ?_
  have hj' : j < 2 ^ (v.length - 1) := by simpa using hj
  split_ifs with hpar <;>
    simp only [getElem_bitNotWord, getElem_patternBlock, patternWord_def, hcnt j hj',
      decide_mod_two_add] <;> rw [patternWord_def] at hpar
  · rw [hpar]; simp
  · rw [Bool.eq_false_iff.mpr hpar]; simp
/-- For $v = 0^i$ ($i \ge 1$), the block alphabet is
$\Sigma_{0^i} = \{G_{0^i}(l), \overline{G_{0^i}(l)} : 0 \le l \le 2^{i - 1}\}$. -/
theorem patternBlockAlphabet_replicate_false {i : ℕ} (hi : 1 ≤ i) :
    patternBlockAlphabet (List.replicate i false) =
      {G | ∃ l ≤ 2 ^ (i - 1), G = patternBlock (List.replicate i false) l ∨
        G = bitNotWord (patternBlock (List.replicate i false) l)} := by
  set k := i - 1; rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [List.replicate_one]
    have hblk1 : ∀ m, patternBlock [false] m = [patternWord [false] m] := fun _ ↦ by
      simp [patternBlock_def]
    have h0 : patternWord [false] 0 = false := patternWord_zero (by decide)
    have h1 : patternWord [false] 1 = false := by
      have hc := patternCount_replicate_false_one_block (i := 1) (j := 0) le_rfl (by decide)
      norm_num at hc; rw [patternWord_def, hc]; rfl
    have h2 : patternWord [false] 2 = true := by
      rw [patternWord_def, show [false] = List.replicate 1 false from rfl,
        show (2 : ℕ) = 2 ^ 1 from rfl, patternCount_replicate_false_two_pow le_rfl]; rfl
    ext G; simp only [mem_patternBlockAlphabet_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨n, rfl⟩; refine ⟨0, by simp, ?_⟩
      rw [hblk1 n, hblk1 0, h0]; cases patternWord [false] n <;> simp
    · rintro ⟨l, hl, rfl | rfl⟩
      · exact ⟨l, rfl⟩
      · refine ⟨2, ?_⟩; rw [hblk1 2, hblk1 l, h2]
        rcases show l = 0 ∨ l = 1 by norm_num at hl; omega with rfl | rfl <;> simp [h0, h1]
  · set v := List.replicate i false
    have hblk_zero : ∀ m > 0, patternBlock v (2 ^ k * m) =
        if patternWord v (2 ^ k * m) then bitNotWord (patternBlock v (2 ^ k))
          else patternBlock v (2 ^ k) := fun m hm ↦
      patternBlock_eq_of_count_add fun j hj ↦ by
        simpa [v, k] using patternCount_replicate_false_block_zero hi2 hm (by simpa [v] using hj)
    have hblk_pos : ∀ m l, 0 < m → 0 < l → l < 2 ^ k → patternBlock v (2 ^ k * m + l) =
        if patternWord v (2 ^ k * m + l) then bitNotWord (patternBlock v l)
          else patternBlock v l := fun m l hm hl0 hl ↦
      patternBlock_eq_of_count_add fun j hj ↦ by
        simpa [v, k] using patternCount_replicate_false_block_pos hi2 hm hl0 hl
          (by simpa [v] using hj)
    ext G; simp only [mem_patternBlockAlphabet_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨n, rfl⟩; set m := n / 2 ^ k; set l := n % 2 ^ k
      have hl : l < 2 ^ k := Nat.mod_lt n (by positivity)
      have hn_eq : n = 2 ^ k * m + l := (Nat.div_add_mod n (2 ^ k)).symm
      rcases eq_or_ne m 0 with hm0 | hm0
      · exact ⟨l, hl.le, Or.inl (by rw [hn_eq, hm0, mul_zero, zero_add])⟩
      · rcases eq_or_ne l 0 with hl0 | hl0
        · have hblk := hblk_zero m (Nat.pos_of_ne_zero hm0)
          rw [show 2 ^ k * m = n by omega] at hblk
          refine ⟨2 ^ k, le_rfl, ?_⟩; split_ifs at hblk <;> [exact Or.inr hblk; exact Or.inl hblk]
        · have hblk := hblk_pos m l (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hl0) hl
          rw [← hn_eq] at hblk
          refine ⟨l, hl.le, ?_⟩; split_ifs at hblk <;> [exact Or.inr hblk; exact Or.inl hblk]
    · rintro ⟨l, hl, rfl | rfl⟩
      · exact ⟨l, rfl⟩
      · rcases eq_or_ne l 0 with rfl | hl0
        · refine ⟨2 ^ (i + 1) + 1, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
          have hj' : j < 2 ^ (i - 1) := by simpa [v] using hj
          simp only [v, getElem_bitNotWord, getElem_patternBlock, List.length_replicate, mul_zero,
            zero_add, patternWord_def, patternCount_replicate_false_witness hi2 hj',
            patternCount_replicate_false_lt_two_pow hi hj']; rfl
        · rcases eq_or_lt_of_le hl with rfl | hl_lt
          · have h2i : 2 ^ k * 2 = 2 ^ i := by conv_rhs => rw [← Nat.sub_add_cancel hi, pow_succ]
            exact ⟨2 ^ i, by simpa [v, h2i, patternWord_def,
              patternCount_replicate_false_two_pow hi] using hblk_zero 2 Nat.zero_lt_two⟩
          · have hcnt := patternCount_replicate_false_witness hi2 hl_lt
            have h := hblk_pos (2 ^ (i + 1) + 1) l (by positivity) (Nat.pos_of_ne_zero hl0) hl_lt
            exact ⟨2 ^ k * (2 ^ (i + 1) + 1) + l, by simpa [v, patternWord_def, k, hcnt] using h⟩
/-- For $v = 0^i$ ($i \ge 1$), $\Sigma_{0^i}$ is closed under bitwise negation. -/
theorem bitNotWord_mem_patternBlockAlphabet_replicate_false {i : ℕ} (hi : 1 ≤ i) {G : List Bool}
    (hG : G ∈ patternBlockAlphabet (List.replicate i false)) :
    bitNotWord G ∈ patternBlockAlphabet (List.replicate i false) := by
  rw [patternBlockAlphabet_replicate_false hi] at hG ⊢
  rcases hG with ⟨l, hl, rfl | rfl⟩
  · exact ⟨l, hl, Or.inr rfl⟩
  · exact ⟨l, hl, Or.inl (bitNotWord_bitNotWord _)⟩
/-- Bitwise negation on `patternBlockAlphabet (List.replicate i false)` for $i \ge 1$. -/
def bitNotZeroBlock {i : ℕ} (hi : 1 ≤ i) (G : patternBlockAlphabet (List.replicate i false)) :
    patternBlockAlphabet (List.replicate i false) :=
  ⟨bitNotWord G.1, bitNotWord_mem_patternBlockAlphabet_replicate_false hi G.2⟩
theorem bitNotZeroBlock_def {i : ℕ} (hi : 1 ≤ i)
    (G : patternBlockAlphabet (List.replicate i false)) : bitNotZeroBlock hi G =
      ⟨bitNotWord G.1, bitNotWord_mem_patternBlockAlphabet_replicate_false hi G.2⟩ := by rfl
@[simp, grind =] theorem val_bitNotZeroBlock {i : ℕ} (hi : 1 ≤ i)
    (G : patternBlockAlphabet (List.replicate i false)) :
    (bitNotZeroBlock hi G).1 = bitNotWord G.1 := by rfl
@[simp, grind =] theorem bitNotZeroBlock_bitNotZeroBlock {i : ℕ} (hi : 1 ≤ i)
    (G : patternBlockAlphabet (List.replicate i false)) :
    bitNotZeroBlock hi (bitNotZeroBlock hi G) = G := Subtype.ext (bitNotWord_bitNotWord G.1)
private lemma patternCount_replicate_false_two_mul_add {i n j : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n)
    (hj : j < 2 ^ (i - 1)) (b : Bool) :
    patternCount (List.replicate i false) (2 * (2 ^ (i - 1) * n + j) + b.toNat) =
      patternCount (List.replicate i false) (2 ^ (i - 1) * n + j) +
        if j = 0 ∧ b = false then 1 else 0 := by
  set k := i - 1; set m := 2 ^ k * n + j
  have hne : List.replicate i false ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hbin_m : binExpansion m = binExpansion n ++ paddedBinWord k j :=
    binExpansion_two_pow_mul_add hn hj
  rw [patternCount_replicate_false_eq, patternCount_replicate_false_eq,
    binExpansion_two_mul_add_toNat (by positivity) b, wordOccurrenceCount_snoc hne]
  congr 1; refine if_congr ?_ rfl rfl
  rw [isSuffix_snoc_iff hne (by rw [hbin_m]; simp; omega), List.length_replicate,
    show (binExpansion m).drop ((binExpansion m).length - k) = paddedBinWord k j by
      rw [hbin_m, List.length_append, length_paddedBinWord, Nat.add_sub_cancel]
      exact drop_append_left_eq _ _]
  constructor
  · intro heq; have hlast := congrArg List.getLast? heq
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      show (List.replicate i false).getLast? = some false by
        cases i with | zero => omega | succ i => simp [List.replicate_succ']] at hlast
    have hpad : paddedBinWord k j = List.replicate k false := by
      simpa [List.take_left' (length_paddedBinWord k j), List.take_replicate,
        Nat.min_eq_left (show k ≤ i by omega)] using congrArg (List.take k) heq.symm
    have hj0 := congrArg binWordVal hpad
    rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hj, binWordVal_replicate_false] at hj0
    exact ⟨hj0, by simpa using hlast.symm⟩
  · rintro ⟨rfl, rfl⟩; rw [paddedBinWord_zero, ← List.replicate_succ', show k + 1 = i by omega]
/-- Explicit computable step for the $2$-uniform substitution on $\Sigma_{0^i}$ (flips bit $0$ of
the first output block and doubles every index). -/
def zeroBlockStep (i : ℕ) (G : List Bool) (d : Fin 2) : List Bool :=
  List.ofFn fun r : Fin (2 ^ (i - 1)) ↦
    let idx := d.1 * 2 ^ (i - 1) + r.1; bne (G[idx / 2]?.getD false) (decide (idx = 0))
theorem zeroBlockStep_def (i G d) : zeroBlockStep i G d = List.ofFn fun r : Fin (2 ^ (i - 1)) ↦
    let idx := d.1 * 2 ^ (i - 1) + r.1; bne (G[idx / 2]?.getD false) (decide (idx = 0)) := by rfl
private lemma zeroBlockStep_patternBlock {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) (d : Fin 2) :
    zeroBlockStep i (patternBlock (List.replicate i false) n) d =
      patternBlock (List.replicate i false) (2 * n + d.1) := by
  set k := i - 1; refine List.ext_getElem (by simp [zeroBlockStep]) fun r hr _ ↦ ?_
  have hj_lt := idx_div_two_lt (by simpa [zeroBlockStep, k] using hr) d
  simp only [zeroBlockStep, List.getElem_ofFn, getElem_patternBlock, List.length_replicate]
  rw [List.getElem?_eq_getElem (by simpa [k] using hj_lt), Option.getD_some, getElem_patternBlock,
    List.length_replicate, block_arg_eq k n r d, patternWord_def, patternWord_def,
    patternCount_replicate_false_two_mul_add hi hn hj_lt, decide_mod_two_add (patternCount _ _)]
  set idx := d.1 * 2 ^ k + r
  have hiff : idx = 0 ↔ idx / 2 = 0 ∧ decide (idx % 2 = 1) = false := by
    simp only [decide_eq_false_iff_not]; omega
  exact congrArg (bne _) ((decide_eq_decide.mpr hiff).trans (decide_ite_mod_two _))
private lemma zeroBlockStep_bitNotWord (i : ℕ) {G : List Bool} (hG : G.length = 2 ^ (i - 1))
    (d : Fin 2) : zeroBlockStep i (bitNotWord G) d = bitNotWord (zeroBlockStep i G d) :=
  ofFn_bne_bitNotWord hG d fun idx ↦ decide (idx = 0)
/-- The $2$-uniform substitution $\gamma_{0^i}$ on $\Sigma_{0^i} \cup \{X\}$ (`none` = $X$). -/
def zeroPatternBlockMorphism (i : ℕ) (hi : 1 ≤ i) :
    UniformMorphism 2 (Option (patternBlockAlphabet (List.replicate i false))) where
  block x d := match x with
    | none => if d.1 = 0 then none else some (patternBlockElem (List.replicate i false) 1)
    | some G => some ⟨zeroBlockStep i G.1 d, mem_patternBlockAlphabet_iff.mpr <| by
        obtain ⟨n, hn⟩ := mem_patternBlockAlphabet_iff.mp G.2
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [patternBlock_replicate_false_zero_eq_one hi] at hn
          exact ⟨2 * 1 + d.1, by rw [← hn, zeroBlockStep_patternBlock hi le_rfl d]⟩
        · exact ⟨2 * n + d.1, by
            rw [← hn, zeroBlockStep_patternBlock hi (Nat.pos_of_ne_zero hn0) d]⟩⟩
/-- Substitution rule on the auxiliary symbol: $\gamma_{0^i}(X) = X \, G_{0^i}(1)$. -/
@[simp, grind =] theorem zeroPatternBlockMorphism_wordBlock_none {i : ℕ} (hi : 1 ≤ i) :
    (zeroPatternBlockMorphism i hi).wordBlock none =
      [none, some (patternBlockElem (List.replicate i false) 1)] := by
  rw [UniformMorphism.wordBlock_def]; simp [List.finRange_succ, zeroPatternBlockMorphism]
/-- Substitution rule $\gamma_{0^i}(G_{0^i}(n)) = G_{0^i}(2n) \, G_{0^i}(2n + 1)$ for $n \ge 1$. -/
theorem zeroPatternBlockMorphism_wordBlock_some_patternBlockElem {i n : ℕ} (hi : 1 ≤ i)
    (hn : 1 ≤ n) :
    (zeroPatternBlockMorphism i hi).wordBlock (some (patternBlockElem (List.replicate i false) n)) =
      [some (patternBlockElem (List.replicate i false) (2 * n)),
       some (patternBlockElem (List.replicate i false) (2 * n + 1))] := by
  rw [UniformMorphism.wordBlock_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    zeroPatternBlockMorphism, List.cons.injEq, Option.some.injEq, and_true]
  exact ⟨Subtype.ext (zeroBlockStep_patternBlock hi hn 0),
    Subtype.ext (zeroBlockStep_patternBlock hi hn 1)⟩
/-- $\gamma_{0^i}$ is prolongable at the auxiliary symbol $X$ (`none`). -/
theorem isProlongable_zeroPatternBlockMorphism {i : ℕ} (hi : 1 ≤ i) :
    (zeroPatternBlockMorphism i hi).IsProlongable none :=
  (UniformMorphism.isProlongable_iff _ _).mpr rfl
/-- Decoding map sending $X \mapsto G_{0^i}(0)$ and $G \mapsto G$. -/
def decodeZeroBlock (i : ℕ) : Option (patternBlockAlphabet (List.replicate i false)) → List Bool
  | none => patternBlock (List.replicate i false) 0 | some G => G.1
theorem decodeZeroBlock_def (i x) : decodeZeroBlock i x = match x with
    | none => patternBlock (List.replicate i false) 0 | some G => G.1 := by rfl
@[simp, grind =] theorem decodeZeroBlock_none (i : ℕ) :
    decodeZeroBlock i none = patternBlock (List.replicate i false) 0 := by rfl
@[simp, grind =] theorem decodeZeroBlock_some (i : ℕ)
    (G : patternBlockAlphabet (List.replicate i false)) : decodeZeroBlock i (some G) = G.1 := by rfl
/-- Fixed point of $\gamma_{0^i}$ at $X$: `none` at $0$ and `some (G_{0^i}(n))` for $n \ge 1$. -/
theorem zeroPatternBlockMorphism_fixedPoint {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    (zeroPatternBlockMorphism i hi).fixedPoint none n =
      if n = 0 then none else some (patternBlockElem (List.replicate i false) n) := by
  let x : ℕ → Option (patternBlockAlphabet (List.replicate i false)) :=
    fun m ↦ if m = 0 then none else some (patternBlockElem (List.replicate i false) m)
  have heq : x = (zeroPatternBlockMorphism i hi).fixedPoint none := by
    rw [(isProlongable_zeroPatternBlockMorphism hi).eq_fixedPoint_iff le_rfl]
    refine ⟨rfl, fun m d ↦ ?_⟩; rcases eq_or_ne m 0 with rfl | hm0
    · rcases d with ⟨_ | _ | d, hd⟩ <;> [simp [x, zeroPatternBlockMorphism];
        simp [x, zeroPatternBlockMorphism]; omega]
    · simp only [x, hm0, show 2 * m + d.1 ≠ 0 by omega, ↓reduceIte, zeroPatternBlockMorphism,
        Option.some.injEq]
      exact Subtype.ext (zeroBlockStep_patternBlock hi (Nat.pos_of_ne_zero hm0) d).symm
  exact (congrFun heq n).symm
/-- Decoding the fixed point of $\gamma_{0^i}$ starting at $X$ yields $n \mapsto G_{0^i}(n)$. -/
@[simp, grind =] theorem decodeZeroBlock_zeroPatternBlockMorphism_fixedPoint {i : ℕ} (hi : 1 ≤ i)
    (n : ℕ) : decodeZeroBlock i ((zeroPatternBlockMorphism i hi).fixedPoint none n) =
      patternBlock (List.replicate i false) n := by
  rw [zeroPatternBlockMorphism_fixedPoint hi n]; split_ifs with h0 <;> [subst h0; skip] <;> rfl
/-- $\gamma_{0^i}(\overline{G}) = \overline{\gamma_{0^i}(G)}$ on $\Sigma_{0^i}$ (letterwise). -/
@[simp, grind =] theorem zeroPatternBlockMorphism_block_some_bitNotZeroBlock {i : ℕ} (hi : 1 ≤ i)
    (G : patternBlockAlphabet (List.replicate i false)) (d : Fin 2) :
    (zeroPatternBlockMorphism i hi).block (some (bitNotZeroBlock hi G)) d =
      ((zeroPatternBlockMorphism i hi).block (some G) d).map (bitNotZeroBlock hi) := by
  obtain ⟨n, hn⟩ := mem_patternBlockAlphabet_iff.mp G.2
  simp only [zeroPatternBlockMorphism, Option.map_some, Option.some.injEq]
  exact Subtype.ext (zeroBlockStep_bitNotWord i (by rw [← hn, length_patternBlock]; simp) d)
/-- $\gamma_{0^i}(\overline{G}) = \overline{\gamma_{0^i}(G)}$ on length-$2$ block words. -/
@[simp, grind =] theorem zeroPatternBlockMorphism_wordBlock_some_bitNotZeroBlock {i : ℕ}
    (hi : 1 ≤ i) (G : patternBlockAlphabet (List.replicate i false)) :
    (zeroPatternBlockMorphism i hi).wordBlock (some (bitNotZeroBlock hi G)) =
      ((zeroPatternBlockMorphism i hi).wordBlock (some G)).map
        (Option.map (bitNotZeroBlock hi)) := by
  rw [UniformMorphism.wordBlock_def, UniformMorphism.wordBlock_def, List.map_map]
  exact List.map_congr_left fun d _ ↦ by simp [Function.comp_apply]

end Papers.arxiv_2204_05287
