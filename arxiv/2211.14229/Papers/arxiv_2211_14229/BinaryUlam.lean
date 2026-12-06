module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Binary Ulam Words, Preliminary Parity Structure, and Zumkeller Numbers

Foundational formalization of binary Ulam words from `arXiv:2211.14229`
(`introduction.tex`, `preliminary-information.tex`, and `parity.tex`, plus the binary
characterization of Zumkeller numbers from `special-cases.tex`). All declarations live in
`namespace Papers.arxiv_2211_14229`.

## Main declarations

* **Binary Ulam set & free-group embedding**: `ulamWords`, `ulamSet`, `toFreeGroup`,
  `toFreeGroup_injective`, `length_eq_of_mem_ulamWords`, `length_pos_of_mem_ulamSet`,
  `mem_ulamSet_iff_mem_ulamWords`, `mem_ulamSet_iff_unique_decomp`,
  `reverse_mem_ulamWords_iff`, `reverse_mem_ulamSet_iff`, `map_not_mem_ulamWords_iff`,
  `map_not_mem_ulamSet_iff`.
* **Run-length words & words with zero or one `1`/`0`**: `wordOfRuns`, `binWord₁`, `binWord₁_def`,
  `binWord₂`, `binWord₂_def`, `replicate_false_mem_ulamSet_iff`,
  `replicate_true_mem_ulamSet_iff`, `binWord₁_mem_ulamSet_iff_odd_choose`,
  `odd_choose_add_iff_forall_testBit`, `binWord₁_mem_ulamSet_iff_land_eq_zero`,
  `binWord₁_mem_ulamSet_iff_forall_testBit`, `replicate_true_append_false_mem_ulamSet_iff`,
  `replicate_true_append_false_mem_ulamSet_iff_land_eq_zero`, `ulam_from_less`.
* **Words with two `1`s & `culam` labelings**: `ulamPairSet`, `oneOneSplits`,
  `distinctOneOneSplits`, `culamCount`, `culam`, `IsNonUlamPrior`, `IsPseudoUlam`,
  `IsProbablyNotUlam`, `binWord₂_decomp_iff`, `mem_ulamSet_binWord₂_iff_update`,
  `culamCount_eq_card_binWord₁`, `distinctOneOneSplits_eq_oneOneSplits_of_ne`.
* **Preliminary bounds & special cases**: `card_oneOneSplits_ne_one_of_add_lt`, `not_too_small`,
  `easy_cases_zero`, `easy_cases_one`.
* **Zumkeller numbers & witnesses**: `IsZumkeller`, `isZumkeller_iff_exists_two_pow_sub`,
  `isZumkeller_cases`, `isZumkeller_five`, `not_isZumkeller_nine`, `not_isZumkeller_zero`,
  `exists_mem_ulamPairSet`.

## Source correspondence

* `introduction.tex`:
  * Binary Ulam set definition (`\UU(n)`, `\UU`) — `ulamWords`, `ulamSet`, `toFreeGroup`,
    `toFreeGroup_injective`, `length_eq_of_mem_ulamWords`, `length_pos_of_mem_ulamSet`,
    `mem_ulamSet_iff_mem_ulamWords`, `mem_ulamSet_iff_unique_decomp`.
  * Reversal and complement symmetries — `reverse_mem_ulamWords_iff`, `reverse_mem_ulamSet_iff`,
    `map_not_mem_ulamWords_iff`, `map_not_mem_ulamSet_iff`.
  * Words with zero `1`s or zero `0`s — `replicate_false_mem_ulamSet_iff`,
    `replicate_true_mem_ulamSet_iff`.
  * Words with one `1` or one `0` — `binWord₁_mem_ulamSet_iff_odd_choose`,
    `binWord₁_mem_ulamSet_iff_land_eq_zero`, `replicate_true_append_false_mem_ulamSet_iff`,
    `replicate_true_append_false_mem_ulamSet_iff_land_eq_zero`.
  * Caveman coloring `\culam[y]` and `\ulam[y]` — `ulamPairSet`, `culamCount`, `culam`,
    `culamCount_eq_card_binWord₁`.
  * Zumkeller number definition — `IsZumkeller`.
* `preliminary-information.tex`:
  * Run-length words `w(x_1, ..., x_n)` — `wordOfRuns`, `binWord₁`, `binWord₂`.
  * `\label{lucas}` — `odd_choose_add_iff_forall_testBit`,
    `binWord₁_mem_ulamSet_iff_forall_testBit`.
  * `\label{easy-cases}` — `easy_cases_zero`, `easy_cases_one`.
  * `\label{not-too-small}` — `not_too_small`.
  * `\label{ulam-from-less}` — `ulam_from_less`.
* `parity.tex`:
  * Slicing decomposition & `\label{types-of-ulam}` — `oneOneSplits`, `distinctOneOneSplits`,
    `IsNonUlamPrior`, `IsPseudoUlam`, `IsProbablyNotUlam`, `binWord₂_decomp_iff`,
    `mem_ulamSet_binWord₂_iff_update`, `distinctOneOneSplits_eq_oneOneSplits_of_ne`.
* `special-cases.tex`:
  * Binary characterization of Zumkeller numbers — `isZumkeller_iff_exists_two_pow_sub`,
    `isZumkeller_cases`.

## Formalization notes

* In `special-cases.tex`, the
  equivalence between Zumkeller numbers (positive integers with at most one `0` in binary) and
  numbers of the form $2^m - 2^k - 1$ for $0 \le k < m$ omits the restriction $2 \le m$: for
  $(m, k) = (1, 0)$, $2^1 - 2^0 - 1 = 0$ is not positive (`not_isZumkeller_zero`). Accordingly,
  `isZumkeller_iff_exists_two_pow_sub` includes the sharp bound `2 ≤ m`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14229

/-! ### Binary Ulam words and free-group embedding -/

/-- The set of binary Ulam words of length `n`: empty at `0`, `{[false], [true]}` at `1`, and
length-`(n + 2)` words uniquely expressible as `p.1 ++ p.2` for distinct shorter Ulam words
`p.1` and `p.2`. -/
def ulamWords : ℕ → Set (List Bool)
  | 0 => ∅
  | 1 => {[false], [true]}
  | n + 2 =>
    {w | w.length = n + 2 ∧
      ∃! p : List Bool × List Bool,
        (∃ i, ∃ (_ : i < n + 2), p.1 ∈ ulamWords i) ∧
        (∃ j, ∃ (_ : j < n + 2), p.2 ∈ ulamWords j) ∧
        p.1 ≠ p.2 ∧ p.1 ++ p.2 = w}

/-- `ulamWords 0` is empty. -/
@[simp] theorem ulamWords_zero : ulamWords 0 = ∅ := by rw [ulamWords]

/-- `ulamWords 1` consists of the two singletons `[false]` and `[true]`. -/
@[simp] theorem ulamWords_one : ulamWords 1 = {[false], [true]} := by rw [ulamWords]

/-- Membership characterization of `ulamWords (n + 2)`. -/
theorem mem_ulamWords_add_two {n : ℕ} {w : List Bool} :
    w ∈ ulamWords (n + 2) ↔
      w.length = n + 2 ∧
        ∃! p : List Bool × List Bool,
          (∃ i < n + 2, p.1 ∈ ulamWords i) ∧
          (∃ j < n + 2, p.2 ∈ ulamWords j) ∧
          p.1 ≠ p.2 ∧ p.1 ++ p.2 = w := by
  rw [ulamWords]; simp only [Set.mem_ofPred_eq, exists_prop]

/-- The binary Ulam set `⋃ n, ulamWords n` of all binary Ulam words. -/
def ulamSet : Set (List Bool) := ⋃ n, ulamWords n

/-- Definitional expansion of `ulamSet`. -/
theorem ulamSet_def : ulamSet = ⋃ n, ulamWords n := rfl

/-- Membership in `ulamSet` means membership in `ulamWords n` for some `n`. -/
theorem mem_ulamSet_iff {w : List Bool} : w ∈ ulamSet ↔ ∃ n, w ∈ ulamWords n := Set.mem_iUnion

/-- Every word in `ulamWords n` has length `n`. -/
theorem length_eq_of_mem_ulamWords {n : ℕ} {w : List Bool} (hw : w ∈ ulamWords n) :
    w.length = n := by
  match n with
  | 0 => rw [ulamWords_zero] at hw; cases hw
  | 1 =>
    simp only [ulamWords_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> rfl
  | _ + 2 => exact (mem_ulamWords_add_two.mp hw).1

/-- Every binary Ulam word has positive length. -/
theorem length_pos_of_mem_ulamSet {w : List Bool} (hw : w ∈ ulamSet) : 0 < w.length := by
  obtain ⟨n, hn⟩ := mem_ulamSet_iff.mp hw
  cases n with
  | zero => rw [ulamWords_zero] at hn; cases hn
  | succ _ => rw [length_eq_of_mem_ulamWords hn]; omega

/-- Membership in `ulamSet` is equivalent to membership in `ulamWords w.length`. -/
theorem mem_ulamSet_iff_mem_ulamWords {w : List Bool} :
    w ∈ ulamSet ↔ w ∈ ulamWords w.length :=
  ⟨fun hw ↦ by obtain ⟨n, hn⟩ := mem_ulamSet_iff.mp hw; rwa [length_eq_of_mem_ulamWords hn],
    fun hw ↦ mem_ulamSet_iff.mpr ⟨w.length, hw⟩⟩

/-- The empty word is not in `ulamSet`. -/
@[simp] theorem nil_not_mem_ulamSet : [] ∉ ulamSet := fun hw ↦ by
  have hlen := length_pos_of_mem_ulamSet hw; simp at hlen

/-- The single-letter word `[false]` is in `ulamSet`. -/
@[simp] theorem singleton_false_mem_ulamSet : [false] ∈ ulamSet :=
  mem_ulamSet_iff.mpr ⟨1, by simp⟩

/-- The single-letter word `[true]` is in `ulamSet`. -/
@[simp] theorem singleton_true_mem_ulamSet : [true] ∈ ulamSet :=
  mem_ulamSet_iff.mpr ⟨1, by simp⟩

/-- A binary word of length `> 1` belongs to `ulamSet` if and only if it is uniquely a
concatenation of two distinct words in `ulamSet`. -/
theorem mem_ulamSet_iff_unique_decomp {w : List Bool} (hw : 1 < w.length) :
    w ∈ ulamSet ↔
      ∃! p : List Bool × List Bool,
        p.1 ∈ ulamSet ∧ p.2 ∈ ulamSet ∧ p.1 ≠ p.2 ∧ p.1 ++ p.2 = w := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ w.length)
  have hlen : w.length = n + 2 := by omega
  rw [mem_ulamSet_iff_mem_ulamWords, hlen, mem_ulamWords_add_two]
  constructor
  · rintro ⟨_, p, hp, huniq⟩
    refine ⟨p, ⟨mem_ulamSet_iff.mpr ⟨_, hp.1.choose_spec.2⟩,
      mem_ulamSet_iff.mpr ⟨_, hp.2.1.choose_spec.2⟩, hp.2.2⟩, fun q hq ↦ huniq q ⟨?_, ?_, hq.2.2⟩⟩
    · obtain ⟨i, hi⟩ := mem_ulamSet_iff.mp hq.1
      have h2 := length_pos_of_mem_ulamSet hq.2.1
      have hs : q.1.length + q.2.length = n + 2 := by rw [← List.length_append, hq.2.2.2, hlen]
      exact ⟨i, by rw [← length_eq_of_mem_ulamWords hi]; omega, hi⟩
    · obtain ⟨j, hj⟩ := mem_ulamSet_iff.mp hq.2.1
      have h1 := length_pos_of_mem_ulamSet hq.1
      have hs : q.1.length + q.2.length = n + 2 := by rw [← List.length_append, hq.2.2.2, hlen]
      exact ⟨j, by rw [← length_eq_of_mem_ulamWords hj]; omega, hj⟩
  · intro ⟨p, hp, huniq⟩
    refine ⟨hlen, p, ⟨?_, ?_, hp.2.2⟩, fun q hq ↦ huniq q ⟨?_, ?_, hq.2.2⟩⟩
    · obtain ⟨i, hi⟩ := mem_ulamSet_iff.mp hp.1
      have h2 := length_pos_of_mem_ulamSet hp.2.1
      have hs : p.1.length + p.2.length = n + 2 := by rw [← List.length_append, hp.2.2.2, hlen]
      exact ⟨i, by rw [← length_eq_of_mem_ulamWords hi]; omega, hi⟩
    · obtain ⟨j, hj⟩ := mem_ulamSet_iff.mp hp.2.1
      have h1 := length_pos_of_mem_ulamSet hp.1
      have hs : p.1.length + p.2.length = n + 2 := by rw [← List.length_append, hp.2.2.2, hlen]
      exact ⟨j, by rw [← length_eq_of_mem_ulamWords hj]; omega, hj⟩
    · obtain ⟨i, _, hi⟩ := hq.1; exact mem_ulamSet_iff.mpr ⟨i, hi⟩
    · obtain ⟨j, _, hj⟩ := hq.2.1; exact mem_ulamSet_iff.mpr ⟨j, hj⟩

private theorem split_params_of_mem_ulamWords {n a b : ℕ} {w p₁ p₂ : List Bool}
    (hw : w.length = n + 2) (ha_mem : p₁ ∈ ulamWords a) (hb_mem : p₂ ∈ ulamWords b)
    (happ : p₁ ++ p₂ = w) :
    0 < a ∧ a < n + 2 ∧ p₁ = w.take a ∧ p₂ = w.drop a ∧ b = n + 2 - a := by
  have hpa := length_eq_of_mem_ulamWords ha_mem
  have hpb := length_eq_of_mem_ulamWords hb_mem
  have hpos1 : 0 < a := by
    by_contra h0; obtain rfl : a = 0 := by omega
    rw [ulamWords_zero] at ha_mem; cases ha_mem
  have hpos2 : 0 < b := by
    by_contra h0; obtain rfl : b = 0 := by omega
    rw [ulamWords_zero] at hb_mem; cases hb_mem
  have hab : a + b = n + 2 := by rw [← hpa, ← hpb, ← List.length_append, happ, hw]
  exact ⟨hpos1, by omega, by rw [← happ, List.take_left' hpa],
    by rw [← happ, List.drop_left' hpa], by omega⟩

/-- Equivalence between `w ∈ ulamWords (n + 2)` and uniqueness among prefix splits. -/
theorem mem_ulamWords_add_two_iff_countP (n : ℕ) (w : List Bool) (f : Fin (n + 2) → Bool)
    (hf : ∀ i, f i = true ↔ 0 < i.val ∧ w.take i.val ∈ ulamWords i.val ∧
      w.drop i.val ∈ ulamWords (n + 2 - i.val) ∧ w.take i.val ≠ w.drop i.val) :
    w ∈ ulamWords (n + 2) ↔ w.length = n + 2 ∧ (List.finRange (n + 2)).countP f = 1 := by
  rw [mem_ulamWords_add_two, List.countP_eq_length_filter]
  refine and_congr_right fun hw ↦ ?_
  have hnodup : ((List.finRange (n + 2)).filter f).Nodup := (List.nodup_finRange _).filter _
  constructor
  · rintro ⟨⟨p₁, p₂⟩, ⟨⟨a, ha, ha_mem⟩, ⟨b, hb, hb_mem⟩, hne, happ⟩, huniq⟩
    obtain ⟨hpos1, _, hp1, hp2, hba⟩ := split_params_of_mem_ulamWords hw ha_mem hb_mem happ
    let ia : Fin (n + 2) := ⟨a, ha⟩
    have hmem_ia : ia ∈ (List.finRange (n + 2)).filter f := List.mem_filter.mpr
      ⟨List.mem_finRange ia, (hf ia).mpr ⟨hpos1, hp1 ▸ ha_mem, hba ▸ hp2 ▸ hb_mem,
        by rw [← hp1, ← hp2]; exact hne⟩⟩
    have hsub : ∀ j ∈ (List.finRange (n + 2)).filter f, j = ia := fun j hj ↦ by
      have hj_true := (hf j).mp (List.mem_filter.mp hj).2
      have hq := huniq (w.take j.val, w.drop j.val)
        ⟨⟨j.val, j.isLt, hj_true.2.1⟩, ⟨n + 2 - j.val, by omega, hj_true.2.2.1⟩,
          hj_true.2.2.2, List.take_append_drop j.val w⟩
      have ht := congrArg (List.length ∘ Prod.fst) hq
      dsimp only [Function.comp_def] at ht
      rw [List.length_take_of_le (by omega), length_eq_of_mem_ulamWords ha_mem] at ht
      exact Fin.ext ht
    cases hfl : (List.finRange (n + 2)).filter f with
    | nil => rw [hfl] at hmem_ia; cases hmem_ia
    | cons x xs =>
      have hx : x = ia := hsub x (hfl ▸ List.mem_cons_self)
      cases xs with
      | nil => simp [hx]
      | cons y _ =>
        have hy : y = ia := hsub y (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hfl, hx, hy] at hnodup; simp at hnodup
  · intro hlen
    obtain ⟨i, hi_eq⟩ := List.length_eq_one_iff.mp hlen
    have hi_spec := (hf i).mp (List.mem_filter.mp (hi_eq ▸ List.mem_cons_self)).2
    refine ⟨(w.take i.val, w.drop i.val), ⟨⟨i.val, i.isLt, hi_spec.2.1⟩,
      ⟨n + 2 - i.val, by omega, hi_spec.2.2.1⟩, hi_spec.2.2.2, List.take_append_drop i.val w⟩, ?_⟩
    rintro ⟨p₁, p₂⟩ ⟨⟨a, ha, ha_mem⟩, ⟨b, hb, hb_mem⟩, hne, happ⟩
    obtain ⟨hpos1, _, hp1, hp2, hba⟩ := split_params_of_mem_ulamWords hw ha_mem hb_mem happ
    have hmem : (⟨a, ha⟩ : Fin (n + 2)) ∈ (List.finRange (n + 2)).filter f := List.mem_filter.mpr
      ⟨List.mem_finRange _, (hf ⟨a, ha⟩).mpr ⟨hpos1, hp1 ▸ ha_mem, hba ▸ hp2 ▸ hb_mem,
        by rw [← hp1, ← hp2]; exact hne⟩⟩
    rw [hi_eq, List.mem_singleton] at hmem
    have haeq : a = i.val := congrArg Fin.val hmem
    exact Prod.ext (hp1.trans (by rw [haeq])) (hp2.trans (by rw [haeq]))

/-- Computable decision procedure for membership in `ulamWords n`. -/
def decidableMemUlamWords : (n : ℕ) → (w : List Bool) → Decidable (w ∈ ulamWords n)
  | 0, _ => isFalse (by simp)
  | 1, w => decidable_of_iff (w = [false] ∨ w = [true]) (by simp)
  | n + 2, w =>
    let dec : ∀ m < n + 2, ∀ u : List Bool, Decidable (u ∈ ulamWords m) :=
      fun m _ u ↦ decidableMemUlamWords m u
    let f : Fin (n + 2) → Bool := fun i ↦
      if h : 0 < i.val then
        let _ := dec i.val i.isLt (w.take i.val)
        let _ := dec (n + 2 - i.val) (by omega) (w.drop i.val)
        decide (w.take i.val ∈ ulamWords i.val ∧
          w.drop i.val ∈ ulamWords (n + 2 - i.val) ∧ w.take i.val ≠ w.drop i.val)
      else false
    have hf : ∀ i, f i = true ↔ 0 < i.val ∧ w.take i.val ∈ ulamWords i.val ∧
        w.drop i.val ∈ ulamWords (n + 2 - i.val) ∧ w.take i.val ≠ w.drop i.val := fun i ↦ by
      dsimp [f]; split_ifs with h
      · let _ := dec i.val i.isLt (w.take i.val)
        let _ := dec (n + 2 - i.val) (by omega) (w.drop i.val)
        simp [h]
      · simp [h]
    decidable_of_iff (w.length = n + 2 ∧ (List.finRange (n + 2)).countP f = 1)
      (mem_ulamWords_add_two_iff_countP n w f hf).symm
termination_by n => n

/-- Computable decidability of `w ∈ ulamWords n`. -/
instance instDecidableMemUlamWords (n : ℕ) : DecidablePred (· ∈ ulamWords n) :=
  decidableMemUlamWords n

/-- Computable decidability of `w ∈ ulamSet`. -/
instance instDecidableMemUlamSet : DecidablePred (· ∈ ulamSet) := fun w ↦
  decidable_of_iff (w ∈ ulamWords w.length) mem_ulamSet_iff_mem_ulamWords.symm

/-- Canonical embedding of binary words `List Bool` into the free group `FreeGroup Bool`. -/
def toFreeGroup (w : List Bool) : FreeGroup Bool := (w.map FreeGroup.of).prod

/-- Definitional expansion of `toFreeGroup`. -/
theorem toFreeGroup_def (w : List Bool) : toFreeGroup w = (w.map FreeGroup.of).prod := rfl

/-- `toFreeGroup` sends concatenation of words to multiplication in `FreeGroup Bool`. -/
@[simp] theorem toFreeGroup_append (w₁ w₂ : List Bool) :
    toFreeGroup (w₁ ++ w₂) = toFreeGroup w₁ * toFreeGroup w₂ := by simp [toFreeGroup]

private theorem toFreeGroup_eq_mk (w : List Bool) :
    toFreeGroup w = FreeGroup.mk (w.map fun b ↦ (b, true)) := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [toFreeGroup_def, List.map_cons, List.prod_cons, ← toFreeGroup_def, ih]; rfl

private theorem isReduced_map_true : ∀ w : List Bool, FreeGroup.IsReduced (w.map fun b ↦ (b, true))
  | [] => by simp
  | [b] => by simp
  | b :: b' :: bs => by
    rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
    exact ⟨fun _ ↦ rfl, isReduced_map_true (b' :: bs)⟩

/-- The canonical embedding `toFreeGroup : List Bool → FreeGroup Bool` is injective. -/
theorem toFreeGroup_injective : Function.Injective toFreeGroup := by
  intro w₁ w₂ h
  rw [toFreeGroup_eq_mk, toFreeGroup_eq_mk, FreeGroup.Red.exact] at h
  obtain ⟨L, h₁, h₂⟩ := h
  rw [(isReduced_map_true w₁).red_iff_eq] at h₁
  rw [(isReduced_map_true w₂).red_iff_eq] at h₂
  have hmap : w₁.map (fun b ↦ (b, true)) = w₂.map (fun b ↦ (b, true)) := by rw [← h₁, h₂]
  simpa [Function.comp_def] using congrArg (List.map Prod.fst) hmap

private theorem reverse_mem_ulamWords :
    ∀ (n : ℕ) (w : List Bool), w ∈ ulamWords n → w.reverse ∈ ulamWords n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    match n with
    | 0 => rw [ulamWords_zero] at hw; cases hw
    | 1 =>
      simp only [ulamWords_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    | m + 2 =>
      rw [mem_ulamWords_add_two] at hw ⊢
      rcases hw with ⟨hlen, p, hp, huniq⟩
      refine ⟨by simpa using hlen, (p.2.reverse, p.1.reverse), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨j, hj, hpm⟩ := hp.2.1
        exact ⟨j, hj, ih j hj p.2 hpm⟩
      · obtain ⟨i, hi, hpm⟩ := hp.1
        exact ⟨i, hi, ih i hi p.1 hpm⟩
      · exact fun h ↦ hp.2.2.1 (by have hr := congrArg List.reverse h; simpa using hr.symm)
      · simpa using congrArg List.reverse hp.2.2.2
      · rintro ⟨q₁, q₂⟩ ⟨⟨i, hi, hq1⟩, ⟨j, hj, hq2⟩, hqne, hqapp⟩
        have hrev_q : (q₂.reverse, q₁.reverse) = p := by
          apply huniq (q₂.reverse, q₁.reverse)
          refine ⟨⟨j, hj, ih j hj q₂ hq2⟩, ⟨i, hi, ih i hi q₁ hq1⟩, ?_, ?_⟩
          · exact fun h ↦ hqne (by have hr := congrArg List.reverse h; simpa using hr.symm)
          · simpa using congrArg List.reverse hqapp
        have h1 : q₂.reverse = p.1 := congrArg Prod.fst hrev_q
        have h2 : q₁.reverse = p.2 := congrArg Prod.snd hrev_q
        exact Prod.ext (by have hr := congrArg List.reverse h2; simpa using hr)
          (by have hr := congrArg List.reverse h1; simpa using hr)

/-- Reversing a binary word preserves membership in `ulamWords n`. -/
@[simp] theorem reverse_mem_ulamWords_iff (n : ℕ) (w : List Bool) :
    w.reverse ∈ ulamWords n ↔ w ∈ ulamWords n :=
  ⟨fun h ↦ by simpa using reverse_mem_ulamWords n w.reverse h, reverse_mem_ulamWords n w⟩

/-- Reversing a binary word preserves membership in `ulamSet`. -/
@[simp] theorem reverse_mem_ulamSet_iff (w : List Bool) : w.reverse ∈ ulamSet ↔ w ∈ ulamSet := by
  rw [mem_ulamSet_iff_mem_ulamWords, mem_ulamSet_iff_mem_ulamWords, List.length_reverse]
  exact reverse_mem_ulamWords_iff w.length w

private theorem map_not_involutive (w : List Bool) : (w.map (! ·)).map (! ·) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem map_not_mem_ulamWords :
    ∀ (n : ℕ) (w : List Bool), w ∈ ulamWords n → w.map (! ·) ∈ ulamWords n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    match n with
    | 0 => rw [ulamWords_zero] at hw; cases hw
    | 1 =>
      simp only [ulamWords_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    | m + 2 =>
      rw [mem_ulamWords_add_two] at hw ⊢
      rcases hw with ⟨hlen, p, hp, huniq⟩
      refine ⟨by simpa using hlen, (p.1.map (! ·), p.2.map (! ·)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨i, hi, hpm⟩ := hp.1
        exact ⟨i, hi, ih i hi p.1 hpm⟩
      · obtain ⟨j, hj, hpm⟩ := hp.2.1
        exact ⟨j, hj, ih j hj p.2 hpm⟩
      · exact fun h ↦ hp.2.2.1 (by
          have hr := congrArg (List.map (! ·)) h
          simpa only [map_not_involutive] using hr)
      · rw [← List.map_append, hp.2.2.2]
      · rintro ⟨q₁, q₂⟩ ⟨⟨i, hi, hq1⟩, ⟨j, hj, hq2⟩, hqne, hqapp⟩
        have hmap_q : (q₁.map (! ·), q₂.map (! ·)) = p := by
          apply huniq (q₁.map (! ·), q₂.map (! ·))
          refine ⟨⟨i, hi, ih i hi q₁ hq1⟩, ⟨j, hj, ih j hj q₂ hq2⟩, ?_, ?_⟩
          · exact fun h ↦ hqne (by
              have hr := congrArg (List.map (! ·)) h
              simpa only [map_not_involutive] using hr)
          · have hr := congrArg (List.map (! ·)) hqapp
            simpa only [List.map_append, map_not_involutive] using hr
        have h1 : q₁.map (! ·) = p.1 := congrArg Prod.fst hmap_q
        have h2 : q₂.map (! ·) = p.2 := congrArg Prod.snd hmap_q
        exact Prod.ext
          (by have hr := congrArg (List.map (! ·)) h1; simpa only [map_not_involutive] using hr)
          (by have hr := congrArg (List.map (! ·)) h2; simpa only [map_not_involutive] using hr)

/-- Taking the bitwise complement of a binary word preserves membership in `ulamWords n`. -/
@[simp] theorem map_not_mem_ulamWords_iff (n : ℕ) (w : List Bool) :
    w.map (! ·) ∈ ulamWords n ↔ w ∈ ulamWords n :=
  ⟨fun h ↦ by simpa only [map_not_involutive] using map_not_mem_ulamWords n (w.map (! ·)) h,
    map_not_mem_ulamWords n w⟩

/-- Taking the bitwise complement of a binary word preserves membership in `ulamSet`. -/
@[simp] theorem map_not_mem_ulamSet_iff (w : List Bool) :
    w.map (! ·) ∈ ulamSet ↔ w ∈ ulamSet := by
  rw [mem_ulamSet_iff_mem_ulamWords, mem_ulamSet_iff_mem_ulamWords, List.length_map]
  exact map_not_mem_ulamWords_iff w.length w

/-! ### Run-length words and words with zero or one `1` -/

/-- Run-length encoding `w(x₁, ..., xₙ)`: blocks of `false` of lengths `x₁, ..., xₙ` separated by
single `true` letters (`0^{x₁} 1 0^{x₂} 1 ⋯ 1 0^{xₙ}`). -/
def wordOfRuns : List ℕ → List Bool
  | [] => []
  | [x] => List.replicate x false
  | x :: xs => List.replicate x false ++ [true] ++ wordOfRuns xs

/-- Binary word `0^x 1 0^y` with a single `true` (`1`) letter. -/
def binWord₁ (x y : ℕ) : List Bool :=
  List.replicate x false ++ [true] ++ List.replicate y false

/-- Definitional expansion of `binWord₁`. -/
theorem binWord₁_def (x y : ℕ) :
    binWord₁ x y = List.replicate x false ++ [true] ++ List.replicate y false := rfl

/-- Binary word `0^x 1 0^y 1 0^z` with two `true` (`1`) letters. -/
def binWord₂ (x y z : ℕ) : List Bool :=
  List.replicate x false ++ [true] ++ List.replicate y false ++ [true] ++ List.replicate z false

/-- Definitional expansion of `binWord₂`. -/
theorem binWord₂_def (x y z : ℕ) :
    binWord₂ x y z = List.replicate x false ++ [true] ++ List.replicate y false ++ [true] ++
      List.replicate z false := rfl

/-- `wordOfRuns` on the empty list is empty. -/
@[simp] theorem wordOfRuns_nil : wordOfRuns [] = [] := rfl

/-- `wordOfRuns` on a singleton `[x]` is `List.replicate x false`. -/
@[simp] theorem wordOfRuns_singleton (x : ℕ) : wordOfRuns [x] = List.replicate x false := rfl

/-- `wordOfRuns` on `[x, y]` equals `binWord₁ x y`. -/
@[simp] theorem wordOfRuns_two (x y : ℕ) : wordOfRuns [x, y] = binWord₁ x y := rfl

/-- `wordOfRuns` on `[x, y, z]` equals `binWord₂ x y z`. -/
@[simp] theorem wordOfRuns_three (x y z : ℕ) : wordOfRuns [x, y, z] = binWord₂ x y z := by
  simp [wordOfRuns, binWord₂, List.append_assoc]

/-- Concatenating two single-`1` words yields a two-`1` word. -/
@[simp] theorem binWord₁_append_binWord₁ (x a b z : ℕ) :
    binWord₁ x a ++ binWord₁ b z = binWord₂ x (a + b) z := by
  simp only [binWord₁_def, binWord₂_def, List.append_assoc, List.replicate_add]

private theorem replicate_false_cons_true_inj {x₁ x₂ : ℕ} {l₁ l₂ : List Bool}
    (h : List.replicate x₁ false ++ true :: l₁ = List.replicate x₂ false ++ true :: l₂) :
    x₁ = x₂ ∧ l₁ = l₂ := by
  induction x₁ generalizing x₂ with
  | zero => cases x₂ with
    | zero => simpa using h
    | succ _ => simp [List.replicate_succ] at h
  | succ _ ih => cases x₂ with
    | zero => simp [List.replicate_succ] at h
    | succ _ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hx, hl⟩ := ih h
      exact ⟨congrArg Nat.succ hx, hl⟩

/-- Injectivity of `binWord₁`. -/
@[simp] theorem binWord₁_inj {x₁ y₁ x₂ y₂ : ℕ} :
    binWord₁ x₁ y₁ = binWord₁ x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [binWord₁_def, List.append_assoc, List.singleton_append] at h
  obtain ⟨rfl, hy⟩ := replicate_false_cons_true_inj h
  have hl := congrArg List.length hy
  simp only [List.length_replicate] at hl
  exact ⟨rfl, hl⟩

/-- Injectivity of `binWord₂`. -/
@[simp] theorem binWord₂_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ} :
    binWord₂ x₁ y₁ z₁ = binWord₂ x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp only [binWord₂_def, List.append_assoc, List.singleton_append] at h
  obtain ⟨rfl, hrest⟩ := replicate_false_cons_true_inj h
  obtain ⟨rfl, hz⟩ := replicate_false_cons_true_inj hrest
  have hl := congrArg List.length hz
  simp only [List.length_replicate] at hl
  exact ⟨rfl, rfl, hl⟩

/-- Length of `binWord₁ x y`. -/
@[simp] theorem binWord₁_length (x y : ℕ) : (binWord₁ x y).length = x + y + 1 := by
  simp [binWord₁_def]; omega

/-- Length of `binWord₂ x y z`. -/
@[simp] theorem binWord₂_length (x y z : ℕ) : (binWord₂ x y z).length = x + y + z + 2 := by
  simp [binWord₂_def]; omega

/-- Number of `true` letters in `binWord₁ x y`. -/
@[simp] theorem binWord₁_count_true (x y : ℕ) : (binWord₁ x y).count true = 1 := by
  simp [binWord₁_def, List.count_replicate]

/-- Number of `true` letters in `binWord₂ x y z`. -/
@[simp] theorem binWord₂_count_true (x y z : ℕ) : (binWord₂ x y z).count true = 2 := by
  simp [binWord₂_def, List.count_replicate]

private theorem replicate_mem_ulamSet_iff (b : Bool) (n : ℕ) :
    List.replicate n b ∈ ulamSet ↔ n = 1 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      match n with
      | 0 => simp at hn
      | 1 => rfl
      | m + 2 =>
        obtain ⟨p, hp, _⟩ := (mem_ulamSet_iff_unique_decomp (by simp)).mp hn
        have hp1 : p.1 = List.replicate p.1.length b := List.eq_replicate_iff.mpr
          ⟨rfl, fun x hx ↦ (List.mem_replicate.mp (hp.2.2.2 ▸ List.mem_append_left _ hx)).2⟩
        have hp2 : p.2 = List.replicate p.2.length b := List.eq_replicate_iff.mpr
          ⟨rfl, fun x hx ↦ (List.mem_replicate.mp (hp.2.2.2 ▸ List.mem_append_right _ hx)).2⟩
        have h1 := length_pos_of_mem_ulamSet hp.1; have h2 := length_pos_of_mem_ulamSet hp.2.1
        have hs : p.1.length + p.2.length = m + 2 := by
          rw [← List.length_append, hp.2.2.2, List.length_replicate]
        have hl1 := ih p.1.length (by omega) (hp1 ▸ hp.1)
        have hl2 := ih p.2.length (by omega) (hp2 ▸ hp.2.1)
        have hne := hp.2.2.1; rw [hp1, hp2, hl1, hl2] at hne; exact absurd rfl hne
  · rintro rfl; cases b <;> simp

/-- A run of `n` zeros (`false`) is in `ulamSet` if and only if `n = 1`. -/
@[simp] theorem replicate_false_mem_ulamSet_iff (n : ℕ) :
    List.replicate n false ∈ ulamSet ↔ n = 1 := replicate_mem_ulamSet_iff false n

/-- A run of `n` ones (`true`) is in `ulamSet` if and only if `n = 1`. -/
@[simp] theorem replicate_true_mem_ulamSet_iff (n : ℕ) :
    List.replicate n true ∈ ulamSet ↔ n = 1 := replicate_mem_ulamSet_iff true n

private theorem eq_replicate_false_of_count_true_eq_zero :
    ∀ {w : List Bool}, w.count true = 0 → w = List.replicate w.length false
  | [], _ => rfl
  | false :: ws, h => by
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
    rw [List.length_cons, List.replicate_succ]; congr 1
    exact eq_replicate_false_of_count_true_eq_zero h
  | true :: _, h => by simp at h

private theorem eq_binWord₁_of_count_true_eq_one :
    ∀ {w : List Bool}, w.count true = 1 → ∃ x y, w = binWord₁ x y
  | [], h => by simp at h
  | false :: ws, h => by
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
    obtain ⟨x, y, rfl⟩ := eq_binWord₁_of_count_true_eq_one h
    exact ⟨x + 1, y, by simp [binWord₁_def, List.replicate_succ]⟩
  | true :: ws, h => by
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h
    refine ⟨0, ws.length, ?_⟩
    rw [binWord₁_def, List.replicate_zero, List.nil_append, List.singleton_append]
    congr 1; exact eq_replicate_false_of_count_true_eq_zero (by omega)

private theorem binWord₁_decomp_iff (x y : ℕ) (p : List Bool × List Bool) :
    (p.1 ∈ ulamSet ∧ p.2 ∈ ulamSet ∧ p.1 ≠ p.2 ∧ p.1 ++ p.2 = binWord₁ x y) ↔
      (0 < x ∧ binWord₁ (x - 1) y ∈ ulamSet ∧ p = ([false], binWord₁ (x - 1) y)) ∨
      (0 < y ∧ binWord₁ x (y - 1) ∈ ulamSet ∧ p = (binWord₁ x (y - 1), [false])) := by
  constructor
  · rintro ⟨hp1, hp2, _, happ⟩
    have hcnt : p.1.count true + p.2.count true = 1 := by
      rw [← List.count_append, happ, binWord₁_count_true]
    rcases Nat.eq_zero_or_pos (p.1.count true) with hc1 | hc1
    · have hrep := eq_replicate_false_of_count_true_eq_zero hc1
      have hlen1 : p.1.length = 1 := by rw [← replicate_false_mem_ulamSet_iff]; exact hrep ▸ hp1
      have hp1eq : p.1 = [false] := by rw [hrep, hlen1]; rfl
      obtain ⟨a, b, hp2eq⟩ := eq_binWord₁_of_count_true_eq_one (w := p.2) (by omega)
      have hbin : binWord₁ (a + 1) b = binWord₁ x y := by
        rw [← happ, hp1eq, hp2eq]; simp [binWord₁_def, List.replicate_succ, List.append_assoc]
      obtain ⟨hax, rfl⟩ := binWord₁_inj.mp hbin; have ha : a = x - 1 := by omega
      subst ha; exact Or.inl ⟨by omega, hp2eq ▸ hp2, by ext1 <;> simp [hp1eq, hp2eq]⟩
    · have hrep := eq_replicate_false_of_count_true_eq_zero (by omega : p.2.count true = 0)
      have hlen2 : p.2.length = 1 := by rw [← replicate_false_mem_ulamSet_iff]; exact hrep ▸ hp2
      have hp2eq : p.2 = [false] := by rw [hrep, hlen2]; rfl
      obtain ⟨a, b, hp1eq⟩ := eq_binWord₁_of_count_true_eq_one (w := p.1) (by omega)
      have hbin : binWord₁ a (b + 1) = binWord₁ x y := by
        rw [← happ, hp1eq, hp2eq]; simp [binWord₁_def, List.replicate_succ', List.append_assoc]
      obtain ⟨rfl, hby⟩ := binWord₁_inj.mp hbin; have hb : b = y - 1 := by omega
      subst hb; exact Or.inr ⟨by omega, hp1eq ▸ hp1, by ext1 <;> simp [hp1eq, hp2eq]⟩
  · rintro (⟨hx, hmem, rfl⟩ | ⟨hy, hmem, rfl⟩)
    · refine ⟨singleton_false_mem_ulamSet, hmem,
        fun h ↦ by have hc := congrArg (List.count true) h; simp at hc, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
      simp [binWord₁_def, List.replicate_succ, List.append_assoc]
    · refine ⟨hmem, singleton_false_mem_ulamSet,
        fun h ↦ by have hc := congrArg (List.count true) h; simp at hc, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hy
      simp [binWord₁_def, List.replicate_succ', List.append_assoc]

private theorem binWord₁_mem_ulamSet_iff_odd_choose_aux :
    ∀ n x y : ℕ, x + y = n → (binWord₁ x y ∈ ulamSet ↔ Odd ((x + y).choose x))
  | 0, x, y, hxy => by
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    simp [binWord₁_def]
  | n + 1, x, y, hxy => by
    rw [mem_ulamSet_iff_unique_decomp (by rw [binWord₁_length]; omega)]
    simp_rw [binWord₁_decomp_iff]
    cases x with
    | zero =>
      have hy : 0 < y := by omega
      have ih := (binWord₁_mem_ulamSet_iff_odd_choose_aux n 0 (y - 1) (by omega)).mpr (by simp)
      simp only [Nat.lt_irrefl, false_and, false_or, hy, true_and, Nat.zero_add,
        Nat.choose_zero_right]
      exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨(binWord₁ 0 (y - 1), [false]), ⟨ih, rfl⟩, fun q hq ↦ hq.2⟩⟩
    | succ x' => cases y with
      | zero =>
        have ih := (binWord₁_mem_ulamSet_iff_odd_choose_aux n x' 0 (by omega)).mpr (by simp)
        simp only [Nat.zero_lt_succ, true_and, Nat.lt_irrefl, false_and, or_false, Nat.add_zero,
          Nat.choose_self]
        exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨([false], binWord₁ x' 0), ⟨ih, rfl⟩, fun q hq ↦ hq.2⟩⟩
      | succ y' =>
        simp only [Nat.add_one_sub_one, Nat.zero_lt_succ, true_and]
        have ihx := binWord₁_mem_ulamSet_iff_odd_choose_aux n x' (y' + 1) (by omega)
        have ihy := binWord₁_mem_ulamSet_iff_odd_choose_aux n (x' + 1) y' (by omega)
        have hpas : (x' + 1 + (y' + 1)).choose (x' + 1) =
            (x' + (y' + 1)).choose x' + (x' + 1 + y').choose (x' + 1) := by
          rw [show x' + 1 + (y' + 1) = (x' + y' + 1) + 1 by omega,
            show x' + (y' + 1) = x' + y' + 1 by omega,
            show x' + 1 + y' = x' + y' + 1 by omega, Nat.choose_succ_succ', Nat.add_comm]
        rw [hpas, Nat.odd_add, ← Nat.not_odd_iff_even]
        have hpne : ([false], binWord₁ x' (y' + 1)) ≠ (binWord₁ (x' + 1) y', [false]) := fun h ↦ by
          have hc := congrArg (List.count true ∘ Prod.fst) h; simp at hc
        constructor
        · rintro ⟨p, (⟨hL, rfl⟩ | ⟨hR, rfl⟩), huniq⟩
          · have hRn : binWord₁ (x' + 1) y' ∉ ulamSet := fun hR ↦
              hpne (huniq (binWord₁ (x' + 1) y', [false]) (Or.inr ⟨hR, rfl⟩)).symm
            rw [ihx] at hL; rw [ihy] at hRn; tauto
          · have hLn : binWord₁ x' (y' + 1) ∉ ulamSet := fun hL ↦
              hpne (huniq ([false], binWord₁ x' (y' + 1)) (Or.inl ⟨hL, rfl⟩))
            rw [ihx] at hLn; rw [ihy] at hR; tauto
        · intro hiff
          by_cases hL : binWord₁ x' (y' + 1) ∈ ulamSet
          · have hRn : binWord₁ (x' + 1) y' ∉ ulamSet := by rw [ihx] at hL; rw [ihy]; tauto
            exact ⟨([false], binWord₁ x' (y' + 1)), Or.inl ⟨hL, rfl⟩,
              fun q hq ↦ hq.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hRn⟩
          · have hR : binWord₁ (x' + 1) y' ∈ ulamSet := by rw [ihx] at hL; rw [ihy]; tauto
            exact ⟨(binWord₁ (x' + 1) y', [false]), Or.inr ⟨hR, rfl⟩,
              fun q hq ↦ hq.elim (fun h ↦ absurd h.1 hL) fun h ↦ h.2⟩

/-- `binWord₁ x y` belongs to `ulamSet` if and only if `(x + y).choose x` is odd. -/
theorem binWord₁_mem_ulamSet_iff_odd_choose (x y : ℕ) :
    binWord₁ x y ∈ ulamSet ↔ Odd ((x + y).choose x) :=
  binWord₁_mem_ulamSet_iff_odd_choose_aux (x + y) x y rfl

/-- Lucas's odd-binomial criterion: `(x + y).choose x` is odd if and only if `x` and `y` share no
`1`-bit in binary. -/
theorem odd_choose_add_iff_forall_testBit {x y : ℕ} :
    Odd ((x + y).choose x) ↔ ∀ i, ¬ (x.testBit i = true ∧ y.testBit i = true) := by
  rw [Nat.odd_choose_add_iff_land_eq_zero, Nat.eq_iff_testBit_eq]
  refine forall_congr' fun i ↦ ?_
  rw [Nat.testBit_and, Nat.zero_testBit]; cases x.testBit i <;> cases y.testBit i <;> simp

/-- `binWord₁ x y` belongs to `ulamSet` if and only if `x &&& y = 0`. -/
theorem binWord₁_mem_ulamSet_iff_land_eq_zero (x y : ℕ) :
    binWord₁ x y ∈ ulamSet ↔ x &&& y = 0 :=
  (binWord₁_mem_ulamSet_iff_odd_choose x y).trans Nat.odd_choose_add_iff_land_eq_zero

/-- `binWord₁ x y` belongs to `ulamSet` if and only if `x` and `y` never both have bit `1` at the
same position. -/
theorem binWord₁_mem_ulamSet_iff_forall_testBit (x y : ℕ) :
    binWord₁ x y ∈ ulamSet ↔ ∀ i, ¬ (x.testBit i = true ∧ y.testBit i = true) :=
  (binWord₁_mem_ulamSet_iff_odd_choose x y).trans odd_choose_add_iff_forall_testBit

/-- A word `1^m 0 1^n` with a single `0` (`false`) belongs to `ulamSet` if and only if
`(m + n).choose m` is odd. -/
theorem replicate_true_append_false_mem_ulamSet_iff (m n : ℕ) :
    List.replicate m true ++ [false] ++ List.replicate n true ∈ ulamSet ↔
      Odd ((m + n).choose m) := by
  have hmap : List.replicate m true ++ [false] ++ List.replicate n true =
      (binWord₁ m n).map (! ·) := by
    simp [binWord₁_def, List.map_append]
  rw [hmap, map_not_mem_ulamSet_iff, binWord₁_mem_ulamSet_iff_odd_choose]

/-- A word `1^m 0 1^n` with a single `0` (`false`) belongs to `ulamSet` if and only if
`m &&& n = 0`. -/
theorem replicate_true_append_false_mem_ulamSet_iff_land_eq_zero (m n : ℕ) :
    List.replicate m true ++ [false] ++ List.replicate n true ∈ ulamSet ↔ m &&& n = 0 :=
  (replicate_true_append_false_mem_ulamSet_iff m n).trans Nat.odd_choose_add_iff_land_eq_zero

/-- For `0 < x` and `0 < y`, an even number (zero or two) of `binWord₁ x y`, `binWord₁ x (y - 1)`,
and `binWord₁ (x - 1) y` belong to `ulamSet`. -/
theorem ulam_from_less {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (binWord₁ x y ∉ ulamSet ∧ binWord₁ x (y - 1) ∉ ulamSet ∧ binWord₁ (x - 1) y ∉ ulamSet) ∨
    (binWord₁ x y ∈ ulamSet ∧ binWord₁ x (y - 1) ∈ ulamSet ∧ binWord₁ (x - 1) y ∉ ulamSet) ∨
    (binWord₁ x y ∈ ulamSet ∧ binWord₁ x (y - 1) ∉ ulamSet ∧ binWord₁ (x - 1) y ∈ ulamSet) ∨
    (binWord₁ x y ∉ ulamSet ∧ binWord₁ x (y - 1) ∈ ulamSet ∧ binWord₁ (x - 1) y ∈ ulamSet) := by
  simp only [binWord₁_mem_ulamSet_iff_odd_choose]
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le' hy
  have hpas : (x' + 1 + (y' + 1)).choose (x' + 1) =
      (x' + (y' + 1)).choose x' + (x' + 1 + y').choose (x' + 1) := by
    rw [show x' + 1 + (y' + 1) = (x' + y' + 1) + 1 by omega,
      show x' + (y' + 1) = x' + y' + 1 by omega,
      show x' + 1 + y' = x' + y' + 1 by omega, Nat.choose_succ_succ', Nat.add_comm]
  simp only [Nat.add_one_sub_one]
  rw [hpas, Nat.odd_add, Nat.not_odd_iff_even]
  have h1 := Nat.even_or_odd ((x' + (y' + 1)).choose x')
  have h2 := Nat.even_or_odd ((x' + 1 + y').choose (x' + 1))
  rw [← Nat.not_odd_iff_even] at *; tauto

/-! ### Words with two `1`s, `(1, 1)` splits, and `culam` labelings -/

/-- The set `ulam[y] ⊆ ℕ × ℕ` of pairs `(x, z)` such that `0^x 1 0^y 1 0^z` is in `ulamSet`. -/
def ulamPairSet (y : ℕ) : Set (ℕ × ℕ) := {p | binWord₂ p.1 y p.2 ∈ ulamSet}

/-- Definitional expansion of `ulamPairSet`. -/
theorem ulamPairSet_def (y : ℕ) : ulamPairSet y = {p | binWord₂ p.1 y p.2 ∈ ulamSet} := rfl

/-- Membership characterization for `ulamPairSet`. -/
@[simp] theorem mem_ulamPairSet_iff {y : ℕ} {p : ℕ × ℕ} :
    p ∈ ulamPairSet y ↔ binWord₂ p.1 y p.2 ∈ ulamSet := Iff.rfl

/-- Finset of indices `a ≤ y` splitting `0^x 1 0^y 1 0^z` into two Ulam words `0^x 1 0^a` and
`0^(y - a) 1 0^z` (not necessarily distinct). -/
def oneOneSplits (x y z : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter fun a ↦ x &&& a = 0 ∧ (y - a) &&& z = 0

/-- Definitional expansion of `oneOneSplits`. -/
theorem oneOneSplits_def (x y z : ℕ) :
    oneOneSplits x y z = (Finset.range (y + 1)).filter fun a ↦ x &&& a = 0 ∧ (y - a) &&& z = 0 :=
  rfl

/-- Membership characterization for `oneOneSplits`. -/
@[simp] theorem mem_oneOneSplits_iff {x y z a : ℕ} :
    a ∈ oneOneSplits x y z ↔ a ≤ y ∧ x &&& a = 0 ∧ (y - a) &&& z = 0 := by simp [oneOneSplits_def]

/-- Finset of indices `a ≤ y` splitting `0^x 1 0^y 1 0^z` into two distinct Ulam words
`0^x 1 0^a` and `0^(y - a) 1 0^z`. -/
def distinctOneOneSplits (x y z : ℕ) : Finset ℕ :=
  (oneOneSplits x y z).filter fun a ↦ ¬ (x = y - a ∧ a = z)

/-- Definitional expansion of `distinctOneOneSplits`. -/
theorem distinctOneOneSplits_def (x y z : ℕ) :
    distinctOneOneSplits x y z = (oneOneSplits x y z).filter fun a ↦ ¬ (x = y - a ∧ a = z) := rfl

/-- Membership characterization for `distinctOneOneSplits`. -/
@[simp] theorem mem_distinctOneOneSplits_iff {x y z a : ℕ} :
    a ∈ distinctOneOneSplits x y z ↔
      a ≤ y ∧ x &&& a = 0 ∧ (y - a) &&& z = 0 ∧ ¬ (x = y - a ∧ a = z) := by
  simp only [distinctOneOneSplits_def, Finset.mem_filter, mem_oneOneSplits_iff]; tauto

/-- Number of representations of `0^x 1 0^y 1 0^z` as a concatenation of two (not necessarily
distinct) Ulam words with one `1` each. -/
def culamCount (y x z : ℕ) : ℕ := (oneOneSplits x y z).card

/-- Definitional expansion of `culamCount`. -/
theorem culamCount_def (y x z : ℕ) : culamCount y x z = (oneOneSplits x y z).card := rfl

/-- The `c-Ulam[y](x, z) ∈ {0, 1, 2}` labeling capping `culamCount y x z` at `2`. -/
def culam (y x z : ℕ) : Fin 3 := ⟨min (culamCount y x z) 2, by omega⟩

/-- Definitional expansion of `culam`. -/
theorem culam_def (y x z : ℕ) : culam y x z = ⟨min (culamCount y x z) 2, by omega⟩ := rfl

/-- A word `binWord₂ x y z` is *non-Ulam prior to the update step* when it has at least two
distinct `(1, 1)` decompositions. -/
def IsNonUlamPrior (x y z : ℕ) : Prop := 2 ≤ (distinctOneOneSplits x y z).card

/-- Definitional expansion of `IsNonUlamPrior`. -/
theorem isNonUlamPrior_def (x y z : ℕ) :
    IsNonUlamPrior x y z = (2 ≤ (distinctOneOneSplits x y z).card) := rfl

/-- Equivalence characterizing `IsNonUlamPrior`. -/
@[simp] theorem isNonUlamPrior_iff {x y z : ℕ} :
    IsNonUlamPrior x y z ↔ 2 ≤ (distinctOneOneSplits x y z).card := Iff.rfl

/-- A word `binWord₂ x y z` is *pseudo-Ulam* when it has a unique distinct `(1, 1)`
decomposition. -/
def IsPseudoUlam (x y z : ℕ) : Prop := (distinctOneOneSplits x y z).card = 1

/-- Definitional expansion of `IsPseudoUlam`. -/
theorem isPseudoUlam_def (x y z : ℕ) :
    IsPseudoUlam x y z = ((distinctOneOneSplits x y z).card = 1) := rfl

/-- Equivalence characterizing `IsPseudoUlam`. -/
@[simp] theorem isPseudoUlam_iff {x y z : ℕ} :
    IsPseudoUlam x y z ↔ (distinctOneOneSplits x y z).card = 1 := Iff.rfl

/-- A word `binWord₂ x y z` is *probably not Ulam* when it has no distinct `(1, 1)`
decomposition. -/
def IsProbablyNotUlam (x y z : ℕ) : Prop := (distinctOneOneSplits x y z).card = 0

/-- Definitional expansion of `IsProbablyNotUlam`. -/
theorem isProbablyNotUlam_def (x y z : ℕ) :
    IsProbablyNotUlam x y z = ((distinctOneOneSplits x y z).card = 0) := rfl

/-- Equivalence characterizing `IsProbablyNotUlam`. -/
@[simp] theorem isProbablyNotUlam_iff {x y z : ℕ} :
    IsProbablyNotUlam x y z ↔ (distinctOneOneSplits x y z).card = 0 := Iff.rfl

/-- Complete classification of decompositions of `binWord₂ x y z` into two distinct words in
`ulamSet`. -/
theorem binWord₂_decomp_iff (x y z : ℕ) (p : List Bool × List Bool) :
    (p.1 ∈ ulamSet ∧ p.2 ∈ ulamSet ∧ p.1 ≠ p.2 ∧ p.1 ++ p.2 = binWord₂ x y z) ↔
      (0 < x ∧ binWord₂ (x - 1) y z ∈ ulamSet ∧ p = ([false], binWord₂ (x - 1) y z)) ∨
      (0 < z ∧ binWord₂ x y (z - 1) ∈ ulamSet ∧ p = (binWord₂ x y (z - 1), [false])) ∨
      (∃ a ∈ distinctOneOneSplits x y z, p = (binWord₁ x a, binWord₁ (y - a) z)) := by
  constructor
  · rintro ⟨hp1, hp2, hne, happ⟩
    have hcnt : p.1.count true + p.2.count true = 2 := by
      rw [← List.count_append, happ, binWord₂_count_true]
    rcases Nat.lt_trichotomy (p.1.count true) 1 with hc1 | hc1 | hc1
    · have hrep := eq_replicate_false_of_count_true_eq_zero (by omega : p.1.count true = 0)
      have hlen1 : p.1.length = 1 := by rw [← replicate_false_mem_ulamSet_iff]; exact hrep ▸ hp1
      have hp1eq : p.1 = [false] := by rw [hrep, hlen1]; rfl
      cases x with
      | zero => rw [hp1eq] at happ; simp [binWord₂_def] at happ
      | succ x' =>
        have happ' : false :: p.2 = false :: binWord₂ x' y z := by
          simpa [hp1eq, binWord₂_def, List.replicate_succ] using happ
        have hp2eq : p.2 = binWord₂ x' y z := (List.cons.inj happ').2
        exact Or.inl ⟨Nat.succ_pos x', hp2eq ▸ hp2, by ext1 <;> simp [hp1eq, hp2eq]⟩
    · obtain ⟨x₁, a, hp1eq⟩ := eq_binWord₁_of_count_true_eq_one (w := p.1) hc1
      obtain ⟨b, z₁, hp2eq⟩ := eq_binWord₁_of_count_true_eq_one (w := p.2) (by omega)
      have hbin : binWord₂ x₁ (a + b) z₁ = binWord₂ x y z := by
        rw [← binWord₁_append_binWord₁, ← hp1eq, ← hp2eq, happ]
      obtain ⟨rfl, hab, rfl⟩ := binWord₂_inj.mp hbin
      have hb_eq : b = y - a := by omega
      subst hb_eq
      refine Or.inr (Or.inr ⟨a, ?_, by ext1 <;> simp [hp1eq, hp2eq]⟩)
      rw [mem_distinctOneOneSplits_iff]
      exact ⟨by omega, (binWord₁_mem_ulamSet_iff_land_eq_zero x₁ a).mp (hp1eq ▸ hp1),
        (binWord₁_mem_ulamSet_iff_land_eq_zero (y - a) z₁).mp (hp2eq ▸ hp2),
        fun ⟨hx, ha⟩ ↦ hne (by rw [hp1eq, hp2eq, binWord₁_inj]; exact ⟨hx, ha⟩)⟩
    · have hrep := eq_replicate_false_of_count_true_eq_zero (by omega : p.2.count true = 0)
      have hlen2 : p.2.length = 1 := by rw [← replicate_false_mem_ulamSet_iff]; exact hrep ▸ hp2
      have hp2eq : p.2 = [false] := by rw [hrep, hlen2]; rfl
      cases z with
      | zero =>
        rw [hp2eq] at happ; have hrev := congrArg List.reverse happ
        simp [binWord₂_def, List.append_assoc] at hrev
      | succ z' =>
        have hbin : binWord₂ x y (z' + 1) = binWord₂ x y z' ++ [false] := by
          simp [binWord₂_def, List.replicate_succ', List.append_assoc]
        rw [hp2eq, hbin] at happ
        have hp1eq : p.1 = binWord₂ x y z' := List.append_cancel_right happ
        exact Or.inr (Or.inl ⟨Nat.succ_pos z', hp1eq ▸ hp1, by ext1 <;> simp [hp1eq, hp2eq]⟩)
  · rintro (⟨hx, hmem, rfl⟩ | ⟨hz, hmem, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨singleton_false_mem_ulamSet, hmem,
        fun h ↦ by have hc := congrArg (List.count true) h; simp at hc, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx; simp [binWord₂_def, List.replicate_succ]
    · refine ⟨hmem, singleton_false_mem_ulamSet,
        fun h ↦ by have hc := congrArg (List.count true) h; simp at hc, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hz
      simp [binWord₂_def, List.replicate_succ', List.append_assoc]
    · rw [mem_distinctOneOneSplits_iff] at ha
      refine ⟨(binWord₁_mem_ulamSet_iff_land_eq_zero x a).mpr ha.2.1,
        (binWord₁_mem_ulamSet_iff_land_eq_zero (y - a) z).mpr ha.2.2.1,
        by simpa [binWord₁_inj] using ha.2.2.2,
        by rw [binWord₁_append_binWord₁, Nat.add_sub_cancel' ha.1]⟩

/-- Update-step characterization of `binWord₂ x y z ∈ ulamSet`. -/
theorem mem_ulamSet_binWord₂_iff_update (x y z : ℕ) :
    binWord₂ x y z ∈ ulamSet ↔
      (IsPseudoUlam x y z ∧
        (0 < x → binWord₂ (x - 1) y z ∉ ulamSet) ∧
        (0 < z → binWord₂ x y (z - 1) ∉ ulamSet)) ∨
      (IsProbablyNotUlam x y z ∧
        Xor (0 < x ∧ binWord₂ (x - 1) y z ∈ ulamSet)
            (0 < z ∧ binWord₂ x y (z - 1) ∈ ulamSet)) := by
  rw [mem_ulamSet_iff_unique_decomp (by rw [binWord₂_length]; omega)]
  simp_rw [binWord₂_decomp_iff]
  let pL : List Bool × List Bool := ([false], binWord₂ (x - 1) y z)
  let pR : List Bool × List Bool := (binWord₂ x y (z - 1), [false])
  have hpLR : pL ≠ pR := fun h ↦ by
    have hc := congrArg (List.count true ∘ Prod.fst) h; simp [pL, pR] at hc
  have hpL3 : ∀ a, pL ≠ (binWord₁ x a, binWord₁ (y - a) z) := fun a h ↦ by
    have hc := congrArg (List.count true ∘ Prod.fst) h; simp [pL] at hc
  have hpR3 : ∀ a, pR ≠ (binWord₁ x a, binWord₁ (y - a) z) := fun a h ↦ by
    have hc := congrArg (List.count true ∘ Prod.fst) h; simp [pR] at hc
  have hinj : ∀ a b, (binWord₁ x a, binWord₁ (y - a) z) =
      (binWord₁ x b, binWord₁ (y - b) z) → a = b := fun a b h ↦ by
    have h1 := congrArg Prod.fst h; simp only [binWord₁_inj] at h1; exact h1.2
  simp only [isPseudoUlam_iff, isProbablyNotUlam_iff, Finset.card_eq_one, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Xor]
  by_cases hx : 0 < x ∧ binWord₂ (x - 1) y z ∈ ulamSet <;>
    by_cases hz : 0 < z ∧ binWord₂ x y (z - 1) ∈ ulamSet
  · simp only [hx, hz, true_and, not_true_eq_false, and_false, or_self]
    exact ⟨fun ⟨p, _, hu⟩ ↦ False.elim
        (hpLR ((hu pL (Or.inl rfl)).trans (hu pR (Or.inr (Or.inl rfl))).symm)),
      fun hf ↦ by
        rcases hf with ⟨_, h1, _⟩ | hfalse
        · exact False.elim (h1 trivial)
        · exact False.elim hfalse⟩
  · simp only [hx, hz, true_and, false_and, not_false_eq_true, and_true, or_false]
    constructor
    · rintro ⟨p, _, hu⟩; have hp_eq : p = pL := (hu pL (Or.inl rfl)).symm; subst hp_eq
      exact Or.inr fun a ha ↦ hpL3 a (hu _ (Or.inr (Or.inr ⟨a, ha, rfl⟩))).symm
    · rintro (⟨_, hnx, _⟩ | h0)
      · exact absurd trivial (hnx trivial)
      · refine ⟨pL, Or.inl rfl, fun q hq ↦ ?_⟩
        rcases hq with rfl | ⟨hz', hmz, rfl⟩ | ⟨a, ha, rfl⟩
        · rfl
        · exact absurd ⟨hz', hmz⟩ hz
        · exact absurd ha (h0 a)
  · simp only [hx, hz, true_and, false_and, not_false_eq_true, and_true, false_or]
    constructor
    · rintro ⟨p, _, hu⟩; have hp_eq : p = pR := (hu pR (Or.inr (Or.inl rfl))).symm; subst hp_eq
      exact Or.inr fun a ha ↦ hpR3 a (hu _ (Or.inr (Or.inr ⟨a, ha, rfl⟩))).symm
    · rintro (⟨_, _, hnz⟩ | h0)
      · exact absurd trivial (hnz trivial)
      · refine ⟨pR, Or.inr (Or.inl rfl), fun q hq ↦ ?_⟩
        rcases hq with ⟨hx', hmx, rfl⟩ | rfl | ⟨a, ha, rfl⟩
        · exact absurd ⟨hx', hmx⟩ hx
        · rfl
        · exact absurd ha (h0 a)
  · have hnx : 0 < x → binWord₂ (x - 1) y z ∉ ulamSet := fun h1 h2 ↦ hx ⟨h1, h2⟩
    have hnz : 0 < z → binWord₂ x y (z - 1) ∉ ulamSet := fun h1 h2 ↦ hz ⟨h1, h2⟩
    simp only [hx, hz, false_and, or_self, and_false, or_false]
    constructor
    · rintro ⟨p, (⟨hx', hmx, _⟩ | ⟨hz', hmz, _⟩ | ⟨a, ha, rfl⟩), hu⟩
      · exact absurd ⟨hx', hmx⟩ hx
      · exact absurd ⟨hz', hmz⟩ hz
      · refine ⟨⟨a, ?_⟩, hnx, hnz⟩; rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨ha, fun b hb ↦ hinj b a (hu _ (Or.inr (Or.inr ⟨b, hb, rfl⟩)))⟩
    · rintro ⟨⟨a, ha⟩, _⟩; rw [Finset.eq_singleton_iff_unique_mem] at ha
      refine ⟨(binWord₁ x a, binWord₁ (y - a) z), Or.inr (Or.inr ⟨a, ha.1, rfl⟩), ?_⟩
      rintro q (⟨hx', hmx, rfl⟩ | ⟨hz', hmz, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact absurd ⟨hx', hmx⟩ hx
      · exact absurd ⟨hz', hmz⟩ hz
      · rw [ha.2 b hb]

/-- `culamCount y x z` equals the number of `a ≤ y` for which both `binWord₁ x a` and
`binWord₁ (y - a) z` belong to `ulamSet`. -/
theorem culamCount_eq_card_binWord₁ (y x z : ℕ) :
    culamCount y x z =
      ((Finset.range (y + 1)).filter fun a ↦
        binWord₁ x a ∈ ulamSet ∧ binWord₁ (y - a) z ∈ ulamSet).card := by
  rw [culamCount_def, oneOneSplits_def]
  refine Finset.card_bij (fun a _ ↦ a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ h) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, binWord₁_mem_ulamSet_iff_land_eq_zero] at ha ⊢
    exact ha
  · simp only [Finset.mem_filter, Finset.mem_range, binWord₁_mem_ulamSet_iff_land_eq_zero] at hb ⊢
    exact ⟨b, hb, rfl⟩

/-- Outside the diagonal `x + z = y`, every `(1, 1)` split produces two distinct Ulam words,
so `distinctOneOneSplits x y z = oneOneSplits x y z`. -/
theorem distinctOneOneSplits_eq_oneOneSplits_of_ne {x y z : ℕ} (h : x + z ≠ y) :
    distinctOneOneSplits x y z = oneOneSplits x y z := by
  rw [distinctOneOneSplits_def, Finset.filter_eq_self]
  intro a ha; rw [mem_oneOneSplits_iff] at ha; rintro ⟨rfl, rfl⟩; omega

/-! ### Bounds on `oneOneSplits` and preliminary cases -/

private theorem land_two_mul_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a) = 0 ↔ (x / 2) &&& a = 0 := by
  rw [show 2 * a = Nat.bit false a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]; simp

private theorem two_mul_land_eq_zero_iff (a z : ℕ) :
    (2 * a) &&& z = 0 ↔ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_eq_zero_iff, Nat.land_comm]

private theorem land_two_mul_add_one_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a + 1) = 0 ↔ x % 2 = 0 ∧ (x / 2) &&& a = 0 := by
  rw [show 2 * a + 1 = Nat.bit true a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]
  rw [Nat.bit_eq_zero_iff, Bool.and_true, Nat.mod_two_of_bodd]; cases x.bodd <;> simp

private theorem two_mul_add_one_land_eq_zero_iff (a z : ℕ) :
    (2 * a + 1) &&& z = 0 ↔ z % 2 = 0 ∧ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_add_one_eq_zero_iff, Nat.land_comm]

private theorem card_filter_even_eq_of_iff (s t : Finset ℕ)
    (h1 : ∀ a ∈ s, a % 2 = 0 → a / 2 ∈ t) (h2 : ∀ b ∈ t, 2 * b ∈ s) :
    (s.filter fun a ↦ a % 2 = 0).card = t.card :=
  Finset.card_nbij' (fun a ↦ a / 2) (fun b ↦ 2 * b)
    (fun a ha ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha; exact h1 a ha.1 ha.2)
    (fun b hb ↦ by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨h2 b hb, by omega⟩)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; dsimp only; omega)
    (fun _ _ ↦ by dsimp only; omega)

private theorem card_filter_odd_eq_of_iff (s t : Finset ℕ)
    (h1 : ∀ a ∈ s, a % 2 ≠ 0 → a / 2 ∈ t) (h2 : ∀ b ∈ t, 2 * b + 1 ∈ s) :
    (s.filter fun a ↦ ¬ a % 2 = 0).card = t.card :=
  Finset.card_nbij' (fun a ↦ a / 2) (fun b ↦ 2 * b + 1)
    (fun a ha ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha; exact h1 a ha.1 ha.2)
    (fun b hb ↦ by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨h2 b hb, by omega⟩)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; dsimp only; omega)
    (fun _ _ ↦ by dsimp only; omega)

private theorem card_oneOneSplits_two_mul (x y' z : ℕ) :
    (oneOneSplits x (2 * y') z).card =
      (oneOneSplits (x / 2) y' (z / 2)).card +
        if x % 2 = 0 ∧ z % 2 = 0 ∧ 0 < y' then
          (oneOneSplits (x / 2) (y' - 1) (z / 2)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 * y') z) (· % 2 = 0)]
  congr 1
  · refine card_filter_even_eq_of_iff _ _ (fun a ha hae ↦ ?_) (fun b hb ↦ ?_)
    · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
      rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff] at h2
      rw [show 2 * y' - a = 2 * (y' - a / 2) by omega, two_mul_land_eq_zero_iff] at h3
      exact ⟨by omega, h2, h3⟩
    · rw [mem_oneOneSplits_iff] at hb ⊢
      exact ⟨by omega, (land_two_mul_eq_zero_iff x b).mpr hb.2.1,
        by rw [show 2 * y' - 2 * b = 2 * (y' - b) by omega, two_mul_land_eq_zero_iff]; exact hb.2.2⟩
  · split_ifs with hcond
    · refine card_filter_odd_eq_of_iff _ _ (fun a ha hao ↦ ?_) (fun b hb ↦ ?_)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
        rw [show 2 * y' - a = 2 * (y' - 1 - a / 2) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff] at h3
        exact ⟨by omega, h2.2, h3.2⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_add_one_eq_zero_iff x b).mpr ⟨hcond.1, hb.2.1⟩, ?_⟩
        rw [show 2 * y' - (2 * b + 1) = 2 * (y' - 1 - b) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff]
        exact ⟨hcond.2.1, hb.2.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hao; rw [mem_oneOneSplits_iff] at ha
      have h1 := ha.1; have h2 := ha.2.1; have h3 := ha.2.2
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
      rw [show 2 * y' - a = 2 * ((2 * y' - a) / 2) + 1 by omega,
        two_mul_add_one_land_eq_zero_iff] at h3
      omega

private theorem card_oneOneSplits_two_mul_add_one (x y' z : ℕ) :
    (oneOneSplits x (2 * y' + 1) z).card =
      (if z % 2 = 0 then (oneOneSplits (x / 2) y' (z / 2)).card else 0) +
      (if x % 2 = 0 then (oneOneSplits (x / 2) y' (z / 2)).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 * y' + 1) z) (· % 2 = 0)]
  congr 1
  · split_ifs with hz
    · refine card_filter_even_eq_of_iff _ _ (fun a ha hae ↦ ?_) (fun b hb ↦ ?_)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff] at h2
        rw [show 2 * y' + 1 - a = 2 * (y' - a / 2) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff] at h3
        exact ⟨by omega, h2, h3.2⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_eq_zero_iff x b).mpr hb.2.1, ?_⟩
        rw [show 2 * y' + 1 - 2 * b = 2 * (y' - b) + 1 by omega, two_mul_add_one_land_eq_zero_iff]
        exact ⟨hz, hb.2.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hae; rw [mem_oneOneSplits_iff] at ha; have h3 := ha.2.2
      rw [show 2 * y' + 1 - a = 2 * ((2 * y' + 1 - a) / 2) + 1 by omega,
        two_mul_add_one_land_eq_zero_iff] at h3; exact hz h3.1
  · split_ifs with hx
    · refine card_filter_odd_eq_of_iff _ _ (fun a ha hao ↦ ?_) (fun b hb ↦ ?_)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
        rw [show 2 * y' + 1 - a = 2 * (y' - a / 2) by omega, two_mul_land_eq_zero_iff] at h3
        exact ⟨by omega, h2.2, h3⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_add_one_eq_zero_iff x b).mpr ⟨hx, hb.2.1⟩, ?_⟩
        rw [show 2 * y' + 1 - (2 * b + 1) = 2 * (y' - b) by omega, two_mul_land_eq_zero_iff]
        exact hb.2.2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hao; rw [mem_oneOneSplits_iff] at ha; have h2 := ha.2.1
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2; exact hx h2.1

private theorem card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one :
    ∀ k u v y : ℕ, u + v = 2 ^ k - 1 → y < 2 ^ k → (oneOneSplits u y v).card = 1
  | 0, u, v, y, _, hy => by
    obtain rfl : y = 0 := by omega
    have hs : oneOneSplits u 0 v = {0} := by
      ext a; simp only [mem_oneOneSplits_iff, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; simp⟩
    rw [hs, Finset.card_singleton]
  | k + 1, u, v, y, huv, hy => by
    have huv_odd : (u + v) % 2 = 1 := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [huv, pow_succ']; omega
    rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · rw [card_oneOneSplits_two_mul]
      simp only [show ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ 0 < y') by omega, ↓reduceIte, Nat.add_zero]
      exact card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k (u / 2) (v / 2) y'
        (by rw [pow_succ'] at huv; omega) (by rw [pow_succ'] at hy; omega)
    · rw [card_oneOneSplits_two_mul_add_one]
      have ih := card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k (u / 2) (v / 2) y'
        (by rw [pow_succ'] at huv; omega) (by rw [pow_succ'] at hy; omega)
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv
      · omega
      · simp [hu, hv, ih]
      · simp [hu, hv, ih]
      · omega

private theorem div_two_add_div_two_lt {x z P : ℕ}
    (hxz : x + z < P * 2 - 1) (hodd : x % 2 = 1 ∨ z % 2 = 1) : x / 2 + z / 2 < P - 1 := by omega

private theorem two_le_card_oneOneSplits_two_pow :
    ∀ k x z : ℕ, x + z < 2 ^ (k + 1) - 1 → 2 ≤ (oneOneSplits x (2 ^ k) z).card
  | 0, x, z, hxz => by
    obtain rfl : x = 0 := by omega
    obtain rfl : z = 0 := by omega
    have hs : oneOneSplits 0 (2 ^ 0) 0 = {0, 1} := by
      ext a; simp only [pow_zero, mem_oneOneSplits_iff, Nat.zero_and, Nat.and_zero, and_true,
        Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hs]; decide
  | k + 1, x, z, hxz => by
    rw [pow_succ', card_oneOneSplits_two_mul]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · simp only [hx, hz, Nat.two_pow_pos k, and_self, ↓reduceIte]
      have hdiv : x / 2 + z / 2 ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ'] at hxz; omega
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · have h1 := card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one (k + 1) (x / 2) (z / 2)
          (2 ^ k) heq (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
        have h2 := card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one (k + 1) (x / 2) (z / 2)
          (2 ^ k - 1) heq
          (by have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
              omega)
        omega
      · have ih := two_le_card_oneOneSplits_two_pow k (x / 2) (z / 2) hlt; omega
    all_goals
      simp only [hx, hz, Nat.reduceEqDiff, false_and, and_false, ↓reduceIte, Nat.add_zero]
      exact two_le_card_oneOneSplits_two_pow k (x / 2) (z / 2)
        (div_two_add_div_two_lt (by rw [← pow_succ]; exact hxz) (by omega))

private theorem card_oneOneSplits_ne_one_of_add_lt_aux :
    ∀ y k x z : ℕ, 2 ^ k ≤ y → y < 2 ^ (k + 1) → x + z < 2 ^ (k + 1) - 1 →
      (oneOneSplits x y z).card ≠ 1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro k x z hlo hhi hxz
    rcases eq_or_lt_of_le hlo with rfl | hlt_y
    · have := two_le_card_oneOneSplits_two_pow k x z hxz; omega
    · cases k with
      | zero => simp at hlt_y hhi; omega
      | succ m =>
        rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
        · have hy'_gt : 2 ^ m < y' := by rw [pow_succ'] at hlt_y; omega
          have hy'_lt : y' < 2 ^ (m + 1) := by rw [pow_succ'] at hhi; omega
          rw [card_oneOneSplits_two_mul]
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one z with hz | hz
          · simp only [hx, hz, show 0 < y' by omega, and_self, ↓reduceIte]
            have hdiv : x / 2 + z / 2 ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ'] at hxz; omega
            rcases eq_or_lt_of_le hdiv with heq | hdiv_lt
            · have h1 := card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one (m + 1) (x / 2) (z / 2)
                y' heq hy'_lt
              have h2 := card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one (m + 1) (x / 2) (z / 2)
                (y' - 1) heq (by omega)
              omega
            · have h1 := ih y' (by omega) m (x / 2) (z / 2) (by omega) hy'_lt hdiv_lt
              have h2 := ih (y' - 1) (by omega) m (x / 2) (z / 2) (by omega) (by omega) hdiv_lt
              omega
          all_goals
            simp only [hx, hz, Nat.reduceEqDiff, false_and, and_false, ↓reduceIte, Nat.add_zero]
            exact ih y' (by omega) m (x / 2) (z / 2) (by omega) hy'_lt
              (div_two_add_div_two_lt (by rw [← pow_succ]; exact hxz) (by omega))
        · have hy'_lo : 2 ^ m ≤ y' := by rw [pow_succ'] at hlt_y; omega
          have hy'_lt : y' < 2 ^ (m + 1) := by rw [pow_succ'] at hhi; omega
          rw [card_oneOneSplits_two_mul_add_one]
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one z with hz | hz
          · simp only [hx, hz, ↓reduceIte]; omega
          · simp only [hx, hz, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_add]
            exact ih y' (by omega) m (x / 2) (z / 2) hy'_lo hy'_lt
              (div_two_add_div_two_lt (by rw [← pow_succ]; exact hxz) (by omega))
          · simp only [hx, hz, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]
            exact ih y' (by omega) m (x / 2) (z / 2) hy'_lo hy'_lt
              (div_two_add_div_two_lt (by rw [← pow_succ]; exact hxz) (by omega))
          · simp [hx, hz]

/-- Whenever `2 ^ k ≤ y < 2 ^ (k + 1)` and `x + z < 2 ^ (k + 1) - 1`, `oneOneSplits x y z`
never has cardinality `1`. -/
theorem card_oneOneSplits_ne_one_of_add_lt {x y z k : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hxz : x + z < 2 ^ (k + 1) - 1) :
    (oneOneSplits x y z).card ≠ 1 :=
  card_oneOneSplits_ne_one_of_add_lt_aux y k x z hlo hhi hxz

private theorem binWord₂_not_mem_ulamSet_of_add_lt :
    ∀ n x y z : ℕ, x + z = n → x + z < y → binWord₂ x y z ∉ ulamSet
  | n, x, y, z, hsum, hlt => by
    have hy : 0 < y := by omega
    have hlo : 2 ^ Nat.log 2 y ≤ y := Nat.pow_log_le_self 2 (by omega)
    have hhi : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
    have hcard_ne : (distinctOneOneSplits x y z).card ≠ 1 := by
      rw [distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega)]
      exact card_oneOneSplits_ne_one_of_add_lt hlo hhi (by omega)
    rw [mem_ulamSet_binWord₂_iff_update, isPseudoUlam_iff, isProbablyNotUlam_iff]
    rintro (⟨h1, _⟩ | ⟨_, hxor⟩)
    · exact hcard_ne h1
    · rcases hxor with ⟨⟨hx, hm⟩, _⟩ | ⟨⟨hz, hm⟩, _⟩
      · exact binWord₂_not_mem_ulamSet_of_add_lt (n - 1) (x - 1) y z (by omega) (by omega) hm
      · exact binWord₂_not_mem_ulamSet_of_add_lt (n - 1) x y (z - 1) (by omega) (by omega) hm
  termination_by n => n

/-- If `binWord₂ x y z` is in `ulamSet`, then `y ≤ x + z`. -/
theorem not_too_small {x y z : ℕ} (hw : binWord₂ x y z ∈ ulamSet) : y ≤ x + z := by
  by_contra hlt; exact binWord₂_not_mem_ulamSet_of_add_lt (x + z) x y z rfl (by omega) hw

private theorem easy_cases_zero_aux :
    ∀ n x z : ℕ, x + z = n → (binWord₂ x 0 z ∈ ulamSet ↔ Odd (x + z))
  | 0, x, z, hsum => by
    obtain rfl : x = 0 := by omega
    obtain rfl : z = 0 := by omega
    have hd : distinctOneOneSplits 0 0 0 = ∅ := by
      ext a; simp only [mem_distinctOneOneSplits_iff, Nat.le_zero, Finset.notMem_empty, iff_false]
      omega
    rw [mem_ulamSet_binWord₂_iff_update]; simp [hd]
  | n + 1, x, z, hsum => by
    have hd : distinctOneOneSplits x 0 z = {0} := by
      ext a; simp only [mem_distinctOneOneSplits_iff, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; refine ⟨rfl, by simp, by simp, by omega⟩⟩
    rw [mem_ulamSet_binWord₂_iff_update, isPseudoUlam_iff, isProbablyNotUlam_iff, hd,
      Finset.card_singleton]
    simp only [true_and, Nat.one_ne_zero, false_and, or_false, Nat.odd_iff]
    constructor
    · intro ⟨hx, hz⟩; by_contra hev
      rcases eq_or_ne x 0 with rfl | hx0
      · exact hz (by omega) ((easy_cases_zero_aux n 0 (z - 1) (by omega)).mpr
          (by rw [Nat.odd_iff]; omega))
      · exact hx (Nat.pos_of_ne_zero hx0) ((easy_cases_zero_aux n (x - 1) z (by omega)).mpr
          (by rw [Nat.odd_iff]; omega))
    · intro hodd
      exact ⟨fun hx ↦ by rw [easy_cases_zero_aux n (x - 1) z (by omega), Nat.odd_iff]; omega,
        fun hz ↦ by rw [easy_cases_zero_aux n x (z - 1) (by omega), Nat.odd_iff]; omega⟩

/-- Characterization of Ulam words with `y = 0`: `binWord₂ x 0 z ∈ ulamSet ↔ Odd (x + z)`. -/
theorem easy_cases_zero (x z : ℕ) : binWord₂ x 0 z ∈ ulamSet ↔ Odd (x + z) :=
  easy_cases_zero_aux (x + z) x z rfl

private theorem card_distinctOneOneSplits_one_of_one_lt {x z : ℕ} (h : 1 < x + z) :
    (distinctOneOneSplits x 1 z).card =
      (if z % 2 = 0 then 1 else 0) + (if x % 2 = 0 then 1 else 0) := by
  rw [distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega)]
  have h0 : 0 ∈ oneOneSplits x 1 z ↔ z % 2 = 0 := by
    simp only [mem_oneOneSplits_iff, Nat.zero_le, Nat.and_zero, Nat.sub_zero, true_and]
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, two_mul_add_one_land_eq_zero_iff]; simp
  have h1 : 1 ∈ oneOneSplits x 1 z ↔ x % 2 = 0 := by
    simp only [mem_oneOneSplits_iff, le_refl, Nat.sub_self, Nat.zero_and, and_true, true_and]
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, land_two_mul_add_one_eq_zero_iff]; simp
  have hr2 : Finset.range 2 = insert 0 ({1} : Finset ℕ) := by decide
  have hsub : oneOneSplits x 1 z =
      ((insert 0 ({1} : Finset ℕ)).filter fun a ↦ a ∈ oneOneSplits x 1 z) := by
    ext a; simp only [Finset.mem_filter, ← hr2, Finset.mem_range]
    exact ⟨fun ha ↦ ⟨Nat.lt_succ_of_le (mem_oneOneSplits_iff.mp ha).1, ha⟩, fun ha ↦ ha.2⟩
  rw [hsub, Finset.filter_insert, Finset.filter_singleton]
  simp only [h0, h1]; split_ifs <;> simp

private theorem easy_cases_one_aux :
    ∀ n x z : ℕ, x + z = n → (binWord₂ x 1 z ∈ ulamSet ↔ Odd (x + z) ∧ 1 < x + z)
  | 0, x, z, hsum => by
    obtain rfl : x = 0 := by omega
    obtain rfl : z = 0 := by omega
    have hnot : binWord₂ 0 1 0 ∉ ulamSet := fun h ↦ by have := not_too_small h; omega
    simp [hnot]
  | 1, x, z, hsum => by
    have hnot : binWord₂ x 1 z ∉ ulamSet := by
      have hd : distinctOneOneSplits x 1 z = ∅ := by
        ext a; simp only [mem_distinctOneOneSplits_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hle, hxa, hza, hne⟩; interval_cases a
        · rw [Nat.sub_zero, show (1 : ℕ) = 2 * 0 + 1 from rfl,
            two_mul_add_one_land_eq_zero_iff] at hza; exact hne ⟨by omega, by omega⟩
        · rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, land_two_mul_add_one_eq_zero_iff] at hxa
          exact hne ⟨by omega, by omega⟩
      rw [mem_ulamSet_binWord₂_iff_update, isPseudoUlam_iff, isProbablyNotUlam_iff, hd,
        Finset.card_empty]
      simp only [Nat.zero_ne_one, false_and, true_and, false_or]
      rintro (⟨⟨_, hm⟩, _⟩ | ⟨⟨_, hm⟩, _⟩) <;> exact absurd (not_too_small hm) (by omega)
    simp [hnot, hsum]
  | n + 2, x, z, hsum => by
    have hgt : 1 < x + z := by omega
    rw [mem_ulamSet_binWord₂_iff_update, isPseudoUlam_iff, isProbablyNotUlam_iff,
      card_distinctOneOneSplits_one_of_one_lt hgt]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · simp only [hx, hz, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, false_and, or_self,
        false_iff, not_and, not_lt]
      intro hodd; rw [Nat.odd_iff] at hodd; omega
    · have hodd : Odd (x + z) := by rw [Nat.odd_iff]; omega
      simp only [hx, hz, ↓reduceIte, Nat.one_ne_zero, true_and, hodd, hgt, and_self, iff_true]
      exact Or.inl
        ⟨fun _ ↦ by rw [easy_cases_one_aux (n + 1) (x - 1) z (by omega), Nat.odd_iff]; omega,
         fun _ ↦ by rw [easy_cases_one_aux (n + 1) x (z - 1) (by omega), Nat.odd_iff]; omega⟩
    · have hodd : Odd (x + z) := by rw [Nat.odd_iff]; omega
      simp only [hx, hz, ↓reduceIte, Nat.one_ne_zero, true_and, hodd, hgt, and_self, iff_true]
      exact Or.inl
        ⟨fun _ ↦ by rw [easy_cases_one_aux (n + 1) (x - 1) z (by omega), Nat.odd_iff]; omega,
         fun _ ↦ by rw [easy_cases_one_aux (n + 1) x (z - 1) (by omega), Nat.odd_iff]; omega⟩
    · have hev : ¬ Odd (x + z) := by rw [Nat.odd_iff]; omega
      simp only [hx, hz, hev, hgt, and_true, iff_false]
      rcases eq_or_ne (x + z) 2 with h2 | hgt2
      · obtain rfl : x = 1 := by omega
        obtain rfl : z = 1 := by omega
        have hm1 : binWord₂ 0 1 1 ∉ ulamSet := by rw [easy_cases_one_aux 1 0 1 rfl]; omega
        have hm2 : binWord₂ 1 1 0 ∉ ulamSet := by rw [easy_cases_one_aux 1 1 0 rfl]; omega
        simp [hm1, hm2]
      · have hm1 : binWord₂ (x - 1) 1 z ∈ ulamSet := by
          rw [easy_cases_one_aux (n + 1) (x - 1) z (by omega), Nat.odd_iff]; omega
        have hm2 : binWord₂ x 1 (z - 1) ∈ ulamSet := by
          rw [easy_cases_one_aux (n + 1) x (z - 1) (by omega), Nat.odd_iff]; omega
        simp [show 0 < x by omega, show 0 < z by omega, hm1, hm2]

/-- Characterization of Ulam words with `y = 1`:
`binWord₂ x 1 z ∈ ulamSet ↔ Odd (x + z) ∧ 1 < x + z`. -/
theorem easy_cases_one (x z : ℕ) : binWord₂ x 1 z ∈ ulamSet ↔ Odd (x + z) ∧ 1 < x + z :=
  easy_cases_one_aux (x + z) x z rfl

/-! ### Zumkeller numbers and witnesses -/

/-- A positive integer `y` is a (binary) *Zumkeller number* (OEIS A089633; Shevelev 2011) if its
binary expansion contains at most one `0` digit (distinct from divisor-partition Zumkeller
numbers `Nat.IsZumkeller` in `PaperLib.NumberTheory.ArithmeticFunction.Zumkeller`). -/
def IsZumkeller (y : ℕ) : Prop := 0 < y ∧ (Nat.digits 2 y).count 0 ≤ 1

/-- Definitional expansion of `IsZumkeller`. -/
theorem isZumkeller_def (y : ℕ) : IsZumkeller y = (0 < y ∧ (Nat.digits 2 y).count 0 ≤ 1) := rfl

/-- Equivalence characterizing `IsZumkeller`. -/
@[simp] theorem isZumkeller_iff {y : ℕ} : IsZumkeller y ↔ 0 < y ∧ (Nat.digits 2 y).count 0 ≤ 1 :=
  Iff.rfl

private theorem count_zero_add_sum_eq_length :
    ∀ L : List ℕ, (∀ d ∈ L, d < 2) → L.count 0 + L.sum = L.length
  | [], _ => rfl
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have ih := count_zero_add_sum_eq_length L fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    interval_cases d <;> simp <;> omega

private theorem count_zero_digits_two_eq_popcount {y k : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    (Nat.digits 2 y).count 0 = (2 ^ (k + 1) - 1 - y).popcount := by
  have hy0 : y ≠ 0 := by have hpow : 0 < 2 ^ k := Nat.two_pow_pos k; omega
  have hlen : (Nat.digits 2 y).length = k + 1 := by
    rw [Nat.length_digits 2 y (by decide) hy0, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  have hsum := count_zero_add_sum_eq_length (Nat.digits 2 y)
    fun d hd ↦ Nat.digits_lt_base (by decide) hd
  rw [hlen, ← Nat.popcount_eq_sum_digits_two] at hsum
  have hcomp := Nat.popcount_two_pow_sub_one_sub hhi; omega

/-- Dyadic case characterization of Zumkeller numbers in `[2 ^ k, 2 ^ (k + 1))`. -/
theorem isZumkeller_iff_cases {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    IsZumkeller y ↔
      y = 2 ^ (k + 1) - 1 ∨ (0 < k ∧ y = 2 ^ (k + 1) - 2) ∨
        ∃ a, 0 < a ∧ a < k ∧ y = 2 ^ (k + 1) - 2 ^ a - 1 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Nat.two_pow_pos k) hlo
  rw [isZumkeller_iff, and_iff_right hy_pos, count_zero_digits_two_eq_popcount hlo hhi]
  have hle_iff : (2 ^ (k + 1) - 1 - y).popcount ≤ 1 ↔
      (2 ^ (k + 1) - 1 - y).popcount = 0 ∨ (2 ^ (k + 1) - 1 - y).popcount = 1 := by omega
  rw [hle_iff, Nat.popcount_eq_zero_iff, Nat.popcount_eq_one_iff]
  constructor
  · rintro (h0 | ⟨a, ha⟩)
    · left; omega
    · have ha_lt : a < k := by
        by_contra hge
        have hpow : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ'] at hhi; omega
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inr (Or.inl ⟨ha_lt, by rw [pow_zero] at ha; omega⟩)
      · exact Or.inr (Or.inr ⟨a, Nat.pos_of_ne_zero ha0, ha_lt, by omega⟩)
  · rintro (rfl | ⟨hk, rfl⟩ | ⟨a, _, ha_lt, rfl⟩)
    · left; omega
    · right; exact ⟨0, by rw [pow_zero]; omega⟩
    · right; have hpow : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) ha_lt
      rw [pow_succ'] at hlo hhi; exact ⟨a, by omega⟩

/-- Every Zumkeller number `y` with `2 ^ k ≤ y < 2 ^ (k + 1)` is either `2 ^ (k + 1) - 1`,
`2 ^ (k + 1) - 2` (with `0 < k`), or `2 ^ (k + 1) - 2 ^ a - 1` for some `0 < a < k`. -/
theorem isZumkeller_cases {y k : ℕ} (hy : IsZumkeller y)
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    y = 2 ^ (k + 1) - 1 ∨ (0 < k ∧ y = 2 ^ (k + 1) - 2) ∨
      ∃ a, 0 < a ∧ a < k ∧ y = 2 ^ (k + 1) - 2 ^ a - 1 :=
  (isZumkeller_iff_cases hlo hhi).mp hy

/-- A natural number `y` is a Zumkeller number if and only if `y = 2 ^ m - 2 ^ k - 1` for some
`2 ≤ m` and `k < m`. -/
theorem isZumkeller_iff_exists_two_pow_sub {y : ℕ} :
    IsZumkeller y ↔ ∃ m k, 2 ≤ m ∧ k < m ∧ y = 2 ^ m - 2 ^ k - 1 := by
  constructor
  · intro hy
    have hy0 : y ≠ 0 := by have := hy.1; omega
    let k := Nat.log 2 y
    have hlo : 2 ^ k ≤ y := Nat.pow_log_le_self 2 hy0
    have hhi : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y
    rcases isZumkeller_cases hy hlo hhi with hy_eq | ⟨hk, hy_eq⟩ | ⟨a, _, hak, hy_eq⟩
    · refine ⟨k + 2, k + 1, by omega, by omega, ?_⟩; rw [hy_eq, pow_succ' _ (k + 1)]; omega
    · exact ⟨k + 1, 0, by omega, by omega, by rw [hy_eq, pow_zero]; omega⟩
    · exact ⟨k + 1, a, by omega, by omega, hy_eq⟩
  · rintro ⟨m, k, hm, hkm, rfl⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show r + 1 + 1 = r + 2 by omega] at hkm ⊢
    rcases eq_or_lt_of_le (by omega : k ≤ r + 1) with rfl | hk_lt
    · have heq : 2 ^ (r + 2) - 2 ^ (r + 1) - 1 = 2 ^ (r + 1) - 1 := by
        rw [pow_succ' _ (r + 1)]; omega
      rw [heq, isZumkeller_iff_cases (k := r)
        (by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; rw [pow_succ']; omega)
        (by have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega)]
      exact Or.inl rfl
    · have hlo : 2 ^ (r + 1) ≤ 2 ^ (r + 2) - 2 ^ k - 1 := by
        have hpow : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_succ' _ (r + 1), pow_succ' _ r]; omega
      have hhi : 2 ^ (r + 2) - 2 ^ k - 1 < 2 ^ (r + 2) := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpos2 : 1 ≤ 2 ^ (r + 2) := Nat.one_le_two_pow; omega
      rw [isZumkeller_iff_cases hlo hhi]
      rcases eq_or_ne k 0 with rfl | hk0
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_zero, pow_succ' _ (r + 1), pow_succ' _ r]; omega
      · exact Or.inr (Or.inr ⟨k, Nat.pos_of_ne_zero hk0, by omega, rfl⟩)

/-- `5` is a Zumkeller number (`5 = 101₂`). -/
theorem isZumkeller_five : IsZumkeller 5 := by
  rw [isZumkeller_iff]; refine ⟨by decide, ?_⟩; decide

/-- `9` is not a Zumkeller number (`9 = 1001₂`). -/
theorem not_isZumkeller_nine : ¬ IsZumkeller 9 := by rw [isZumkeller_iff]; decide

/-- `0` is not a Zumkeller number. -/
theorem not_isZumkeller_zero : ¬ IsZumkeller 0 := by rw [isZumkeller_iff]; omega

/-- Non-vacuity witness: there exists `y > 0` and `(x, z) ∈ ulamPairSet y`. -/
theorem exists_mem_ulamPairSet : ∃ y : ℕ, ∃ p : ℕ × ℕ, 0 < y ∧ p ∈ ulamPairSet y :=
  ⟨1, (2, 1), by decide, by
    rw [mem_ulamPairSet_iff, easy_cases_one]; exact ⟨⟨1, by omega⟩, by decide⟩⟩

/-- Non-tautology witness: there exists `y` and `(x, z) ∉ ulamPairSet y`. -/
theorem exists_not_mem_ulamPairSet : ∃ y : ℕ, ∃ p : ℕ × ℕ, p ∉ ulamPairSet y :=
  ⟨1, (0, 0), by rw [mem_ulamPairSet_iff, easy_cases_one]; omega⟩

end Papers.arxiv_2211_14229
