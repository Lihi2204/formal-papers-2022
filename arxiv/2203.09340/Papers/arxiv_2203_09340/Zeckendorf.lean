module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2203_09340.Recurrence

/-!
# Generalized Zeckendorf Digit Sequences, Ordering, and Enumeration

Lean 4 formalization of the digit-sequence, shortlex-ordering, and enumeration portion of
Section 4 (`def:valid`, `prop:validz`, `prop:zcount`, `cor:zcount`, `TreeStuff.tex`, lines
543–626) of Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent
Sequences* (`arXiv:2203.09340v2`).

## Main declarations

* `trailingZeros`: number of trailing zero digits at the least-significant end.
* `IsAZeckWord`, `IsAZeckTail`,
  `IsStrictAZeckWord`, `erratum_defValid_counterexample`:
  repaired (`M ≥ 0`, nonempty) `a`-valid sequences (MSD-first), automaton equivalence, and the
  `def:valid` `M = 0` counterexample on `LinearRecSpec.constMul 2 le_rfl`.
* `card_filter_mu_sub_one_le`, `ncard_allowed_after_zeros`:
  `Λ_{m+1}` allowed continuation digits after `m` zeroes (`prop:validz`).
* `AZeckWord`, `aZeckSet`, `wordFinsetLe`:
  shortlex-ordered carrier `Z_a` (`LinearOrder`, `WellFoundedLT`) and length-bounded finsets.
* `card_wordFinsetLe`, `ncard_aZeckWord_length_le`,
  `ncard_aZeckSet_length_le`: exact count `a_t - 1` (`prop:zcount`).
* `aZeckRank`, `aZeckNth`,
  `aZeckOrderIsoNat`, `aZeckOrderIso`,
  `aZeckRep`, `length_aZeckRep_of_seq_le_lt`,
  `digits_aZeckRep_seq`: `ℕ+ ≃o AZeckWord a`, `aZeckRep`, `cor:zcount`, and
  `[1] ++ replicate t 0` for `a_t`.

## Formalization Notes

* `def:valid` (`TreeStuff.tex`, line 563, `arXiv:2203.09340v2`): writes "a positive integer `M`"
  for `d_M, ..., d_0`, which requires `M ≥ 1` (`1 < d.length`) and excludes 1-digit sequences
  (`M = 0`), breaking `prop:zcount` at `t = 1` (`0 ≠ a_1 - 1 = Λ - 1`), `cor:zcount` at `t = 0`,
  and `prop:placeval` at `a_0 = 1`. Formalized via `IsStrictAZeckWord` and refuted in
  `erratum_defValid_counterexample`; repaired by `IsAZeckWord` (`d ≠ []`).
* `cor:zcount` (`TreeStuff.tex`, lines 622, 625): minor typos `n` for `N` and "`t` digits" for
  "`t + 1` digits" in the proof prose.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

section TrailingZeros

/-- Number of leading zeroes at the start of a list of natural numbers. -/
def leadingZeros : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x = 0 then leadingZeros xs + 1 else 0

/-- `leadingZeros` of the empty list is `0`. -/
@[simp] theorem leadingZeros_nil : leadingZeros [] = 0 := rfl
/-- `leadingZeros (0 :: xs) = leadingZeros xs + 1`. -/
@[simp] theorem leadingZeros_cons_zero (xs : List ℕ) :
    leadingZeros (0 :: xs) = leadingZeros xs + 1 := rfl
/-- `leadingZeros (x :: xs) = 0` when `x ≠ 0`. -/
@[simp] theorem leadingZeros_cons_ne_zero {x : ℕ} (hx : x ≠ 0) (xs : List ℕ) :
    leadingZeros (x :: xs) = 0 := by simp [leadingZeros, hx]
@[simp] private theorem leadingZeros_replicate_zero (n : ℕ) :
    leadingZeros (List.replicate n 0) = n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
private theorem leadingZeros_le_length (d : List ℕ) : leadingZeros d ≤ d.length := by
  induction d with | nil => simp | cons x xs ih => by_cases hx : x = 0 <;> simp [hx]; omega

/-- Number of consecutive trailing zero digits at the least-significant (right) end of `d`. -/
def trailingZeros (d : List ℕ) : ℕ := leadingZeros d.reverse
/-- Definitional equality for `trailingZeros`. -/
theorem trailingZeros_def (d : List ℕ) : trailingZeros d = leadingZeros d.reverse := rfl
/-- `trailingZeros [] = 0`. -/
@[simp] theorem trailingZeros_nil : trailingZeros [] = 0 := rfl
/-- Appending `0` increments `trailingZeros`. -/
@[simp] theorem trailingZeros_append_zero (d : List ℕ) :
    trailingZeros (d ++ [0]) = trailingZeros d + 1 := by simp [trailingZeros_def]
/-- Appending a nonzero digit resets `trailingZeros` to `0`. -/
@[simp] theorem trailingZeros_append_ne_zero (d : List ℕ) {x : ℕ} (hx : x ≠ 0) :
    trailingZeros (d ++ [x]) = 0 := by simp [trailingZeros_def, hx]
/-- Appending `n` zeroes adds `n` to `trailingZeros`. -/
@[simp] theorem trailingZeros_append_replicate_zero (d : List ℕ) (n : ℕ) :
    trailingZeros (d ++ List.replicate n 0) = trailingZeros d + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, trailingZeros_append_zero, ih]
    omega
/-- `trailingZeros` of `n` zeroes is `n`. -/
@[simp] theorem trailingZeros_replicate_zero (n : ℕ) :
    trailingZeros (List.replicate n 0) = n := by
  rw [← List.nil_append (List.replicate n 0), trailingZeros_append_replicate_zero,
    trailingZeros_nil, zero_add]
/-- `trailingZeros` of a singleton `[x]`. -/
theorem trailingZeros_singleton (x : ℕ) : trailingZeros [x] = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · subst hx; exact trailingZeros_replicate_zero 1
  · simpa using trailingZeros_append_ne_zero [] hx
/-- `trailingZeros d` never exceeds `d.length`. -/
theorem trailingZeros_le_length (d : List ℕ) : trailingZeros d ≤ d.length := by
  rw [trailingZeros_def, ← List.length_reverse]; exact leadingZeros_le_length d.reverse
/-- If `d` contains a nonzero digit, then `trailingZeros d < d.length`. -/
theorem trailingZeros_lt_length {d : List ℕ} (h : ∃ x ∈ d, x ≠ 0) :
    trailingZeros d < d.length := by
  suffices key : ∀ l : List ℕ, (∃ x ∈ l, x ≠ 0) → leadingZeros l < l.length by
    rw [trailingZeros_def, ← List.length_reverse]
    obtain ⟨x, hx, hne⟩ := h; exact key d.reverse ⟨x, List.mem_reverse.mpr hx, hne⟩
  intro l hl; induction l with
  | nil => obtain ⟨_, hm, _⟩ := hl; simp at hm
  | cons y ys ih =>
    by_cases hy : y = 0
    · subst hy; obtain ⟨x, hx, hne⟩ := hl
      rcases List.mem_cons.mp hx with rfl | hm
      · exact absurd rfl hne
      · simp only [leadingZeros_cons_zero, List.length_cons]
        exact Nat.succ_lt_succ (ih ⟨x, hm, hne⟩)
    · simp [hy]
/-- Decomposing `d` into its non-trailing-zero prefix and `trailingZeros d` trailing zeroes. -/
theorem eq_take_append_replicate_trailingZeros (d : List ℕ) :
    d = d.take (d.length - trailingZeros d) ++ List.replicate (trailingZeros d) 0 := by
  suffices h : ∀ l : List ℕ, l = List.replicate (leadingZeros l) 0 ++ l.drop (leadingZeros l) by
    have hrev := congrArg List.reverse (h d.reverse)
    rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate,
      List.reverse_drop, List.length_reverse] at hrev
    simpa [trailingZeros_def] using hrev
  intro l; induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; simp only [leadingZeros_cons_zero, List.drop_succ_cons, List.replicate_succ,
        List.cons_append]; exact congrArg (0 :: ·) ih
    · simp [hx]
/-- Dropping all trailing zeroes leaves a list with `0` trailing zeroes. -/
theorem trailingZeros_take_sub_trailingZeros (d : List ℕ) :
    trailingZeros (d.take (d.length - trailingZeros d)) = 0 := by
  suffices h : ∀ l : List ℕ, leadingZeros (l.drop (leadingZeros l)) = 0 by
    have hsub : d.length - (d.length - trailingZeros d) = leadingZeros d.reverse :=
      Nat.sub_sub_self (trailingZeros_le_length d)
    have h1 := h d.reverse; rwa [trailingZeros_def, List.reverse_take, hsub]
  intro l; induction l with | nil => simp | cons x xs ih => by_cases hx : x = 0 <;> simp [hx, ih]
end TrailingZeros
section ValidWords
/-- Repaired definition of an `a`-valid digit sequence `d = [d_M, ..., d_0]` (stored MSD-first,
allowing `M ≥ 0`, i.e. `d ≠ []`). -/
def IsAZeckWord (a : LinearRecSpec) (d : List ℕ) : Prop :=
  d ≠ [] ∧ (∀ x ∈ d, x < a.totalLambda) ∧ d.head? ≠ some 0 ∧
    ∀ p < d.length, 0 < p →
      a.mu (d[p]?.getD 0) - 1 ≤ p ∧
        ∀ j < p, p - (a.mu (d[p]?.getD 0) - 1) ≤ j → d[j]?.getD 0 = 0
/-- Definitional equality for `IsAZeckWord`. -/
theorem isAZeckWord_def (a : LinearRecSpec) (d : List ℕ) :
    IsAZeckWord a d =
      (d ≠ [] ∧ (∀ x ∈ d, x < a.totalLambda) ∧ d.head? ≠ some 0 ∧
        ∀ p < d.length, 0 < p →
          a.mu (d[p]?.getD 0) - 1 ≤ p ∧
            ∀ j < p, p - (a.mu (d[p]?.getD 0) - 1) ≤ j → d[j]?.getD 0 = 0) := rfl
instance instDecidableIsAZeckWord (a : LinearRecSpec) (d : List ℕ) :
    Decidable (IsAZeckWord a d) := by rw [isAZeckWord_def]; infer_instance
/-- Literal reading of `TreeStuff.tex` Definition  requiring `M ≥ 1`
(`1 < d.length`, excluding 1-digit sequences). -/
def IsStrictAZeckWord (a : LinearRecSpec) (d : List ℕ) : Prop := 1 < d.length ∧ IsAZeckWord a d
/-- Definitional equality for `IsStrictAZeckWord`. -/
theorem isStrictAZeckWord_def (a : LinearRecSpec) (d : List ℕ) :
    IsStrictAZeckWord a d = (1 < d.length ∧ IsAZeckWord a d) := rfl
/-- Under `IsStrictAZeckWord`, no sequence of length at most `1` is valid. -/
theorem isStrictAZeckWord_false_of_length_le_one (a : LinearRecSpec) {d : List ℕ}
    (hd : d.length ≤ 1) : ¬ IsStrictAZeckWord a d := fun h ↦ absurd h.1 (by omega)
/-- Counterexample demonstrating why `def:valid` requires `M ≥ 0` (`d ≠ []`) rather than `M ≥ 1`:
for `a = LinearRecSpec.constMul 2 le_rfl` and `t = 1`, `IsStrictAZeckWord a` admits `0` sequences
of length at most `1`, whereas `a_1 - 1 = 1`. -/
theorem erratum_defValid_counterexample :
    let a := LinearRecSpec.constMul 2 le_rfl
    Set.ncard { d : List ℕ | IsStrictAZeckWord a d ∧ d.length ≤ 1 } = 0 ∧
      a.seq 1 - 1 = 1 ∧ (0 : ℕ) ≠ a.seq 1 - 1 := by
  intro a
  have hset : { d : List ℕ | IsStrictAZeckWord a d ∧ d.length ≤ 1 } = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, hlen⟩; exact isStrictAZeckWord_false_of_length_le_one a hlen hs
  have hseq : a.seq 1 = 2 := by rw [a.seq_one_eq_totalLambda]; decide
  refine ⟨by rw [hset, Set.ncard_empty], by omega, by omega⟩
/-- Every `a`-valid word is nonempty. -/
theorem IsAZeckWord.ne_nil {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d) : d ≠ [] := hd.1
/-- Every `a`-valid word has positive length. -/
theorem IsAZeckWord.length_pos {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d) :
    0 < d.length := List.length_pos_of_ne_nil hd.ne_nil
/-- Every digit in an `a`-valid word is `< a.totalLambda`. -/
theorem IsAZeckWord.lt_totalLambda {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d)
    {x : ℕ} (hx : x ∈ d) : x < a.totalLambda := hd.2.1 x hx
/-- The leading digit of an `a`-valid word is nonzero. -/
theorem IsAZeckWord.head_ne_zero {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d) :
    d[0]'hd.length_pos ≠ 0 := by
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hd.ne_nil
  have hhead := hd.2.2.1; simp only [hxs, List.head?_cons, ne_eq, Option.some.injEq] at hhead
  simpa [hxs] using hhead
/-- The leading digit of an `a`-valid word is positive. -/
theorem IsAZeckWord.head_pos {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d) :
    0 < d[0]'hd.length_pos := Nat.pos_of_ne_zero hd.head_ne_zero
/-- The empty list is not `a`-valid. -/
@[simp] theorem not_isAZeckWord_nil (a : LinearRecSpec) : ¬ IsAZeckWord a [] := fun h ↦ h.ne_nil rfl
/-- `[l]` is `a`-valid if and only if `0 < l < a.totalLambda`. -/
@[simp] theorem isAZeckWord_singleton_iff (a : LinearRecSpec) (l : ℕ) :
    IsAZeckWord a [l] ↔ 0 < l ∧ l < a.totalLambda := by
  constructor
  · intro h; exact ⟨by simpa using h.head_pos, h.lt_totalLambda List.mem_cons_self⟩
  · rintro ⟨hl0, hlt⟩
    refine ⟨List.cons_ne_nil _ _, fun x hx ↦ ?_, by simp [hl0.ne'], fun p hp hp0 ↦ by
      simp at hp; omega⟩
    simp only [List.mem_singleton] at hx; exact hx ▸ hlt

/-- Left-to-right automaton predicate: `IsAZeckTail a z t` means tail `t` is valid after `z`
consecutive zeroes since the last nonzero digit. -/
def IsAZeckTail (a : LinearRecSpec) : ℕ → List ℕ → Prop
  | _, [] => True
  | z, l :: t => l < a.bigLambda (z + 1) ∧ IsAZeckTail a (if l = 0 then z + 1 else 0) t

/-- Empty tail is valid for any zero-run length `z`. -/
@[simp] theorem isAZeckTail_nil (a : LinearRecSpec) (z : ℕ) : IsAZeckTail a z [] := trivial

/-- Cons step for `IsAZeckTail`. -/
@[simp] theorem isAZeckTail_cons (a : LinearRecSpec) (z l : ℕ) (t : List ℕ) :
    IsAZeckTail a z (l :: t) ↔
      l < a.bigLambda (z + 1) ∧ IsAZeckTail a (if l = 0 then z + 1 else 0) t := Iff.rfl

private theorem bigLambda_le_totalLambda (a : LinearRecSpec) (j : ℕ) :
    a.bigLambda j ≤ a.totalLambda :=
  (a.bigLambda_mono (le_max_right a.order j)).trans
    (a.bigLambda_eq_totalLambda_of_le (le_max_left a.order j)).le

private theorem lt_bigLambda_succ_iff {a : LinearRecSpec} {l z : ℕ} :
    l < a.bigLambda (z + 1) ↔ l < a.totalLambda ∧ a.mu l - 1 ≤ z := by
  constructor
  · intro hl; have htot := lt_of_lt_of_le hl (bigLambda_le_totalLambda a (z + 1))
    exact ⟨htot, by have := (a.mu_le_iff htot (Nat.succ_pos z)).mpr hl; omega⟩
  · rintro ⟨htot, hmu⟩; exact (a.mu_le_iff htot (Nat.succ_pos z)).mp (by omega)

private theorem isAZeckTail_iff_idx {a : LinearRecSpec} :
    ∀ (z : ℕ) (t : List ℕ), IsAZeckTail a z t ↔ (∀ x ∈ t, x < a.totalLambda) ∧
      ∀ p < t.length, a.mu (t[p]?.getD 0) - 1 ≤ p + z ∧
        ∀ j < p, p - (a.mu (t[p]?.getD 0) - 1) ≤ j → t[j]?.getD 0 = 0 := by
  intro z t; induction t generalizing z with
  | nil => simp
  | cons l ts ih =>
    constructor
    · intro h; rw [isAZeckTail_cons] at h
      obtain ⟨hl_tot, hl_mu⟩ := lt_bigLambda_succ_iff.mp h.1
      obtain ⟨hts_tot, hts_idx⟩ := (ih (if l = 0 then z + 1 else 0)).mp h.2
      refine ⟨by simpa [List.mem_cons] using ⟨hl_tot, hts_tot⟩, fun p hp ↦ ?_⟩
      cases p with
      | zero => exact ⟨by simpa using hl_mu, fun j hj _ ↦ by omega⟩
      | succ q =>
        have hq := hts_idx q (by simpa using hp); simp only [List.getElem?_cons_succ]
        refine ⟨by have := hq.1; split_ifs at this <;> omega, fun j hj1 hj2 ↦ ?_⟩
        cases j with
        | zero =>
          by_cases hl0 : l = 0
          · simp [hl0]
          · have hq1 := hq.1; simp only [hl0, ↓reduceIte, add_zero] at hq1; omega
        | succ j' => simpa only [List.getElem?_cons_succ] using hq.2 j' (by omega) (by omega)
    · rintro ⟨htot, hidx⟩
      have htot' : l < a.totalLambda ∧ ∀ x ∈ ts, x < a.totalLambda := by
        simpa [List.mem_cons] using htot
      have hl_lt : l < a.bigLambda (z + 1) :=
        lt_bigLambda_succ_iff.mpr ⟨htot'.1, by simpa using (hidx 0 (by simp)).1⟩
      refine (isAZeckTail_cons a z l ts).mpr ⟨hl_lt, (ih _).mpr ⟨htot'.2, fun q hq ↦ ?_⟩⟩
      have hq' := hidx (q + 1) (by simpa using hq)
      simp only [List.getElem?_cons_succ] at hq'
      refine ⟨?_, fun j' hj1 hj2 ↦ ?_⟩
      · split_ifs with hl0
        · omega
        · by_contra hgt; exact hl0 (by simpa using hq'.2 0 (Nat.succ_pos q) (by omega))
      · simpa only [List.getElem?_cons_succ] using hq'.2 (j' + 1) (by omega) (by omega)

/-- Characterization of `IsAZeckWord a (h :: t)` via the left-to-right automaton `IsAZeckTail`. -/
theorem isAZeckWord_cons_iff (a : LinearRecSpec) (h : ℕ) (t : List ℕ) :
    IsAZeckWord a (h :: t) ↔ 0 < h ∧ h < a.totalLambda ∧ IsAZeckTail a 0 t := by
  constructor
  · intro hw
    have hh0 : 0 < h := by simpa using hw.head_pos
    refine ⟨hh0, hw.lt_totalLambda List.mem_cons_self, (isAZeckTail_iff_idx 0 t).mpr
      ⟨fun x hx ↦ hw.lt_totalLambda (List.mem_cons_of_mem h hx), fun q hq ↦ ?_⟩⟩
    have hq' := hw.2.2.2 (q + 1) (by simpa using hq) (Nat.succ_pos q)
    simp only [List.getElem?_cons_succ] at hq'
    refine ⟨?_, fun j' hj1 hj2 ↦ ?_⟩
    · by_contra hgt; exact hh0.ne' (by simpa using hq'.2 0 (Nat.succ_pos q) (by omega))
    · simpa only [List.getElem?_cons_succ] using hq'.2 (j' + 1) (by omega) (by omega)
  · rintro ⟨hh0, hhl, htail⟩
    obtain ⟨htot, hidx⟩ := (isAZeckTail_iff_idx 0 t).mp htail
    refine ⟨List.cons_ne_nil _ _, by simpa [List.mem_cons] using ⟨hhl, htot⟩,
      by simp [hh0.ne'], fun p hp hp0 ↦ ?_⟩
    cases p with
    | zero => omega
    | succ q =>
      have hq := hidx q (by simpa using hp); rw [add_zero] at hq
      simp only [List.getElem?_cons_succ]
      refine ⟨by omega, fun j hj1 hj2 ↦ ?_⟩
      cases j with
      | zero => omega
      | succ j' => simpa only [List.getElem?_cons_succ] using hq.2 j' (by omega) (by omega)

/-- Every nonempty prefix of an `a`-valid word is `a`-valid. -/
theorem IsAZeckWord.take {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d)
    {n : ℕ} (hn : 0 < n) (hle : n ≤ d.length) : IsAZeckWord a (d.take n) := by
  have hne : d.take n ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; simp [List.length_take, Nat.min_eq_left hle] at this; omega
  refine ⟨hne, fun x hx ↦ hd.lt_totalLambda (List.mem_of_mem_take hx), ?_, ?_⟩
  · obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
    have h0 : (d.take n)[0]? = some x := by simp [hxs]
    rw [List.getElem?_take_of_lt hn, List.getElem?_eq_getElem hd.length_pos,
      Option.some.injEq] at h0
    simp [hxs, ← h0, hd.head_ne_zero]
  · intro p hp hp0
    have hpn : p < n := lt_of_lt_of_le hp (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have hpd := hd.2.2.2 p (lt_of_lt_of_le hpn hle) hp0
    rw [List.getElem?_take_of_lt hpn]
    refine ⟨hpd.1, fun j hj1 hj2 ↦ ?_⟩
    rw [List.getElem?_take_of_lt (lt_trans hj1 hpn)]
    exact hpd.2 j hj1 hj2

private theorem isAZeckWord_range_zero_iff {a : LinearRecSpec} {w : List ℕ}
    (hw : IsAZeckWord a w) (m : ℕ) :
    (m ≤ w.length ∧ ∀ j < w.length, w.length - m ≤ j → w[j]?.getD 0 = 0) ↔
      m ≤ trailingZeros w := by
  have hdecomp := eq_take_append_replicate_trailingZeros w
  have htz_lt : trailingZeros w < w.length :=
    trailingZeros_lt_length ⟨w[0]'hw.length_pos, List.getElem_mem hw.length_pos, hw.head_ne_zero⟩
  set pref := w.take (w.length - trailingZeros w)
  have hpref_len : pref.length = w.length - trailingZeros w := by simp [pref, List.length_take]
  have hpref_pos : 0 < pref.length := by omega
  have hpref_nz : pref[pref.length - 1]?.getD 0 ≠ 0 := by
    intro h0; have htz0 : trailingZeros pref = 0 := trailingZeros_take_sub_trailingZeros w
    have hlast : pref = pref.dropLast ++ [0] := by
      have hdl := List.dropLast_append_getLast (List.ne_nil_of_length_pos hpref_pos)
      rw [List.getLast_eq_getElem] at hdl
      have hget0 : pref[pref.length - 1]'(by omega) = 0 := by
        simpa [List.getElem?_eq_getElem (by omega : pref.length - 1 < pref.length)] using h0
      simpa [hget0] using hdl.symm
    rw [hlast, trailingZeros_append_zero] at htz0; omega
  constructor
  · rintro ⟨_, hzero⟩; by_contra hgt
    have hj0 := hzero (w.length - trailingZeros w - 1) (by omega) (by omega)
    have hget := congrArg (fun x : List ℕ ↦ x[w.length - trailingZeros w - 1]?.getD 0) hdecomp
    rw [List.getElem?_append_left (by omega : w.length - trailingZeros w - 1 < pref.length)] at hget
    have hidx : w.length - trailingZeros w - 1 = pref.length - 1 := by omega
    conv at hget => rhs; rw [hidx]
    exact hpref_nz (hget.symm.trans hj0)
  · intro hm; refine ⟨hm.trans (trailingZeros_le_length w), fun j hj hj2 ↦ ?_⟩
    have hget := congrArg (fun x : List ℕ ↦ x[j]?.getD 0) hdecomp
    have hsub : j - pref.length < trailingZeros w := by omega
    simp only [List.getElem?_append_right (by omega : pref.length ≤ j), List.getElem?_replicate,
      hsub, ↓reduceIte, Option.getD_some] at hget
    exact hget

/-- Appending `l` to an `a`-valid sequence `w` yields an `a`-valid sequence if and only if
`l < a.bigLambda (trailingZeros w + 1)`. -/
theorem isAZeckWord_append_singleton_iff {a : LinearRecSpec} {w : List ℕ} (hw : IsAZeckWord a w)
    (l : ℕ) :
    IsAZeckWord a (w ++ [l]) ↔ l < a.bigLambda (trailingZeros w + 1) := by
  rw [lt_bigLambda_succ_iff, ← isAZeckWord_range_zero_iff hw (a.mu l - 1)]
  constructor
  · intro hwl; have hlast := hwl.2.2.2 w.length (by simp) hw.length_pos
    have hget_last : (w ++ [l])[w.length]?.getD 0 = l := by simp
    rw [hget_last] at hlast
    refine ⟨hwl.lt_totalLambda (by simp), hlast.1, fun j hj hj2 ↦ ?_⟩
    have hj' := hlast.2 j hj hj2; rwa [List.getElem?_append_left hj] at hj'
  · rintro ⟨hl_tot, hmu_le, hzero⟩
    refine ⟨by simp, fun x hx ↦ (List.mem_append.mp hx).elim hw.lt_totalLambda
      (fun h ↦ (List.mem_singleton.mp h) ▸ hl_tot), ?_, ?_⟩
    · obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hw.ne_nil
      have h0 : x ≠ 0 := by simpa [hxs] using hw.head_ne_zero
      simp [hxs, h0]
    · intro p hp hp0; by_cases hpw : p < w.length
      · have hpw' := hw.2.2.2 p hpw hp0; rw [List.getElem?_append_left hpw]
        refine ⟨hpw'.1, fun j hj1 hj2 ↦ ?_⟩
        rw [List.getElem?_append_left (lt_trans hj1 hpw)]; exact hpw'.2 j hj1 hj2
      · have hp_eq : p = w.length := by simp at hp; omega
        subst hp_eq; have hget_last : (w ++ [l])[w.length]?.getD 0 = l := by simp
        rw [hget_last]; refine ⟨hmu_le, fun j hj1 hj2 ↦ ?_⟩
        rw [List.getElem?_append_left hj1]; exact hzero j hj1 hj2

/-- Right-peeling characterization: `u ++ [l]` is `a`-valid if and only if `l < a.totalLambda`
and either `u = [] ∧ 0 < l` or `u = v ++ List.replicate (a.mu l - 1) 0` for an `a`-valid `v`. -/
theorem isAZeckWord_append_singleton_right_iff (a : LinearRecSpec) (u : List ℕ) (l : ℕ) :
    IsAZeckWord a (u ++ [l]) ↔
      l < a.totalLambda ∧
        ((u = [] ∧ 0 < l) ∨ ∃ v, IsAZeckWord a v ∧ u = v ++ List.replicate (a.mu l - 1) 0) := by
  constructor
  · intro h; have hl : l < a.totalLambda := h.lt_totalLambda (by simp); refine ⟨hl, ?_⟩
    by_cases hu : u = []
    · subst hu; simp only [List.nil_append, isAZeckWord_singleton_iff] at h; exact Or.inl ⟨rfl, h.1⟩
    · right; have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
      have hu_valid : IsAZeckWord a u := by simpa [List.take_left] using h.take hulen (by simp)
      have hmu : a.mu l - 1 ≤ trailingZeros u := by
        have htail := (isAZeckWord_append_singleton_iff hu_valid l).mp h
        have h1 : a.mu l ≤ trailingZeros u + 1 := (a.mu_le_iff hl (Nat.succ_pos _)).mpr htail
        omega
      have htz_lt : trailingZeros u < u.length :=
        trailingZeros_lt_length ⟨u[0]'hulen, List.getElem_mem hulen, hu_valid.head_ne_zero⟩
      set v := u.take (u.length - (a.mu l - 1))
      refine ⟨v, hu_valid.take (by omega) (Nat.sub_le _ _), ?_⟩
      have hdecomp := eq_take_append_replicate_trailingZeros u
      have hv_eq : v = u.take (u.length - trailingZeros u) ++
          List.replicate (trailingZeros u - (a.mu l - 1)) 0 := by
        have hlen1 : u.length - (a.mu l - 1) =
            (u.length - trailingZeros u) + (trailingZeros u - (a.mu l - 1)) := by omega
        have hleft : (u.take (u.length - trailingZeros u)).length = u.length - trailingZeros u := by
          simp [List.length_take]
        dsimp [v]; conv_lhs => rw [hlen1]; arg 2; rw [hdecomp]
        rw [List.take_append, List.take_of_length_le (by omega), hleft,
          show (u.length - trailingZeros u) + (trailingZeros u - (a.mu l - 1)) -
            (u.length - trailingZeros u) = trailingZeros u - (a.mu l - 1) by omega,
          List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _)]
      rw [hv_eq, List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hmu]; exact hdecomp
  · rintro ⟨hl, ⟨rfl, hl0⟩ | ⟨v, hv, rfl⟩⟩
    · exact (isAZeckWord_singleton_iff a l).mpr ⟨hl0, hl⟩
    · have hu : IsAZeckWord a (v ++ List.replicate (a.mu l - 1) 0) := by
        induction (a.mu l - 1) with
        | zero => simpa using hv
        | succ m ihm =>
          rw [List.replicate_succ', ← List.append_assoc, isAZeckWord_append_singleton_iff ihm 0]
          exact a.bigLambda_pos (Nat.succ_pos _)
      rw [isAZeckWord_append_singleton_iff hu l]
      have htz : a.mu l - 1 ≤ trailingZeros (v ++ List.replicate (a.mu l - 1) 0) := by
        rw [trailingZeros_append_replicate_zero]; omega
      exact (a.mu_le_iff hl (Nat.succ_pos _)).mp (by omega)

/-- Appending `0` to an `a`-valid word preserves validity. -/
theorem IsAZeckWord.append_zero {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d) :
    IsAZeckWord a (d ++ [0]) := by
  rw [isAZeckWord_append_singleton_iff hd 0]; exact a.bigLambda_pos (Nat.succ_pos _)

/-- Appending `n` zeroes to an `a`-valid word preserves validity. -/
theorem IsAZeckWord.append_replicate_zero {a : LinearRecSpec} {d : List ℕ} (hd : IsAZeckWord a d)
    (n : ℕ) : IsAZeckWord a (d ++ List.replicate n 0) := by
  induction n with
  | zero => simpa using hd
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc]; exact ih.append_zero

/-- The canonical word `[1] ++ replicate t 0` for `a_t` is `a`-valid. -/
theorem isAZeckWord_one_append_replicate_zero (a : LinearRecSpec) (t : ℕ) :
    IsAZeckWord a ([1] ++ List.replicate t 0) :=
  ((isAZeckWord_singleton_iff a 1).mpr
    ⟨one_pos, lt_of_lt_of_le one_lt_two a.two_le_totalLambda⟩).append_replicate_zero t

/-- **Proposition  (filter form).** -/
theorem filter_mu_sub_one_le (a : LinearRecSpec) (m : ℕ) :
    (Finset.range a.totalLambda).filter (fun l ↦ a.mu l - 1 ≤ m) =
      Finset.range (a.bigLambda (m + 1)) := by
  ext l; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hmu⟩; exact (a.mu_le_iff hlt (Nat.succ_pos m)).mp (by omega)
  · intro hl; have hlt := lt_of_lt_of_le hl (bigLambda_le_totalLambda a (m + 1))
    exact ⟨hlt, by have := (a.mu_le_iff hlt (Nat.succ_pos m)).mpr hl; omega⟩

/-- **Proposition  (cardinality form):** there are `Λ_{m+1}` digits `ℓ < Λ`
satisfying `μ_ℓ - 1 ≤ m`. -/
theorem card_filter_mu_sub_one_le (a : LinearRecSpec) (m : ℕ) :
    ((Finset.range a.totalLambda).filter (fun l ↦ a.mu l - 1 ≤ m)).card = a.bigLambda (m + 1) := by
  rw [filter_mu_sub_one_le, Finset.card_range]

/-- **Proposition  (sequence extension form):** for any `a`-valid sequence
`w` ending in `m` zeroes, there are `Λ_{m+1}` digits `ℓ` such that `w ++ [ℓ]` is `a`-valid. -/
theorem ncard_allowed_after_zeros (a : LinearRecSpec) {w : List ℕ} (hw : IsAZeckWord a w)
    (m : ℕ) (hm : trailingZeros w = m) :
    Set.ncard { l : ℕ | IsAZeckWord a (w ++ [l]) } = a.bigLambda (m + 1) := by
  have hset : { l : ℕ | IsAZeckWord a (w ++ [l]) } = ↑(Finset.range (a.bigLambda (m + 1))) := by
    ext l; simp [isAZeckWord_append_singleton_iff hw l, hm]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

end ValidWords

section ZeckOrder

/-- An element of `Z_a`: an `a`-valid finite digit sequence (MSD-first), equipped with the
shortlex order (shorter sequences first, lexicographically for equal lengths). -/
@[ext]
structure AZeckWord (a : LinearRecSpec) where
  /-- Digit list `[d_M, ..., d_0]` stored most-significant digit first. -/
  digits : List ℕ
  /-- Proof that `digits` is `a`-valid. -/
  isAZeck : IsAZeckWord a digits

/-- The set `Z_a` of all `a`-valid digit lists. -/
def aZeckSet (a : LinearRecSpec) : Set (List ℕ) := { d | IsAZeckWord a d }

/-- Membership characterization for `aZeckSet`. -/
@[simp] theorem mem_aZeckSet (a : LinearRecSpec) (d : List ℕ) :
    d ∈ aZeckSet a ↔ IsAZeckWord a d := Iff.rfl

instance instLinearOrderAZeckWord (a : LinearRecSpec) : LinearOrder (AZeckWord a) :=
  LinearOrder.lift' (fun w : AZeckWord a ↦ toLex (w.digits.length, w.digits)) fun _ _ h ↦
    AZeckWord.ext (congrArg (fun p : ℕ ×ₗ List ℕ ↦ (ofLex p).2) h)

/-- Characterization of `<` on `AZeckWord a` in terms of length and `List.Lex (· < ·)`. -/
theorem AZeckWord.lt_iff {a : LinearRecSpec} (w₁ w₂ : AZeckWord a) :
    w₁ < w₂ ↔ w₁.digits.length < w₂.digits.length ∨
      (w₁.digits.length = w₂.digits.length ∧ List.Lex (· < ·) w₁.digits w₂.digits) :=
  Prod.Lex.toLex_lt_toLex

/-- Characterization of `<` on `AZeckWord a` via `List.Shortlex (· < ·)`. -/
theorem AZeckWord.lt_iff_shortlex {a : LinearRecSpec} (w₁ w₂ : AZeckWord a) :
    w₁ < w₂ ↔ List.Shortlex (· < ·) w₁.digits w₂.digits := by
  rw [AZeckWord.lt_iff, List.shortlex_def]

/-- Characterization of `≤` on `AZeckWord a`. -/
theorem AZeckWord.le_iff {a : LinearRecSpec} (w₁ w₂ : AZeckWord a) :
    w₁ ≤ w₂ ↔ w₁.digits.length < w₂.digits.length ∨
      (w₁.digits.length = w₂.digits.length ∧ w₁.digits ≤ w₂.digits) := Prod.Lex.toLex_le_toLex
/-- Length monotonicity for `≤` on `AZeckWord a`. -/
theorem AZeckWord.length_le_of_le {a : LinearRecSpec} {w₁ w₂ : AZeckWord a} (h : w₁ ≤ w₂) :
    w₁.digits.length ≤ w₂.digits.length := by
  rcases (AZeckWord.le_iff w₁ w₂).mp h with hlt | ⟨heq, _⟩ <;> omega
/-- Length monotonicity for `<` on `AZeckWord a`. -/
theorem AZeckWord.length_le_of_lt {a : LinearRecSpec} {w₁ w₂ : AZeckWord a} (h : w₁ < w₂) :
    w₁.digits.length ≤ w₂.digits.length := AZeckWord.length_le_of_le h.le
instance instWellFoundedLTAZeckWord (a : LinearRecSpec) : WellFoundedLT (AZeckWord a) :=
  let hsub : Subrelation (fun w₁ w₂ : AZeckWord a ↦ w₁ < w₂)
      (InvImage (List.Shortlex (· < ·)) AZeckWord.digits) :=
    fun h ↦ (AZeckWord.lt_iff_shortlex _ _).mp h
  hsub.wf (InvImage.wf _ (List.Shortlex.wf wellFounded_lt))
/-- All lists of length `n` over `{0, ..., B - 1}` as a `Finset (List ℕ)`. -/
def listsOfLen (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.range B).biUnion fun d ↦ (listsOfLen B n).image (d :: ·)
private theorem mem_listsOfLen {B n : ℕ} {l : List ℕ} :
    l ∈ listsOfLen B n ↔ l.length = n ∧ ∀ x ∈ l, x < B := by
  induction n generalizing l with
  | zero =>
    simp only [listsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ n ih =>
    cases l with
    | nil => simp [listsOfLen]
    | cons h t =>
      simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨d, hd, xs, hxs, rfl, rfl⟩; exact ⟨(ih.mp hxs).1, hd, (ih.mp hxs).2⟩
      · rintro ⟨hlen, hh, ht⟩; exact ⟨h, hh, t, ih.mpr ⟨hlen, ht⟩, rfl, rfl⟩
/-- The finite set of all `a`-valid words of length at most `t`. -/
def wordFinsetLe (a : LinearRecSpec) (t : ℕ) : Finset (AZeckWord a) :=
  (((Finset.range (t + 1)).biUnion (listsOfLen a.totalLambda)).subtype (IsAZeckWord a)).map
    ⟨fun s ↦ ⟨s.1, s.2⟩, fun _ _ h ↦ Subtype.ext (congrArg AZeckWord.digits h)⟩
/-- Membership in `wordFinsetLe a t` is equivalent to `w.digits.length ≤ t`. -/
@[simp] theorem mem_wordFinsetLe {a : LinearRecSpec} {t : ℕ} {w : AZeckWord a} :
    w ∈ wordFinsetLe a t ↔ w.digits.length ≤ t := by
  rw [wordFinsetLe, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_subtype, Finset.mem_biUnion] at hs; obtain ⟨n, hn, hmem⟩ := hs
    rw [Finset.mem_range] at hn; rw [mem_listsOfLen] at hmem
    change s.1.length ≤ t; omega
  · intro hlen
    exact ⟨⟨w.digits, w.isAZeck⟩, Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
      ⟨w.digits.length, Finset.mem_range.mpr (by omega),
        mem_listsOfLen.mpr ⟨rfl, w.isAZeck.2.1⟩⟩), rfl⟩

private theorem peel_right_of_last_ne_zero {a : LinearRecSpec} {w : AZeckWord a}
    (h1 : 1 < w.digits.length) {l : ℕ} (hlast : w.digits.getLast w.isAZeck.ne_nil = l) :
    IsAZeckWord a (w.digits.take (w.digits.length - a.mu l)) ∧
      w.digits = w.digits.take (w.digits.length - a.mu l) ++
        List.replicate (a.mu l - 1) 0 ++ [l] ∧
      a.mu l < w.digits.length := by
  have hsplit : w.digits = w.digits.dropLast ++ [l] := by
    have := List.dropLast_append_getLast w.isAZeck.ne_nil; rw [hlast] at this; exact this.symm
  have hw' := w.isAZeck; rw [hsplit, isAZeckWord_append_singleton_right_iff] at hw'
  have hne_drop : w.digits.dropLast ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; simp at this; omega
  rcases hw'.2 with ⟨h0, _⟩ | ⟨v, hv, hv_eq⟩
  · exact absurd h0 hne_drop
  · have hmu_pos := a.mu_pos l
    have hlen_v : v.length = w.digits.length - a.mu l := by
      have h1' := congrArg List.length hsplit; have h2' := congrArg List.length hv_eq
      simp only [List.length_append, List.length_singleton, List.length_replicate,
        List.length_dropLast] at h1' h2'; omega
    have htake_eq : w.digits.take (w.digits.length - a.mu l) = v := by
      have hlen_t : w.digits.length - a.mu l = v.length := hlen_v.symm
      rw [hlen_t, hsplit, hv_eq, List.append_assoc, List.take_left]
    have hv_pos := hv.length_pos
    exact ⟨htake_eq ▸ hv, by rw [htake_eq, ← hv_eq]; exact hsplit, by omega⟩

private theorem card_filter_last_eq_zero {a : LinearRecSpec} (t : ℕ) :
    ((wordFinsetLe a (t + 1)).filter
      (fun w ↦ w.digits.getLast w.isAZeck.ne_nil = 0)).card = (wordFinsetLe a t).card := by
  refine Finset.card_bij (fun w hw ↦ ⟨w.digits.dropLast, by
    simp only [Finset.mem_filter, mem_wordFinsetLe] at hw
    have hne : w.digits.length ≠ 1 := fun hlen1 ↦ by
      have hgl := List.getLast_eq_getElem w.isAZeck.ne_nil
      have hidx : w.digits[0]'w.isAZeck.length_pos =
          w.digits[w.digits.length - 1]'(by omega) := by congr 1; omega
      exact w.isAZeck.head_ne_zero (by rw [hidx, ← hgl, hw.2])
    have h2 : 1 < w.digits.length := by have := w.isAZeck.length_pos; omega
    simpa [List.dropLast_eq_take] using w.isAZeck.take (by omega) (Nat.sub_le _ _)⟩) ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_filter, mem_wordFinsetLe] at hw ⊢
    simp [List.length_dropLast]; omega
  · intro w₁ hw₁ w₂ hw₂ heq; simp only [Finset.mem_filter] at hw₁ hw₂
    have h1 := List.dropLast_append_getLast w₁.isAZeck.ne_nil
    have h2 := List.dropLast_append_getLast w₂.isAZeck.ne_nil
    rw [hw₁.2] at h1; rw [hw₂.2] at h2
    have hdig := congrArg AZeckWord.digits heq; dsimp only at hdig
    exact AZeckWord.ext (by rw [← h1, ← h2, hdig])
  · intro v hv; rw [mem_wordFinsetLe] at hv
    refine ⟨⟨v.digits ++ [0], v.isAZeck.append_zero⟩, ?_, by ext1; simp⟩
    simp only [Finset.mem_filter, mem_wordFinsetLe, List.length_append, List.length_singleton,
      List.getLast_append_singleton]
    exact ⟨by omega, trivial⟩

private theorem card_filter_last_eq_pos {a : LinearRecSpec} (t : ℕ) {l : ℕ}
    (hl : l < a.totalLambda) (hlpos : 0 < l) :
    ((wordFinsetLe a (t + 1)).filter
      (fun w ↦ w.digits.getLast w.isAZeck.ne_nil = l)).card =
      1 + if a.mu l ≤ t + 1 then (wordFinsetLe a (t + 1 - a.mu l)).card else 0 := by
  set Sl := (wordFinsetLe a (t + 1)).filter (fun w ↦ w.digits.getLast w.isAZeck.ne_nil = l)
  have hsplit : Sl.card =
      (Sl.filter (fun w ↦ w.digits.length = 1)).card +
        (Sl.filter (fun w ↦ 1 < w.digits.length)).card := by
    have hcf := Finset.card_filter_add_card_filter_not (s := Sl) (fun w ↦ w.digits.length = 1)
    have hcongr : Sl.filter (fun w ↦ ¬ w.digits.length = 1) =
        Sl.filter (fun w ↦ 1 < w.digits.length) := by
      ext w; simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ by have := w.isAZeck.length_pos; omega
    rw [← hcongr]; exact hcf.symm
  have hsingle : (Sl.filter (fun w ↦ w.digits.length = 1)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨[l], (isAZeckWord_singleton_iff a l).mpr ⟨hlpos, hl⟩⟩, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Sl, mem_wordFinsetLe]
    constructor
    · rintro ⟨⟨_, hlast⟩, hlen1⟩; obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
      exact AZeckWord.ext (by rw [hx, show x = l by simpa [hx] using hlast])
    · rintro rfl; simp
  have hgt : (Sl.filter (fun w ↦ 1 < w.digits.length)).card =
      if a.mu l ≤ t + 1 then (wordFinsetLe a (t + 1 - a.mu l)).card else 0 := by
    split_ifs with hmu_le
    · refine Finset.card_bij (fun w hw ↦ ⟨w.digits.take (w.digits.length - a.mu l), by
        simp only [Finset.mem_filter, Sl] at hw
        exact (peel_right_of_last_ne_zero hw.2 hw.1.2).1⟩) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Sl, mem_wordFinsetLe] at hw ⊢
        exact le_trans (List.length_take_le _ _) (Nat.sub_le_sub_right hw.1.1 _)
      · intro w₁ hw₁ w₂ hw₂ heq; simp only [Finset.mem_filter, Sl] at hw₁ hw₂
        have hd1 := (peel_right_of_last_ne_zero hw₁.2 hw₁.1.2).2.1
        have hd2 := (peel_right_of_last_ne_zero hw₂.2 hw₂.1.2).2.1
        have hdig := congrArg AZeckWord.digits heq; dsimp only at hdig
        exact AZeckWord.ext (by rw [hd1, hd2, hdig])
      · intro v hv; rw [mem_wordFinsetLe] at hv
        have hd_valid : IsAZeckWord a (v.digits ++ List.replicate (a.mu l - 1) 0 ++ [l]) :=
          (isAZeckWord_append_singleton_right_iff a _ l).mpr ⟨hl, Or.inr ⟨v.digits, v.isAZeck, rfl⟩⟩
        have hmu_pos := a.mu_pos l
        have hd_len : (v.digits ++ List.replicate (a.mu l - 1) 0 ++ [l]).length =
            v.digits.length + a.mu l := by simp; omega
        refine ⟨⟨v.digits ++ List.replicate (a.mu l - 1) 0 ++ [l], hd_valid⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Sl, mem_wordFinsetLe, hd_len]
          have := v.isAZeck.length_pos; exact ⟨⟨by omega, by simp [List.append_assoc]⟩, by omega⟩
        · ext1; dsimp only; rw [hd_len, Nat.add_sub_cancel, List.append_assoc, List.take_left]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; simp only [Finset.mem_filter, Sl, mem_wordFinsetLe] at hw
      have := (peel_right_of_last_ne_zero hw.2 hw.1.2).2.2; omega
  rw [hsplit, hsingle, hgt]

/-- **Proposition  (natural-number form):** there are `a_t - 1` `a`-valid
sequences with at most `t` digits. -/
theorem card_wordFinsetLe (a : LinearRecSpec) (t : ℕ) : (wordFinsetLe a t).card = a.seq t - 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hempty : wordFinsetLe a 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        absurd (mem_wordFinsetLe.mp hw) (by have := w.isAZeck.length_pos; omega)
      rw [hempty, Finset.card_empty, Nat.cast_zero, a.seq_le_zero le_rfl]
    | succ t =>
      let lastDig : AZeckWord a → ℕ := fun w ↦ w.digits.getLast w.isAZeck.ne_nil
      have hmaps : ∀ w ∈ wordFinsetLe a (t + 1), lastDig w ∈ Finset.range a.totalLambda :=
        fun w _ ↦ Finset.mem_range.mpr
          (w.isAZeck.lt_totalLambda (List.getLast_mem w.isAZeck.ne_nil))
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber : ∀ l ∈ Finset.range a.totalLambda,
          ((wordFinsetLe a (t + 1)).filter (fun w ↦ lastDig w = l)).card =
            if l = 0 then a.seq ((t + 1 : ℤ) - a.mu 0) - 1
            else a.seq ((t + 1 : ℤ) - a.mu l) := by
        intro l hl; rw [Finset.mem_range] at hl
        split_ifs with hl0
        · subst hl0; rw [card_filter_last_eq_zero t, ih t (Nat.lt_succ_self t), a.mu_zero]
          have hsub : (t : ℤ) + 1 - ↑(1 : ℕ) = (t : ℤ) := by omega
          rw [hsub]
        · rw [card_filter_last_eq_pos t hl (Nat.pos_of_ne_zero hl0)]
          split_ifs with hmu_le
          · have hlt_t : t + 1 - a.mu l < t + 1 := by have := a.mu_pos l; omega
            have hcast : ((t + 1 - a.mu l : ℕ) : ℤ) = (t + 1 : ℤ) - a.mu l := by omega
            rw [ih _ hlt_t, hcast]; have := a.one_le_seq ((t + 1 : ℤ) - a.mu l); omega
          · rw [add_zero, a.seq_le_zero (by omega)]
      rw [Finset.sum_congr rfl hfiber]
      have h0_mem : 0 ∈ Finset.range a.totalLambda :=
        Finset.mem_range.mpr (lt_of_lt_of_le zero_lt_two a.two_le_totalLambda)
      have h0_sum : ∑ l ∈ Finset.range a.totalLambda,
          (if l = 0 then a.seq ((t + 1 : ℤ) - a.mu 0) - 1 else a.seq ((t + 1 : ℤ) - a.mu l)) =
          (∑ l ∈ Finset.range a.totalLambda, a.seq ((t + 1 : ℤ) - a.mu l)) - 1 := by
        have hs0 := Finset.add_sum_erase (Finset.range a.totalLambda)
          (fun l ↦ if l = 0 then a.seq ((t + 1 : ℤ) - a.mu 0) - 1
            else a.seq ((t + 1 : ℤ) - a.mu l)) h0_mem
        have hs1 := Finset.add_sum_erase (Finset.range a.totalLambda)
          (fun l ↦ a.seq ((t + 1 : ℤ) - a.mu l)) h0_mem
        have hc : ∑ l ∈ (Finset.range a.totalLambda).erase 0,
            (if l = 0 then a.seq ((t + 1 : ℤ) - a.mu 0) - 1 else a.seq ((t + 1 : ℤ) - a.mu l)) =
            ∑ l ∈ (Finset.range a.totalLambda).erase 0, a.seq ((t + 1 : ℤ) - a.mu l) :=
          Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_erase.mp hl).1]
        have h1_0 := a.one_le_seq ((t + 1 : ℤ) - a.mu 0)
        simp only [↓reduceIte] at hs0; rw [← hs0, hc, ← hs1]; omega
      have hmaps_mu : ∀ l ∈ Finset.range a.totalLambda, a.mu l ∈ Finset.Icc 1 a.order :=
        fun l _ ↦ Finset.mem_Icc.mpr ⟨a.mu_pos l, a.mu_le_order l⟩
      have hgroup : ∑ l ∈ Finset.range a.totalLambda, a.seq ((t + 1 : ℤ) - a.mu l) =
          a.seq (t + 1 : ℕ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_mu (fun l ↦ a.seq ((t + 1 : ℤ) - a.mu l))]
        have hcongr_i : ∑ i ∈ Finset.Icc 1 a.order,
            ∑ l ∈ (Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i),
              a.seq ((t + 1 : ℤ) - a.mu l) =
            ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq (((t + 1 : ℕ) : ℤ) - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          calc ∑ l ∈ (Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i),
                a.seq ((t + 1 : ℤ) - a.mu l)
              = ∑ _l ∈ (Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i),
                  a.seq (((t + 1 : ℕ) : ℤ) - i) :=
                Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2, Nat.cast_succ]
            _ = ((Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i)).card *
                  a.seq (((t + 1 : ℕ) : ℤ) - i) := by simp
            _ = a.coeff i * a.seq (((t + 1 : ℕ) : ℤ) - i) := by rw [a.card_filter_mu_eq hi1]
        rw [hcongr_i, ← a.seq_nat_rec (Nat.succ_pos t)]
      rw [h0_sum, hgroup]

/-- **Proposition  (all-integers form).** -/
theorem ncard_aZeckWord_length_le (a : LinearRecSpec) (t : ℤ) :
    Set.ncard { w : AZeckWord a | (w.digits.length : ℤ) ≤ t } = a.seq t - 1 := by
  by_cases ht : t ≤ 0
  · have hempty : { w : AZeckWord a | (w.digits.length : ℤ) ≤ t } = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := w.isAZeck.length_pos; omega
    rw [hempty, Set.ncard_empty, a.seq_le_zero ht]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (n : ℤ) := ⟨t.natAbs, by omega⟩
    have hset : { w : AZeckWord a | (w.digits.length : ℤ) ≤ (n : ℤ) } = ↑(wordFinsetLe a n) := by
      ext w; simp [mem_wordFinsetLe]
    rw [hset, Set.ncard_coe_finset, card_wordFinsetLe]

/-- **Proposition  (digit-list set form).** -/
theorem ncard_aZeckSet_length_le (a : LinearRecSpec) (t : ℤ) :
    Set.ncard { d : List ℕ | IsAZeckWord a d ∧ (d.length : ℤ) ≤ t } = a.seq t - 1 := by
  have hbij : Set.ncard { d : List ℕ | IsAZeckWord a d ∧ (d.length : ℤ) ≤ t } =
      Set.ncard { w : AZeckWord a | (w.digits.length : ℤ) ≤ t } :=
    Set.ncard_congr (fun d hd ↦ ⟨d, hd.1⟩) (fun _ hd ↦ hd.2)
      (fun _ _ _ _ h ↦ congrArg AZeckWord.digits h) (fun w hw ↦ ⟨w.digits, ⟨w.isAZeck, hw⟩, rfl⟩)
  rw [hbij, ncard_aZeckWord_length_le]

/-- 0-based rank `#{u : AZeckWord a | u < w}` of an `a`-valid word `w`. -/
def aZeckRank (a : LinearRecSpec) (w : AZeckWord a) : ℕ :=
  ((wordFinsetLe a w.digits.length).filter (· < w)).card

/-- Definitional equality for `aZeckRank`. -/
theorem aZeckRank_def (a : LinearRecSpec) (w : AZeckWord a) :
    aZeckRank a w = ((wordFinsetLe a w.digits.length).filter (· < w)).card := rfl

private theorem filter_lt_wordFinsetLe_eq {a : LinearRecSpec} {w : AZeckWord a} {t : ℕ}
    (ht : w.digits.length ≤ t) :
    (wordFinsetLe a t).filter (· < w) = (wordFinsetLe a w.digits.length).filter (· < w) := by
  ext u; simp only [Finset.mem_filter, mem_wordFinsetLe]
  exact ⟨fun ⟨_, hu⟩ ↦ ⟨AZeckWord.length_le_of_lt hu, hu⟩, fun ⟨hu1, hu2⟩ ↦ ⟨hu1.trans ht, hu2⟩⟩

/-- `aZeckRank a` is strictly monotone on `AZeckWord a`. -/
theorem aZeckRank_strictMono (a : LinearRecSpec) : StrictMono (aZeckRank a) := by
  intro u w huw
  have hlen : u.digits.length ≤ w.digits.length := AZeckWord.length_le_of_lt huw
  rw [aZeckRank_def, aZeckRank_def]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, mem_wordFinsetLe] at hx ⊢; exact ⟨hx.1.trans hlen, hx.2.trans huw⟩
  · have hu_in : u ∈ (wordFinsetLe a w.digits.length).filter (· < w) :=
      Finset.mem_filter.mpr ⟨mem_wordFinsetLe.mpr hlen, huw⟩
    exact lt_irrefl u (Finset.mem_filter.mp (hsub hu_in)).2

private theorem add_one_le_seq_nat (a : LinearRecSpec) (n : ℕ) : n + 1 ≤ a.seq n := by
  induction n with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  | succ n ih =>
    have hlt := a.seq_strictMono_nat (Nat.lt_succ_self n)
    change a.seq (n : ℕ) < a.seq (n + 1 : ℕ) at hlt; omega

/-- `wordFinsetLe a (n + 1)` contains strictly more than `n` words. -/
theorem lt_card_wordFinsetLe_succ (a : LinearRecSpec) (n : ℕ) :
    n < (wordFinsetLe a (n + 1)).card := by
  rw [card_wordFinsetLe]; have := add_one_le_seq_nat a (n + 1); omega

/-- The `n`-th `a`-valid word (`0`-indexed) in the shortlex order on `AZeckWord a`. -/
def aZeckNth (a : LinearRecSpec) (n : ℕ) : AZeckWord a :=
  (wordFinsetLe a (n + 1)).orderEmbOfFin rfl ⟨n, lt_card_wordFinsetLe_succ a n⟩

/-- Definitional equality for `aZeckNth`. -/
theorem aZeckNth_def (a : LinearRecSpec) (n : ℕ) :
    aZeckNth a n = (wordFinsetLe a (n + 1)).orderEmbOfFin rfl ⟨n, lt_card_wordFinsetLe_succ a n⟩ :=
  rfl

/-- `aZeckRank` is left-inverse to `aZeckNth`. -/
@[simp] theorem aZeckRank_aZeckNth (a : LinearRecSpec) (n : ℕ) :
    aZeckRank a (aZeckNth a n) = n := by
  set s := wordFinsetLe a (n + 1)
  set idx : Fin s.card := ⟨n, lt_card_wordFinsetLe_succ a n⟩
  have hlen : (aZeckNth a n).digits.length ≤ n + 1 :=
    mem_wordFinsetLe.mp (s.orderEmbOfFin_mem rfl idx)
  rw [aZeckRank_def, ← filter_lt_wordFinsetLe_eq hlen]
  have himg : s.filter (· < aZeckNth a n) =
      (Finset.Iio idx).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hu, hult⟩
      have hrange : u ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := hrange; exact ⟨j, (s.orderEmbOfFin rfl).lt_iff_lt.mp hult, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem rfl j, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩
  rw [himg, Finset.card_map, Fin.card_Iio]

/-- Order isomorphism `(ℕ, ≤) ≃o AZeckWord a` (0-indexed). -/
def aZeckOrderIsoNat (a : LinearRecSpec) : ℕ ≃o AZeckWord a where
  toFun := aZeckNth a
  invFun := aZeckRank a
  left_inv := aZeckRank_aZeckNth a
  right_inv w := (aZeckRank_strictMono a).injective (aZeckRank_aZeckNth a (aZeckRank a w))
  map_rel_iff' {m n} := by
    change aZeckNth a m ≤ aZeckNth a n ↔ m ≤ n
    constructor
    · intro h; have hle := (aZeckRank_strictMono a).monotone h
      rwa [aZeckRank_aZeckNth, aZeckRank_aZeckNth] at hle
    · intro h; by_contra hlt
      have := aZeckRank_strictMono a (lt_of_not_ge hlt)
      rw [aZeckRank_aZeckNth, aZeckRank_aZeckNth] at this; omega

/-- The `a`-Zeckendorf representation of `N` (`1 ≤ N`). -/
def aZeckRep (a : LinearRecSpec) (N : ℕ) : AZeckWord a := aZeckNth a (N - 1)

/-- Definitional equality for `aZeckRep`. -/
theorem aZeckRep_def (a : LinearRecSpec) (N : ℕ) : aZeckRep a N = aZeckNth a (N - 1) := rfl

/-- Order isomorphism `ℕ+ ≃o ℕ` via `PNat.natPred`. -/
def pnatOrderIsoNat : ℕ+ ≃o ℕ where
  toEquiv := Equiv.pnatEquivNat
  map_rel_iff' := PNat.natPred_le_natPred

/-- Order isomorphism `ℕ+ ≃o AZeckWord a` sending `N` to `aZeckRep a N`. -/
def aZeckOrderIso (a : LinearRecSpec) : ℕ+ ≃o AZeckWord a :=
  pnatOrderIsoNat.trans (aZeckOrderIsoNat a)

/-- `aZeckOrderIso a N = aZeckRep a N`. -/
@[simp] theorem aZeckOrderIso_apply (a : LinearRecSpec) (N : ℕ+) :
    aZeckOrderIso a N = aZeckRep a N := rfl

/-- `((aZeckOrderIso a).symm w : ℕ) = aZeckRank a w + 1`. -/
@[simp] theorem coe_aZeckOrderIso_symm_apply (a : LinearRecSpec) (w : AZeckWord a) :
    ((aZeckOrderIso a).symm w : ℕ) = aZeckRank a w + 1 := rfl

/-- Strict order reflection and preservation for `aZeckRep a` on `1 ≤ M, N`. -/
theorem aZeckRep_lt_iff {a : LinearRecSpec} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    aZeckRep a M < aZeckRep a N ↔ M < N := by
  change aZeckOrderIsoNat a (M - 1) < aZeckOrderIsoNat a (N - 1) ↔ M < N
  rw [(aZeckOrderIsoNat a).lt_iff_lt]; omega

/-- Non-strict order reflection and preservation for `aZeckRep a` on `1 ≤ M, N`. -/
theorem aZeckRep_le_iff {a : LinearRecSpec} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    aZeckRep a M ≤ aZeckRep a N ↔ M ≤ N := by
  change aZeckOrderIsoNat a (M - 1) ≤ aZeckOrderIsoNat a (N - 1) ↔ M ≤ N
  rw [(aZeckOrderIsoNat a).le_iff_le]; omega

/-- Injectivity of `aZeckRep a` on `1 ≤ M, N`. -/
theorem aZeckRep_inj {a : LinearRecSpec} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    aZeckRep a M = aZeckRep a N ↔ M = N := by
  change aZeckOrderIsoNat a (M - 1) = aZeckOrderIsoNat a (N - 1) ↔ M = N
  rw [(aZeckOrderIsoNat a).injective.eq_iff]; omega

/-- `aZeckRep a` is strictly monotone on `Set.Ici 1`. -/
theorem aZeckRep_strictMonoOn (a : LinearRecSpec) : StrictMonoOn (aZeckRep a) (Set.Ici 1) :=
  fun _ hM _ hN hMN ↦ (aZeckRep_lt_iff hM hN).mpr hMN

/-- `aZeckRank a (aZeckRep a N) = N - 1`. -/
@[simp] theorem aZeckRank_aZeckRep (a : LinearRecSpec) (N : ℕ) :
    aZeckRank a (aZeckRep a N) = N - 1 := by
  rw [aZeckRep_def, aZeckRank_aZeckNth]

/-- Characterization `aZeckRep a N = w ↔ aZeckRank a w = N - 1`. -/
theorem aZeckRep_eq_iff {a : LinearRecSpec} {N : ℕ} {w : AZeckWord a} :
    aZeckRep a N = w ↔ aZeckRank a w = N - 1 := by
  constructor
  · rintro rfl; exact aZeckRank_aZeckRep a N
  · intro hr
    rw [← aZeckRank_aZeckRep a N] at hr
    exact ((aZeckRank_strictMono a).injective hr).symm

/-- Number of `a`-valid words strictly preceding `aZeckRep a N` is `N - 1`. -/
theorem ncard_lt_aZeckRep {a : LinearRecSpec} {N : ℕ} :
    Set.ncard { w : AZeckWord a | w < aZeckRep a N } = N - 1 := by
  have hset : { w : AZeckWord a | w < aZeckRep a N } =
      ↑((wordFinsetLe a (aZeckRep a N).digits.length).filter (· < aZeckRep a N)) := by
    ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_wordFinsetLe]
    exact ⟨fun hw ↦ ⟨AZeckWord.length_le_of_lt hw, hw⟩, fun hw ↦ hw.2⟩
  rw [hset, Set.ncard_coe_finset, ← aZeckRank_def, aZeckRank_aZeckRep a N]

private theorem length_of_aZeckRank_bounds {a : LinearRecSpec} (w : AZeckWord a) {N t : ℕ}
    (hle : a.seq t ≤ N) (hlt : N < a.seq (t + 1 : ℕ)) (hrank : aZeckRank a w = N - 1) :
    w.digits.length = t + 1 := by
  have hN : 1 ≤ N := (a.one_le_seq t).trans hle
  have hlow : t < w.digits.length := by
    by_contra hle_w; have hwt : w.digits.length ≤ t := Nat.le_of_not_lt hle_w
    have hsub : (wordFinsetLe a w.digits.length).filter (· < w) ⊆ (wordFinsetLe a t).erase w :=
      fun u hu ↦ Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hu).2,
        mem_wordFinsetLe.mpr ((mem_wordFinsetLe.mp (Finset.mem_filter.mp hu).1).trans hwt)⟩
    have hcard := Finset.card_le_card hsub
    have hpos : 0 < (wordFinsetLe a t).card := Finset.card_pos.mpr ⟨w, mem_wordFinsetLe.mpr hwt⟩
    rw [card_wordFinsetLe] at hpos
    rw [← aZeckRank_def, hrank, Finset.card_erase_of_mem (mem_wordFinsetLe.mpr hwt),
      card_wordFinsetLe] at hcard
    have := a.one_le_seq t; omega
  have hhigh : w.digits.length ≤ t + 1 := by
    by_contra hgt_w; have htw : t + 1 < w.digits.length := Nat.lt_of_not_ge hgt_w
    have hsub : wordFinsetLe a (t + 1) ⊆ (wordFinsetLe a w.digits.length).filter (· < w) :=
      fun u hu ↦ Finset.mem_filter.mpr
        ⟨mem_wordFinsetLe.mpr ((mem_wordFinsetLe.mp hu).trans htw.le),
          (AZeckWord.lt_iff u w).mpr (Or.inl (lt_of_le_of_lt (mem_wordFinsetLe.mp hu) htw))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_wordFinsetLe, ← aZeckRank_def, hrank] at hcard
    omega
  omega

/-- **Corollary :** if `a_t ≤ N < a_{t+1}`, then `aZeckRep a N` has `t + 1`
digits. -/
theorem length_aZeckRep_of_seq_le_lt (a : LinearRecSpec) {N t : ℕ}
    (hle : a.seq t ≤ N) (hlt : N < a.seq (t + 1 : ℕ)) :
    (aZeckRep a N).digits.length = t + 1 :=
  length_of_aZeckRank_bounds (aZeckRep a N) hle hlt (aZeckRank_aZeckRep a N)

/-- Canonical `a`-valid word `[1] ++ replicate t 0` for `a_t`. -/
def seqWord (a : LinearRecSpec) (t : ℕ) : AZeckWord a :=
  ⟨[1] ++ List.replicate t 0, isAZeckWord_one_append_replicate_zero a t⟩

/-- `aZeckRep a (a.seq t)` equals `seqWord a t` (`[1] ++ replicate t 0`). -/
theorem aZeckRep_seq_eq (a : LinearRecSpec) (t : ℕ) : aZeckRep a (a.seq t) = seqWord a t := by
  rw [aZeckRep_eq_iff]
  have hlen : (seqWord a t).digits.length = t + 1 := by simp [seqWord]
  have hset : (wordFinsetLe a (seqWord a t).digits.length).filter (· < seqWord a t) =
      wordFinsetLe a t := by
    ext w; simp only [Finset.mem_filter, mem_wordFinsetLe]
    constructor
    · rintro ⟨_, hw⟩
      rcases (AZeckWord.lt_iff w (seqWord a t)).mp hw with hlt | ⟨heq, hlex⟩
      · rw [hlen] at hlt; omega
      · exfalso
        obtain ⟨hd, tl, hdtl⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
        have hpos : 0 < hd := by
          have := w.isAZeck.head_pos; simp only [hdtl, List.getElem_cons_zero] at this; exact this
        rw [hdtl] at hlex heq
        cases hlex with
        | rel h1 => omega
        | cons hrest =>
          have htl_len : tl.length = t := by
            simp only [seqWord, List.singleton_append, List.length_cons, List.length_replicate,
              Nat.add_right_cancel_iff] at heq
            exact heq
          have h0 : ∀ l : List ℕ, ¬ List.Lex (· < ·) l (List.replicate l.length 0) := by
            intro l; induction l with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro h; rw [List.length_cons, List.replicate_succ] at h
              cases h with | rel hx => omega | cons hxs => exact ih hxs
          exact h0 tl (htl_len ▸ hrest)
    · intro hw
      exact ⟨hw.trans (by omega),
        (AZeckWord.lt_iff w (seqWord a t)).mpr (Or.inl (by rw [hlen]; omega))⟩
  rw [aZeckRank_def, hset, card_wordFinsetLe]

/-- The digits of `aZeckRep a (a.seq t)` are `[1] ++ replicate t 0`. -/
@[simp] theorem digits_aZeckRep_seq (a : LinearRecSpec) (t : ℕ) :
    (aZeckRep a (a.seq t)).digits = [1] ++ List.replicate t 0 := by rw [aZeckRep_seq_eq]; rfl

/-- The `a`-Zeckendorf representation of `1` is `[1]`. -/
@[simp] theorem digits_aZeckRep_one (a : LinearRecSpec) : (aZeckRep a 1).digits = [1] := by
  simpa [a.seq_le_zero le_rfl] using digits_aZeckRep_seq a 0

end ZeckOrder

end Papers.arxiv_2203_09340
