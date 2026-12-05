module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Veronica Guerrini,
   Zsuzsanna Lipták, Giovanna Rosone, "Computing the optimal BWT of very large string
   collections", arXiv:2212.01156, https://arxiv.org/abs/2212.01156. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Sort

/-!
# Core Definitions for Optimal BWT of String Collections

This module formalizes the foundational stringology definitions from Sections 2 and 3 of
Cenzato, Guerrini, Lipták, and Rosone, *"Computing the optimal BWT of very large string
collections"* (`arXiv:2212.01156`):

- Strings, suffixes, rotations, lexicographic and colexicographic orders, Parikh vectors,
  and equal-letter run counts (`Section 2`, `main.tex:311-318`).
- Single-string suffix array, suffix-based BWT, rotation-based BWT, and their equivalence
  (`Section 2`, `main.tex:320-321`, Footnote 2).
- Ordered string collections `M : Fin k → List α`, total length `‖M‖`, distinct-dollar
  alphabets `Fin k ⊕ₗ α`, non-concatenated and concatenated collection BWTs, multidollar
  BWT (`mdolBWT`), and their agreement up to dollar symbols (`Section 1`, `Figure 1`,
  `Section 2`, `main.tex:217-223, 301, 323-326`).
- The SAP-array, SAP-intervals, interesting intervals, and the reduced SAP-array
  (`Section 3`, `main.tex:335-353`).
-/

public section

namespace Papers.arxiv_2212_01156

section RunsAndParikh

variable {α : Type*} [DecidableEq α]

/-- The Parikh vector of a string `s : List α`, mapping each character `c` to its multiplicity
`s.count c` in `s` (`Section 2`, `main.tex:312-313`). -/
@[expose] def parikhVec (s : List α) : α →₀ ℕ where
  support := s.toFinset
  toFun c := s.count c
  mem_support_toFun c := by
    rw [List.mem_toFinset, ne_eq, List.count_eq_zero]
    exact not_not.symm

@[simp]
theorem parikhVec_apply (s : List α) (c : α) : parikhVec s c = s.count c :=
  rfl

@[simp]
theorem parikhVec_support (s : List α) : (parikhVec s).support = s.toFinset :=
  rfl

@[simp]
theorem parikhVec_nil : parikhVec ([] : List α) = 0 := by
  ext c
  simp

@[simp]
theorem parikhVec_singleton (a : α) : parikhVec [a] = Finsupp.single a 1 := by
  ext c
  by_cases h : a = c
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem parikhVec_append (s t : List α) : parikhVec (s ++ t) = parikhVec s + parikhVec t := by
  ext c
  simp [List.count_append]

theorem parikhVec_replicate (n : ℕ) (a : α) :
    parikhVec (List.replicate n a) = Finsupp.single a n := by
  ext c
  by_cases h : a = c
  · subst h
    simp
  · simp [List.count_replicate, h, Ne.symm h]

theorem parikhVec_eq_iff_perm {s t : List α} : parikhVec s = parikhVec t ↔ s.Perm t := by
  rw [List.perm_iff_count]
  constructor
  · intro h c
    simpa using DFunLike.congr_fun h c
  · intro h
    ext c
    simpa using h c

theorem parikhVec_sum (s : List α) : (parikhVec s).sum (fun _ n ↦ n) = s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have hcons : a :: t = [a] ++ t := rfl
    rw [hcons, parikhVec_append, parikhVec_singleton]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih]
    simp [Nat.add_comm]

/-- The number of maximal equal-letter runs in a string `s : List α` (`Section 2`,
`main.tex:313`). -/
@[expose] def numRuns : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + numRuns (b :: t)

@[simp]
theorem numRuns_nil : numRuns ([] : List α) = 0 :=
  rfl

@[simp]
theorem numRuns_singleton (a : α) : numRuns [a] = 1 :=
  rfl

theorem numRuns_cons_cons (a b : α) (t : List α) :
    numRuns (a :: b :: t) = (if a = b then 0 else 1) + numRuns (b :: t) :=
  rfl

private theorem length_destutter'_ne (a : α) (t : List α) :
    (List.destutter' (· ≠ ·) a t).length = numRuns (a :: t) := by
  induction t generalizing a with
  | nil => simp [List.destutter', numRuns]
  | cons b r ih =>
    by_cases hab : a = b
    · subst hab
      simp [List.destutter', numRuns, ih]
    · simp [List.destutter', numRuns, hab, ih, Nat.add_comm]

/-- `numRuns s` agrees with the length of Mathlib's `List.destutter (· ≠ ·) s`. -/
theorem numRuns_eq_length_destutter (s : List α) :
    numRuns s = (s.destutter (· ≠ ·)).length := by
  cases s with
  | nil => rfl
  | cons a t => exact (length_destutter'_ne a t).symm

@[simp]
theorem numRuns_replicate_succ (n : ℕ) (a : α) : numRuns (List.replicate (n + 1) a) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, numRuns_cons_cons]
    simpa [List.replicate_succ] using ih

theorem numRuns_pos_of_ne_nil {s : List α} (hs : s ≠ []) : 1 ≤ numRuns s := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b r ih =>
      rw [numRuns_cons_cons]
      have hpos := ih b (List.cons_ne_nil b r)
      omega

theorem numRuns_eq_zero_iff {s : List α} : numRuns s = 0 ↔ s = [] := by
  constructor
  · intro h
    by_contra hne
    have := numRuns_pos_of_ne_nil hne
    omega
  · rintro rfl
    rfl

theorem numRuns_le_length (s : List α) : numRuns s ≤ s.length := by
  rw [numRuns_eq_length_destutter]
  exact (List.destutter_sublist (· ≠ ·) s).length_le

/-- Exact run-count formula for concatenating two nonempty strings: runs add, minus `1` if the
last character of the left string matches the first character of the right string. -/
theorem numRuns_append_add_match {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    numRuns (u ++ v) + (if u.getLast hu = v.head hv then 1 else 0) =
      numRuns u + numRuns v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a t =>
    induction t generalizing a with
    | nil =>
      cases v with
      | nil => exact absurd rfl hv
      | cons b r =>
        by_cases hab : a = b
        · simp [hab, numRuns_cons_cons, Nat.add_comm]
        · simp [hab, numRuns_cons_cons]
    | cons b r ih =>
      have ht : b :: r ≠ [] := List.cons_ne_nil b r
      have hlast : (a :: b :: r).getLast hu = (b :: r).getLast ht := rfl
      rw [List.cons_append, List.cons_append, numRuns_cons_cons, numRuns_cons_cons, hlast]
      have hrec := ih b ht
      rw [List.cons_append] at hrec
      omega

/-- The number of runs of a string is at least the number of distinct characters it contains. -/
theorem card_toFinset_le_numRuns (s : List α) : s.toFinset.card ≤ numRuns s := by
  cases s with
  | nil => simp
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b r ih =>
      rw [numRuns_cons_cons]
      by_cases hab : a = b
      · subst hab
        have hfin : (a :: a :: r).toFinset = (a :: r).toFinset := by
          ext x
          simp
        rw [hfin]
        simpa using ih a
      · have hfin : (a :: b :: r).toFinset = insert a (b :: r).toFinset := by
          ext x
          simp
        rw [hfin]
        have hle := Finset.card_insert_le a (b :: r).toFinset
        have hih := ih b
        simp only [hab, ↓reduceIte]
        omega

/-- If a string contains at least two distinct characters and starts and ends with the same
character, then its number of runs strictly exceeds its number of distinct characters. -/
theorem card_toFinset_add_one_le_numRuns_of_head_eq_getLast {s : List α} (hs : s ≠ [])
    (hcard : 2 ≤ s.toFinset.card) (heq : s.head hs = s.getLast hs) :
    s.toFinset.card + 1 ≤ numRuns s := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a t =>
    induction t generalizing a with
    | nil =>
      simp at hcard
    | cons b r ih =>
      rw [numRuns_cons_cons]
      by_cases hab : a = b
      · subst hab
        have hfin : (a :: a :: r).toFinset = (a :: r).toFinset := by
          ext x
          simp
        have hlast : (a :: a :: r).getLast hs = (a :: r).getLast (List.cons_ne_nil a r) := rfl
        rw [hfin] at hcard ⊢
        simp only [↓reduceIte, zero_add]
        exact ih a (List.cons_ne_nil a r) hcard (by simpa [hlast] using heq)
      · -- Since `a = getLast (a :: b :: r) = getLast (b :: r)`, we have `a ∈ (b :: r)`,
        -- so `(a :: b :: r).toFinset = (b :: r).toFinset`!
        have ha_mem : a ∈ b :: r := by
          have hlast : (a :: b :: r).getLast hs = (b :: r).getLast (List.cons_ne_nil b r) := rfl
          have ha_eq : a = (b :: r).getLast (List.cons_ne_nil b r) := by
            simpa [hlast] using heq
          rw [ha_eq]
          exact List.getLast_mem (List.cons_ne_nil b r)
        have hfin : (a :: b :: r).toFinset = (b :: r).toFinset := by
          ext x
          simp only [List.mem_toFinset, List.mem_cons]
          exact ⟨fun h ↦ h.elim (fun hxa ↦ List.mem_cons.mp (hxa ▸ ha_mem)) id, Or.inr⟩
        rw [hfin]
        simp only [hab, ↓reduceIte]
        have hle := card_toFinset_le_numRuns (b :: r)
        omega

/-- A nonempty string with at most one distinct character has exactly one run. -/
theorem numRuns_eq_one_of_card_le_one {s : List α} (hs : s ≠ []) (hc : s.toFinset.card ≤ 1) :
    numRuns s = 1 := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a t =>
    have hall : ∀ x ∈ a :: t, x = a := by
      intro x hx
      have ha_mem : a ∈ (a :: t).toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have hx_mem : x ∈ (a :: t).toFinset := List.mem_toFinset.mpr hx
      exact Finset.card_le_one.mp hc x hx_mem a ha_mem
    have hrep : a :: t = List.replicate (t.length + 1) a := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp [hall _ (List.getElem_mem hi)]
    rw [hrep]
    exact numRuns_replicate_succ t.length a

end RunsAndParikh

section Orders

variable {α : Type*} [LinearOrder α]

/-- Computable boolean test for lexicographic `≤` on `List α`. -/
@[expose] def listLexLe (u v : List α) : Bool :=
  decide (List.Lex (· < ·) u v ∨ u = v)

theorem listLexLe_eq_true_iff (u v : List α) : listLexLe u v = true ↔ u ≤ v := by
  simp only [listLexLe, decide_eq_true_eq, le_iff_lt_or_eq]
  rfl

/-- Colexicographic strict order on strings: `s <_{colex} t` iff `s.reverse <_{lex} t.reverse`
(`Section 2`, `main.tex:318`). -/
def colexLt (s t : List α) : Prop :=
  s.reverse < t.reverse

/-- Colexicographic weak order on strings. -/
def colexLe (s t : List α) : Prop :=
  s.reverse ≤ t.reverse

/-- Computable boolean test for colexicographic `≤`. -/
@[expose] def colexLeBool (s t : List α) : Bool :=
  listLexLe s.reverse t.reverse

theorem colexLeBool_eq_true_iff (s t : List α) : colexLeBool s t = true ↔ colexLe s t :=
  listLexLe_eq_true_iff s.reverse t.reverse

theorem colexLt_iff (s t : List α) : colexLt s t ↔ s.reverse < t.reverse :=
  Iff.rfl

theorem colexLe_iff (s t : List α) : colexLe s t ↔ s.reverse ≤ t.reverse :=
  Iff.rfl

/-- If `u` and `v` are lists over `β` and `c, d : β` satisfy `c < b` and `d < b` for every
letter `b` occurring in `u` or `v`, then comparing `(u ++ [c]) ++ x` against `(v ++ [d]) ++ y`
depends only on `u, v` and (when `u = v` and `c ≠ d`) on `c` vs `d`. -/
theorem lex_sentinel_append_iff {β : Type*} [LinearOrder β]
    {u v x y : List β} {c d : β}
    (hu : ∀ a ∈ u, c < a ∧ d < a) (hv : ∀ b ∈ v, c < b ∧ d < b) (hne : u = v → c ≠ d) :
    (u ++ c :: x) < (v ++ d :: y) ↔ (u < v ∨ (u = v ∧ c < d)) := by
  change List.Lex (· < ·) (u ++ c :: x) (v ++ d :: y) ↔ (List.Lex (· < ·) u v ∨ (u = v ∧ c < d))
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      have hcd : c ≠ d := hne rfl
      simp only [List.nil_append, true_and]
      constructor
      · intro h
        cases h with
        | rel hlt => exact Or.inr hlt
        | cons _ => exact absurd rfl hcd
      · rintro (h | hlt)
        · cases h
        · exact List.Lex.rel hlt
    | cons b v' =>
      have hcb : c < b := (hv b List.mem_cons_self).1
      simp only [List.nil_append, List.cons_append, reduceCtorEq, false_and, or_false]
      exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.rel hcb⟩
  | cons a u' ih =>
    cases v with
    | nil =>
      have hda : d < a := (hu a List.mem_cons_self).2
      simp only [List.cons_append, List.nil_append, reduceCtorEq, false_and, or_false]
      constructor
      · intro h
        cases h with
        | rel had => exact absurd (lt_trans hda had) (lt_irrefl d)
        | cons _ => exact absurd rfl (ne_of_lt hda)
      · intro h
        cases h
    | cons b v' =>
      simp only [List.cons_append]
      rcases lt_trichotomy a b with hab | rfl | hba
      · constructor
        · intro _
          exact Or.inl (List.Lex.rel hab)
        · intro _
          exact List.Lex.rel hab
      · simp only [List.lex_cons_iff, List.cons.injEq, true_and]
        exact ih (fun z hz ↦ hu z (List.mem_cons_of_mem a hz))
          (fun z hz ↦ hv z (List.mem_cons_of_mem a hz))
          (fun h ↦ hne (congrArg (a :: ·) h))
      · constructor
        · intro h
          cases h with
          | rel hab => exact absurd (lt_trans hab hba) (lt_irrefl a)
          | cons _ => exact absurd rfl (ne_of_lt hba)
        · rintro (h | ⟨heq, _⟩)
          · cases h with
            | rel hab => exact absurd (lt_trans hab hba) (lt_irrefl a)
            | cons _ => exact absurd rfl (ne_of_lt hba)
          · exact absurd (List.cons.inj heq).1 (ne_of_gt hba)

end Orders

section SingleStringBWT

variable {α : Type*}

/-- Terminated string `S$` over `WithBot α`, appending the unique smallest sentinel `⊥`
(`Section 2`, `main.tex:316`). -/
@[expose] def termString (s : List α) : List (WithBot α) :=
  s.map WithBot.some ++ [⊥]

@[simp]
theorem termString_length (s : List α) : (termString s).length = s.length + 1 := by
  simp [termString]

theorem termString_getElem_lt (s : List α) {i : ℕ} (hi : i < s.length) :
    (termString s)[i]'(by simp [termString]; omega) = ↑(s[i]) := by
  have hi' : i < (s.map WithBot.some).length := by simpa using hi
  simp [termString, List.getElem_append_left hi']

theorem termString_getElem_last (s : List α) :
    (termString s)[s.length]'(by simp [termString]) = ⊥ := by
  simp [termString]

/-- The `i`-th suffix (0-indexed) of a string `s` (`Section 2`, `main.tex:311`). -/
@[expose] def suffixAt {β : Type*} (s : List β) (i : ℕ) : List β :=
  s.drop i

/-- The `i`-th cyclic rotation (conjugate, 0-indexed) of `s` (`Section 2`, `main.tex:311`). -/
@[expose] def rotationAt {β : Type*} (s : List β) (i : ℕ) : List β :=
  s.rotate i

/-- The character preceding suffix `i` in `termString s` (`⊥` if `i = 0`, else `s[i - 1]`). -/
@[expose] def singleBWTChar (s : List α) (i : Fin (s.length + 1)) : WithBot α :=
  if h : i.1 = 0 then ⊥ else ↑(s[i.1 - 1]'(by omega))

theorem suffixAt_termString_eq (s : List α) (i : Fin (s.length + 1)) :
    suffixAt (termString s) i.1 = (s.drop i.1).map WithBot.some ++ [⊥] := by
  have hi : i.1 ≤ (s.map WithBot.some).length := by simp; omega
  simp [suffixAt, termString, List.drop_append_of_le_length hi, List.map_drop]

theorem rotationAt_termString_eq (s : List α) (i : Fin (s.length + 1)) :
    rotationAt (termString s) i.1 =
      (s.drop i.1).map WithBot.some ++ ⊥ :: (s.take i.1).map WithBot.some := by
  have hi : i.1 ≤ (termString s).length := by simp
  have hrot : (termString s).rotate i.1 = (termString s).drop i.1 ++ (termString s).take i.1 :=
    List.rotate_eq_drop_append_take hi
  have hi' : i.1 ≤ (s.map WithBot.some).length := by simp; omega
  rw [rotationAt, hrot]
  have hdrop : (termString s).drop i.1 = (s.drop i.1).map WithBot.some ++ [⊥] :=
    suffixAt_termString_eq s i
  have htake : (termString s).take i.1 = (s.take i.1).map WithBot.some := by
    simp [termString, List.take_append_of_le_length hi', List.map_take]
  rw [hdrop, htake, List.append_assoc, List.singleton_append]

theorem rotationAt_termString_getLast (s : List α) (i : Fin (s.length + 1)) :
    (rotationAt (termString s) i.1).getLast (by simp [rotationAt, termString]) =
      singleBWTChar s i := by
  simp only [rotationAt_termString_eq]
  by_cases h : i.1 = 0
  · simp [h, singleBWTChar]
  · have htake_ne : ((s.take i.1).map WithBot.some) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff, List.take_eq_nil_iff]
      have hlen : 0 < s.length := by omega
      intro h0
      rcases h0 with hzero | hnil
      · exact h hzero
      · simp [hnil] at hlen
    have hright_ne : (⊥ :: (s.take i.1).map WithBot.some) ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_append_of_ne_nil _ hright_ne, List.getLast_cons htake_ne]
    simp only [singleBWTChar, h, ↓reduceDIte]
    rw [List.getLast_eq_getElem]
    have hmin : min i.1 s.length = i.1 := Nat.min_eq_left (by omega)
    simp [hmin]

theorem suffixAt_termString_injective (s : List α) :
    Function.Injective (fun i : Fin (s.length + 1) ↦ suffixAt (termString s) i.1) := by
  intro i j hij
  have hlen := congrArg List.length hij
  simp only [suffixAt, List.length_drop, termString_length] at hlen
  exact Fin.ext (by omega)

variable [LinearOrder α]

/-- Sorting indices `Fin (s.length + 1)` by lexicographic order of suffixes of `termString s`
(`Section 2`, `main.tex:320`). -/
@[expose] def suffixArrayList (s : List α) : List (Fin (s.length + 1)) :=
  (List.finRange (s.length + 1)).mergeSort fun i j ↦
    listLexLe (suffixAt (termString s) i.1) (suffixAt (termString s) j.1)

theorem suffixArrayList_length (s : List α) : (suffixArrayList s).length = s.length + 1 := by
  simp [suffixArrayList]

theorem suffixArrayList_perm (s : List α) :
    (suffixArrayList s).Perm (List.finRange (s.length + 1)) :=
  List.mergeSort_perm _ _

/-- Suffix-based Burrows–Wheeler Transform of a single terminated string `S$`
(`Section 2`, `main.tex:320-321`). -/
@[expose] def singleBWT (s : List α) : List (WithBot α) :=
  (suffixArrayList s).map (singleBWTChar s)

/-- Sorting indices `Fin (s.length + 1)` by lexicographic order of rotations of `termString s`. -/
@[expose] def rotationOrderList (s : List α) : List (Fin (s.length + 1)) :=
  (List.finRange (s.length + 1)).mergeSort fun i j ↦
    listLexLe (rotationAt (termString s) i.1) (rotationAt (termString s) j.1)

/-- Rotation-based Burrows–Wheeler Transform: the last character of each rotation of `S$` sorted
lexicographically (`Section 2`, Footnote 2, `main.tex:321`). -/
@[expose] def rotationBWT (s : List α) : List (WithBot α) :=
  (rotationOrderList s).map fun i ↦
    (rotationAt (termString s) i.1).getLast (by simp [rotationAt, termString])

/-- Comparing rotations of `S$` agrees identically with comparing suffixes of `S$`. -/
theorem rotationAt_lt_iff_suffixAt_lt (s : List α) (i j : Fin (s.length + 1)) :
    rotationAt (termString s) i.1 < rotationAt (termString s) j.1 ↔
      suffixAt (termString s) i.1 < suffixAt (termString s) j.1 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [rotationAt_termString_eq, rotationAt_termString_eq,
      suffixAt_termString_eq, suffixAt_termString_eq]
    have hu : ∀ a ∈ (s.drop i.1).map WithBot.some, (⊥ : WithBot α) < a ∧ (⊥ : WithBot α) < a := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
      exact ⟨WithBot.bot_lt_coe c, WithBot.bot_lt_coe c⟩
    have hv : ∀ b ∈ (s.drop j.1).map WithBot.some, (⊥ : WithBot α) < b ∧ (⊥ : WithBot α) < b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
      exact ⟨WithBot.bot_lt_coe c, WithBot.bot_lt_coe c⟩
    have hne : (s.drop i.1).map WithBot.some ≠ (s.drop j.1).map WithBot.some := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_map, List.length_drop] at hlen
      exact hij (Fin.ext (by omega))
    have h1 := lex_sentinel_append_iff (x := (s.take i.1).map WithBot.some)
      (y := (s.take j.1).map WithBot.some) hu hv (fun heq ↦ absurd heq hne)
    have h2 := lex_sentinel_append_iff (x := []) (y := []) hu hv (fun heq ↦ absurd heq hne)
    rw [h1, h2]

theorem rotationOrderList_eq_suffixArrayList (s : List α) :
    rotationOrderList s = suffixArrayList s := by
  unfold rotationOrderList suffixArrayList
  congr 1
  funext i j
  rw [Bool.eq_iff_iff, listLexLe_eq_true_iff, listLexLe_eq_true_iff,
    le_iff_lt_or_eq, le_iff_lt_or_eq, rotationAt_lt_iff_suffixAt_lt]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun heq ↦ hne (suffixAt_termString_injective s heq)) with hlt | hgt
        · exact ne_of_lt ((rotationAt_lt_iff_suffixAt_lt s i j).mpr hlt) h
        · exact ne_of_gt ((rotationAt_lt_iff_suffixAt_lt s j i).mpr hgt) h
      rw [hij]
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (congrArg (fun k : Fin (s.length + 1) ↦ rotationAt (termString s) k.1)
        (suffixAt_termString_injective s h))

/-- Equivalence of the suffix-based and rotation-based BWT definitions for a `$`-terminated
string (`Section 2`, Footnote 2, `main.tex:321`). -/
theorem singleBWT_eq_rotationBWT (s : List α) : singleBWT s = rotationBWT s := by
  unfold singleBWT rotationBWT
  rw [rotationOrderList_eq_suffixArrayList]
  exact List.map_congr_left fun i _ ↦ (rotationAt_termString_getLast s i).symm

/-- The single-string BWT is a permutation of the characters of `S$`
(`Section 2`, `main.tex:321`). -/
theorem singleBWT_perm (s : List α) : (singleBWT s).Perm (termString s) := by
  have h1 : (singleBWT s).Perm ((List.finRange (s.length + 1)).map (singleBWTChar s)) :=
    (suffixArrayList_perm s).map (singleBWTChar s)
  have h2 : ((List.finRange (s.length + 1)).map (singleBWTChar s)).Perm (termString s) := by
    have heq : (List.finRange (s.length + 1)).map (singleBWTChar s) =
        ⊥ :: s.map WithBot.some := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_map, List.getElem_finRange]
        cases i with
        | zero => simp [singleBWTChar]
        | succ m => simp [singleBWTChar]
    rw [heq, termString]
    exact List.perm_append_singleton ⊥ (s.map WithBot.some) |>.symm
  exact h1.trans h2

end SingleStringBWT

section StringCollection

variable {α : Type*}

/-- Total length `‖M‖ = ∑ i, (|S_i| + 1)` of a string collection `M : Fin k → List α`
(`Section 2`, `main.tex:323`). -/
@[expose] def totalLen {k : ℕ} (M : Fin k → List α) : ℕ :=
  ∑ i : Fin k, ((M i).length + 1)

theorem totalLen_eq_sum {k : ℕ} (M : Fin k → List α) :
    totalLen M = ∑ i : Fin k, ((M i).length + 1) :=
  rfl

theorem totalLen_eq_sum_add {k : ℕ} (M : Fin k → List α) :
    totalLen M = (∑ i : Fin k, (M i).length) + k := by
  simp [totalLen, Finset.sum_add_distrib]

/-- A suffix position `(j, t)` in a string collection `M : Fin k → List α`, representing the
`t`-th suffix (0-indexed) of string `M j` terminated by `$_j`. -/
abbrev SuffixPos {k : ℕ} (M : Fin k → List α) : Type :=
  Σ j : Fin k, Fin ((M j).length + 1)

/-- The dollar-stripped `Σ`-suffix `S_j[t..n_j]` at position `p = ⟨j, t⟩`. -/
@[expose] def rawSuffix {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : List α :=
  (M p.1).drop p.2.1

theorem rawSuffix_eq_drop {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    rawSuffix M p = (M p.1).drop p.2.1 :=
  rfl

theorem rawSuffix_length {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    (rawSuffix M p).length = (M p.1).length - p.2.1 :=
  List.length_drop

theorem rawSuffix_end {k : ℕ} (M : Fin k → List α) (i : Fin k) :
    rawSuffix M ⟨i, ⟨(M i).length, Nat.lt_succ_self _⟩⟩ = [] :=
  List.drop_length

/-- The dollar-terminated suffix `S_j[t..n_j] $_j` over `Fin k ⊕ₗ α`. -/
@[expose] def termSuffix {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : List (Fin k ⊕ₗ α) :=
  (rawSuffix M p).map (fun c ↦ toLex (Sum.inr c)) ++ [toLex (Sum.inl p.1)]

/-- Collapse all distinct dollar symbols `$_1, ..., $_k` to the single unified sentinel `⊥`
(`Section 1`, `main.tex:222`). -/
@[expose] def collapseDollar {k : ℕ} (x : Fin k ⊕ₗ α) : WithBot α :=
  match ofLex x with
  | Sum.inl _ => ⊥
  | Sum.inr c => ↑c

@[simp]
theorem collapseDollar_inl {k : ℕ} (i : Fin k) :
    collapseDollar (α := α) (toLex (Sum.inl i)) = ⊥ :=
  rfl

@[simp]
theorem collapseDollar_inr {k : ℕ} (c : α) :
    collapseDollar (k := k) (toLex (Sum.inr c)) = ↑c :=
  rfl

/-- Preceding symbol in the non-concatenated collection BWT `{S_1$_1, ..., S_k$_k}`:
`$_j` if `t = 0`, else `S_j[t - 1]` (`Section 2`, `main.tex:326`). -/
@[expose] def bwtCharNoConcat {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : Fin k ⊕ₗ α :=
  if h : p.2.1 = 0 then toLex (Sum.inl p.1)
  else toLex (Sum.inr ((M p.1)[p.2.1 - 1]'(by omega)))

/-- Preceding symbol in the cyclic concatenated collection BWT `S_1$_1 ... S_k$_k`:
`$_{(j - 1) mod k}` if `t = 0`, else `S_j[t - 1]` (`Section 2`, `main.tex:325`). -/
@[expose] def bwtCharConcat {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : Fin k ⊕ₗ α :=
  if h : p.2.1 = 0 then
    toLex (Sum.inl ⟨(p.1.1 + k - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro hk; subst hk; exact Fin.elim0 p.1))⟩)
  else toLex (Sum.inr ((M p.1)[p.2.1 - 1]'(by omega)))

/-- Preceding symbol in the multidollar BWT (`mdolBWT`), collapsing all dollars to `⊥`
(`Section 1`, `main.tex:222-223`). -/
@[expose] def mdolChar {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : WithBot α :=
  if h : p.2.1 = 0 then ⊥
  else ↑((M p.1)[p.2.1 - 1]'(by omega))

theorem mdolChar_zero {k : ℕ} (M : Fin k → List α) {p : SuffixPos M} (h : p.2.1 = 0) :
    mdolChar M p = ⊥ := by
  simp [mdolChar, h]

theorem mdolChar_pos {k : ℕ} (M : Fin k → List α) {p : SuffixPos M} (h : 0 < p.2.1) :
    mdolChar M p = ↑((M p.1)[p.2.1 - 1]'(by omega)) := by
  have hne : p.2.1 ≠ 0 := Nat.ne_of_gt h
  simp [mdolChar, hne]

@[simp]
theorem collapseDollar_bwtCharNoConcat {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    collapseDollar (bwtCharNoConcat M p) = mdolChar M p := by
  unfold bwtCharNoConcat mdolChar
  split_ifs <;> rfl

@[simp]
theorem collapseDollar_bwtCharConcat {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    collapseDollar (bwtCharConcat M p) = mdolChar M p := by
  unfold bwtCharConcat mdolChar
  split_ifs <;> rfl

/-- At every non-initial suffix position `t > 0`, the concatenated and non-concatenated BWT
symbols are literally identical. -/
theorem bwtCharConcat_eq_noConcat_of_pos {k : ℕ} (M : Fin k → List α) {p : SuffixPos M}
    (hp : 0 < p.2.1) : bwtCharConcat M p = bwtCharNoConcat M p := by
  have hne : p.2.1 ≠ 0 := Nat.ne_of_gt hp
  simp [bwtCharConcat, bwtCharNoConcat, hne]

/-- Enumeration of all `totalLen M` suffix positions of a string collection `M`. -/
@[expose] def allSuffixPos {k : ℕ} (M : Fin k → List α) : List (SuffixPos M) :=
  (List.finRange k).flatMap fun j ↦
    (List.finRange ((M j).length + 1)).map fun t ↦ (⟨j, t⟩ : SuffixPos M)

theorem mem_allSuffixPos {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    p ∈ allSuffixPos M := by
  rcases p with ⟨j, t⟩
  simp only [allSuffixPos, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  exact ⟨j, t, rfl⟩

theorem allSuffixPos_nodup {k : ℕ} (M : Fin k → List α) : (allSuffixPos M).Nodup := by
  unfold allSuffixPos
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ (List.nodup_finRange _).map (fun _ _ h ↦ by simpa using h), ?_⟩
  exact (List.nodup_finRange k).imp fun {j₁ j₂} hne ↦ by
    intro p hp₁ hp₂
    simp only [List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨t₁, rfl⟩
    rcases hp₂ with ⟨t₂, heq⟩
    exact hne (congrArg Sigma.fst heq).symm

theorem allSuffixPos_length {k : ℕ} (M : Fin k → List α) :
    (allSuffixPos M).length = totalLen M := by
  simp only [allSuffixPos, List.length_flatMap, List.length_map, List.length_finRange, totalLen]
  rw [← Fin.sum_univ_def]

theorem rawSuffix_injective_same_string {k : ℕ} (M : Fin k → List α) {p q : SuffixPos M}
    (h1 : p.1 = q.1) (h2 : rawSuffix M p = rawSuffix M q) : p = q := by
  rcases p with ⟨j₁, t₁⟩
  rcases q with ⟨j₂, t₂⟩
  simp only at h1
  subst h1
  have hlen := congrArg List.length h2
  simp only [rawSuffix, List.length_drop] at hlen
  have ht : t₁ = t₂ := Fin.ext (by omega)
  subst ht
  rfl

theorem termSuffix_injective {k : ℕ} (M : Fin k → List α) :
    Function.Injective (termSuffix M) := by
  intro p q h
  have hlen := congrArg List.length h
  simp only [termSuffix, List.length_append, List.length_map, List.length_singleton] at hlen
  rcases List.append_inj h (by simp; omega) with ⟨hmap, hsing⟩
  have hraw : rawSuffix M p = rawSuffix M q :=
    List.map_injective_iff.mpr (fun a b hab ↦ Sum.inr.inj (congrArg ofLex hab)) hmap
  have hj : p.1 = q.1 := Sum.inl.inj (congrArg ofLex (List.singleton_inj.mp hsing))
  exact rawSuffix_injective_same_string M hj hraw

/-- The concatenated string `S_1 $_1 S_2 $_2 ... S_k $_k` (`Section 2`, `main.tex:325`). -/
@[expose] def concatString {k : ℕ} (M : Fin k → List α) : List (Fin k ⊕ₗ α) :=
  (List.finRange k).flatMap fun j ↦ (M j).map (fun c ↦ toLex (Sum.inr c)) ++ [toLex (Sum.inl j)]

/-- The starting index of string `j` inside `concatString M`. -/
@[expose] def concatStart {k : ℕ} (M : Fin k → List α) (j : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < j), ((M i).length + 1)

/-- The global index in `concatString M` corresponding to suffix position `p = ⟨j, t⟩`. -/
@[expose] def concatOffset {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : ℕ :=
  concatStart M p.1 + p.2.1

theorem concatString_length {k : ℕ} (M : Fin k → List α) :
    (concatString M).length = totalLen M := by
  simp only [concatString, List.length_flatMap, List.length_append, List.length_map,
    List.length_singleton, totalLen]
  rw [← Fin.sum_univ_def]

private theorem concatString_split {k : ℕ} (M : Fin k → List α) (j : Fin k) :
    ∃ pre suf : List (Fin k ⊕ₗ α),
      concatString M = pre ++
        ((M j).map (fun c ↦ toLex (Sum.inr c)) ++ [toLex (Sum.inl j)]) ++ suf ∧
      pre.length = concatStart M j := by
  let f : Fin k → List (Fin k ⊕ₗ α) :=
    fun i ↦ (M i).map (fun c ↦ toLex (Sum.inr c)) ++ [toLex (Sum.inl i)]
  have hfr : List.finRange k =
      (List.finRange k).take j.1 ++ [j] ++ (List.finRange k).drop (j.1 + 1) := by
    have htake : (List.finRange k).take j.1 ++ [j] = (List.finRange k).take (j.1 + 1) := by
      rw [List.take_succ_eq_append_getElem (by simp)]
      simp
    rw [htake, List.take_append_drop]
  refine ⟨((List.finRange k).take j.1).flatMap f, ((List.finRange k).drop (j.1 + 1)).flatMap f,
    ?_, ?_⟩
  · unfold concatString
    conv_lhs => rw [hfr]
    simp [List.flatMap_append, f]
  · simp only [List.length_flatMap, List.length_append, List.length_map, List.length_singleton,
      concatStart, f]
    have hsub : ((List.finRange k).take j.1).toFinset =
        Finset.univ.filter (fun i : Fin k ↦ i < j) := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        rw [List.mem_iff_getElem] at hi
        rcases hi with ⟨idx, hidx, hget⟩
        rw [List.length_take_of_le (by simp)] at hidx
        rw [List.getElem_take, List.getElem_finRange] at hget
        exact Fin.mk_lt_mk.mpr (by rw [← hget]; exact hidx)
      · intro hij
        rw [List.mem_iff_getElem]
        refine ⟨i.1, ?_, ?_⟩
        · rw [List.length_take_of_le (by simp)]
          exact hij
        · simp [List.getElem_take, List.getElem_finRange]
    rw [← hsub, List.sum_toFinset _ ((List.nodup_finRange k).sublist (List.take_sublist _ _))]

/-- Dropping `concatOffset M p` characters from `concatString M` begins with `termSuffix M p`. -/
theorem concatString_drop_eq {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    ∃ rest : List (Fin k ⊕ₗ α),
      (concatString M).drop (concatOffset M p) = termSuffix M p ++ rest := by
  rcases concatString_split M p.1 with ⟨pre, suf, hsplit, hprelen⟩
  refine ⟨suf, ?_⟩
  rw [hsplit, concatOffset, ← hprelen, List.append_assoc, List.drop_append]
  simp only [Nat.le_add_right, List.drop_of_length_le, Nat.add_sub_cancel_left, List.nil_append]
  have hle : p.2.1 ≤ ((M p.1).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α))).length := by
    simp
    omega
  rw [List.append_assoc, List.drop_append_of_le_length hle, ← List.map_drop, ← List.append_assoc]
  rfl

variable [LinearOrder α]

/-- Helper: mapping `Sum.inr` into `Fin k ⊕ₗ α` preserves and reflects lexicographic `<`. -/
private theorem map_inr_lt_iff {k : ℕ} (u v : List α) :
    u.map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) <
      v.map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) ↔ u < v := by
  change List.Lex (· < ·) _ _ ↔ List.Lex (· < ·) _ _
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [List.map_nil]
      exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
    | cons b v' =>
      simp only [List.map_nil, List.map_cons]
      exact ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | cons a u' ih =>
    cases v with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
    | cons b v' =>
      simp only [List.map_cons]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hlt : (toLex (Sum.inr a) : Fin k ⊕ₗ α) < toLex (Sum.inr b) :=
          Sum.Lex.inr_lt_inr_iff.mpr hab
        exact ⟨fun _ ↦ .rel hab, fun _ ↦ .rel hlt⟩
      · rw [List.lex_cons_iff, List.lex_cons_iff]
        exact ih v'
      · have hgt : (toLex (Sum.inr b) : Fin k ⊕ₗ α) < toLex (Sum.inr a) :=
          Sum.Lex.inr_lt_inr_iff.mpr hba
        constructor
        · intro h
          cases h with
          | rel hlt => exact absurd (lt_trans hlt hgt) (lt_irrefl _)
          | cons _ => exact absurd rfl (ne_of_lt hgt)
        · intro h
          cases h with
          | rel hlt => exact absurd (lt_trans hlt hba) (lt_irrefl _)
          | cons _ => exact absurd rfl (ne_of_lt hba)

/-- Fundamental order characterization of distinct-dollar suffixes:
`S_j[t..] $_j < S_{j'}[t'..] $_{j'}` iff `S_j[t..] < S_{j'}[t'..]` or
(`S_j[t..] = S_{j'}[t'..]` and `j < j'`). -/
theorem termSuffix_lt_iff {k : ℕ} (M : Fin k → List α) (p q : SuffixPos M) :
    termSuffix M p < termSuffix M q ↔
      rawSuffix M p < rawSuffix M q ∨ (rawSuffix M p = rawSuffix M q ∧ p.1 < q.1) := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · unfold termSuffix
    have hinj : Function.Injective (fun c : α ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) :=
      fun a b hab ↦ Sum.inr.inj (congrArg ofLex hab)
    have hu : ∀ a ∈ (rawSuffix M p).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)),
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) < a ∧ (toLex (Sum.inl q.1) : Fin k ⊕ₗ α) < a := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
      exact ⟨Sum.Lex.sep p.1 c, Sum.Lex.sep q.1 c⟩
    have hv : ∀ b ∈ (rawSuffix M q).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)),
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) < b ∧ (toLex (Sum.inl q.1) : Fin k ⊕ₗ α) < b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
      exact ⟨Sum.Lex.sep p.1 c, Sum.Lex.sep q.1 c⟩
    have hne : (rawSuffix M p).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) =
        (rawSuffix M q).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) →
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) ≠ toLex (Sum.inl q.1) := by
      intro hmap heq
      have hraw : rawSuffix M p = rawSuffix M q := List.map_injective_iff.mpr hinj hmap
      have hj : p.1 = q.1 := Sum.inl.inj (congrArg ofLex heq)
      exact hpq (rawSuffix_injective_same_string M hj hraw)
    have hmain := lex_sentinel_append_iff (x := []) (y := []) hu hv hne
    rw [hmain, map_inr_lt_iff, (List.map_injective_iff.mpr hinj).eq_iff, Sum.Lex.inl_lt_inl_iff]

/-- The unique lexicographically sorted list of all suffix positions of `M`. -/
@[expose] def sortedSuffixList {k : ℕ} (M : Fin k → List α) : List (SuffixPos M) :=
  (allSuffixPos M).mergeSort fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q)

theorem sortedSuffixList_perm {k : ℕ} (M : Fin k → List α) :
    (sortedSuffixList M).Perm (allSuffixPos M) :=
  List.mergeSort_perm _ _

theorem sortedSuffixList_length {k : ℕ} (M : Fin k → List α) :
    (sortedSuffixList M).length = totalLen M := by
  rw [(sortedSuffixList_perm M).length_eq, allSuffixPos_length]

theorem sortedSuffixList_nodup {k : ℕ} (M : Fin k → List α) :
    (sortedSuffixList M).Nodup :=
  (sortedSuffixList_perm M).nodup_iff.mpr (allSuffixPos_nodup M)

theorem mem_sortedSuffixList {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    p ∈ sortedSuffixList M :=
  (sortedSuffixList_perm M).mem_iff.mpr (mem_allSuffixPos M p)

theorem sortedSuffixList_pairwise_lt {k : ℕ} (M : Fin k → List α) :
    (sortedSuffixList M).Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) := by
  have hle : (sortedSuffixList M).Pairwise (fun p q ↦ termSuffix M p ≤ termSuffix M q) := by
    have hp := List.pairwise_mergeSort (l := allSuffixPos M)
      (le := fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q))
      (by
        intro a b c hab hbc
        rw [listLexLe_eq_true_iff] at hab hbc ⊢
        exact le_trans hab hbc)
      (by
        intro a b
        rw [Bool.or_eq_true, listLexLe_eq_true_iff, listLexLe_eq_true_iff]
        exact le_total _ _)
    exact hp.imp fun h ↦ (listLexLe_eq_true_iff _ _).mp h
  have hnd : (sortedSuffixList M).Pairwise (· ≠ ·) := sortedSuffixList_nodup M
  exact (hle.and hnd).imp fun ⟨hle', hne'⟩ ↦
    lt_of_le_of_ne hle' (fun heq ↦ hne' (termSuffix_injective M heq))

/-- Uniqueness of the strictly sorted suffix list: any permutation of `allSuffixPos M` that is
pairwise strictly increasing in `termSuffix M` equals `sortedSuffixList M`. -/
theorem eq_sortedSuffixList_of_perm_pairwise {k : ℕ} (M : Fin k → List α)
    {l : List (SuffixPos M)} (hperm : l.Perm (allSuffixPos M))
    (hsort : l.Pairwise (fun p q ↦ termSuffix M p < termSuffix M q)) :
    l = sortedSuffixList M := by
  apply (hperm.trans (sortedSuffixList_perm M).symm).eq_of_pairwise
    (le := fun p q ↦ termSuffix M p < termSuffix M q)
  · intro x _ y _ hxy hyx
    exact absurd (lt_trans hxy hyx) (lt_irrefl _)
  · exact hsort
  · exact sortedSuffixList_pairwise_lt M

/-- The non-concatenated collection BWT `{S_1$_1, ..., S_k$_k}` (`Section 2`, `main.tex:326`). -/
@[expose] def noConcatBWT {k : ℕ} (M : Fin k → List α) : List (Fin k ⊕ₗ α) :=
  (sortedSuffixList M).map (bwtCharNoConcat M)

/-- The multidollar BWT (`mdolBWT`) of string collection `M`, collapsing all dollars to `⊥`
(`Section 1`, `Figure 1`, `main.tex:222-223`). -/
@[expose] def mdolBWT {k : ℕ} (M : Fin k → List α) : List (WithBot α) :=
  (sortedSuffixList M).map (mdolChar M)

theorem mdolBWT_eq_map {k : ℕ} (M : Fin k → List α) :
    mdolBWT M = (sortedSuffixList M).map (mdolChar M) :=
  rfl

theorem mdolBWT_length {k : ℕ} (M : Fin k → List α) : (mdolBWT M).length = totalLen M := by
  simp [mdolBWT, sortedSuffixList_length]

theorem noConcatBWT_map_collapseDollar {k : ℕ} (M : Fin k → List α) :
    (noConcatBWT M).map collapseDollar = mdolBWT M := by
  simp [noConcatBWT, mdolBWT, List.map_map, Function.comp_def]

/-- Comparing suffixes of the concatenated string `S_1 $_1 ... S_k $_k` agrees identically with
comparing `termSuffix M` without concatenation (`Section 2`, `main.tex:325-326`). -/
theorem concatString_suffix_lt_iff {k : ℕ} (M : Fin k → List α) (p q : SuffixPos M) :
    suffixAt (concatString M) (concatOffset M p) < suffixAt (concatString M) (concatOffset M q) ↔
      termSuffix M p < termSuffix M q := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · rcases concatString_drop_eq M p with ⟨rp, hrp⟩
    rcases concatString_drop_eq M q with ⟨rq, hrq⟩
    simp only [suffixAt, hrp, hrq, termSuffix, List.append_assoc, List.singleton_append]
    have hu : ∀ a ∈ (rawSuffix M p).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)),
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) < a ∧ (toLex (Sum.inl q.1) : Fin k ⊕ₗ α) < a := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
      exact ⟨Sum.Lex.sep p.1 c, Sum.Lex.sep q.1 c⟩
    have hv : ∀ b ∈ (rawSuffix M q).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)),
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) < b ∧ (toLex (Sum.inl q.1) : Fin k ⊕ₗ α) < b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
      exact ⟨Sum.Lex.sep p.1 c, Sum.Lex.sep q.1 c⟩
    have hne : (rawSuffix M p).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) =
        (rawSuffix M q).map (fun c ↦ (toLex (Sum.inr c) : Fin k ⊕ₗ α)) →
        (toLex (Sum.inl p.1) : Fin k ⊕ₗ α) ≠ toLex (Sum.inl q.1) := by
      intro hmap heq
      have hraw : rawSuffix M p = rawSuffix M q :=
        List.map_injective_iff.mpr (fun a b hab ↦ Sum.inr.inj (congrArg ofLex hab)) hmap
      have hj : p.1 = q.1 := Sum.inl.inj (congrArg ofLex heq)
      exact hpq (rawSuffix_injective_same_string M hj hraw)
    have h1 := lex_sentinel_append_iff (x := rp) (y := rq) hu hv hne
    have h2 := lex_sentinel_append_iff (x := []) (y := []) hu hv hne
    rw [h1, ← h2]

/-- Suffix-order sorting of `S_1 $_1 ... S_k $_k` equals `sortedSuffixList M`. -/
@[expose] def concatSortedPos {k : ℕ} (M : Fin k → List α) : List (SuffixPos M) :=
  (allSuffixPos M).mergeSort fun p q ↦
    listLexLe (suffixAt (concatString M) (concatOffset M p))
      (suffixAt (concatString M) (concatOffset M q))

theorem concatSortedPos_eq_sortedSuffixList {k : ℕ} (M : Fin k → List α) :
    concatSortedPos M = sortedSuffixList M := by
  unfold concatSortedPos sortedSuffixList
  congr 1
  funext p q
  rw [Bool.eq_iff_iff, listLexLe_eq_true_iff, listLexLe_eq_true_iff,
    le_iff_lt_or_eq, le_iff_lt_or_eq, concatString_suffix_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt ((concatString_suffix_lt_iff M p q).mpr hlt) h
      · exact ne_of_gt ((concatString_suffix_lt_iff M q p).mpr hgt) h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (congrArg (fun r ↦ suffixAt (concatString M) (concatOffset M r))
        (termSuffix_injective M h))

/-- The concatenated collection BWT (`S_1 $_1 ... S_k $_k` sorted by suffixes of the concatenation,
`Section 2`, `main.tex:325`). -/
@[expose] def concatBWT {k : ℕ} (M : Fin k → List α) : List (Fin k ⊕ₗ α) :=
  (concatSortedPos M).map (bwtCharConcat M)

/-- The concatenated and non-concatenated multidollar BWT approaches differ only in their dollar
symbols, so collapsing dollars yields the identical `mdolBWT` (`Section 1`, `Figure 1`,
`Section 2`, `main.tex:217-223, 301, 325-326`). -/
theorem concatBWT_map_collapseDollar {k : ℕ} (M : Fin k → List α) :
    (concatBWT M).map collapseDollar = mdolBWT M := by
  unfold concatBWT mdolBWT
  rw [concatSortedPos_eq_sortedSuffixList, List.map_map]
  exact List.map_congr_left fun p _ ↦ collapseDollar_bwtCharConcat M p

/-- At every index `i` where `mdolBWT M` has a non-dollar character, `concatBWT M` and
`noConcatBWT M` have the exact same symbol (`Figure 1` caption, `main.tex:301`). -/
theorem concatBWT_eq_noConcatBWT_of_ne_bot {k : ℕ} (M : Fin k → List α) {i : ℕ}
    (hi : i < totalLen M)
    (hnd : (mdolBWT M)[i]'(by rw [mdolBWT_length]; exact hi) ≠ ⊥) :
    (concatBWT M)[i]'(by
      simp only [concatBWT, List.length_map, concatSortedPos_eq_sortedSuffixList,
        sortedSuffixList_length]
      exact hi) =
    (noConcatBWT M)[i]'(by
      simp only [noConcatBWT, List.length_map, sortedSuffixList_length]
      exact hi) := by
  simp only [concatBWT, noConcatBWT, concatSortedPos_eq_sortedSuffixList, List.getElem_map]
  set p := (sortedSuffixList M)[i]'(by rw [sortedSuffixList_length]; exact hi)
  have hp : 0 < p.2.1 := by
    by_contra h0
    have hz : p.2.1 = 0 := by omega
    apply hnd
    simp [mdolBWT, p, mdolChar, hz]
  exact bwtCharConcat_eq_noConcat_of_pos M hp

end StringCollection

section SAPArray

variable {α : Type*}

/-- Build the SAP bitvector for a list of keys: `false` at index `0`, and `decide (w[i] = w[i-1])`
for `i > 0` (`Section 3`, `main.tex:335-336`). -/
@[expose] def sapArrayOfKeysAux {β : Type*} [DecidableEq β] (prev : β) : List β → List Bool
  | [] => []
  | w :: ws => decide (w = prev) :: sapArrayOfKeysAux w ws

/-- The SAP bitvector associated with a list of sorted keys (`Section 3`, `main.tex:335-336`). -/
@[expose] def sapArrayOfKeys {β : Type*} [DecidableEq β] : List β → List Bool
  | [] => []
  | w :: ws => false :: sapArrayOfKeysAux w ws

theorem sapArrayOfKeysAux_nil {β : Type*} [DecidableEq β] (prev : β) :
    sapArrayOfKeysAux prev [] = [] :=
  rfl

theorem sapArrayOfKeysAux_cons {β : Type*} [DecidableEq β] (prev w : β) (ws : List β) :
    sapArrayOfKeysAux prev (w :: ws) = decide (w = prev) :: sapArrayOfKeysAux w ws :=
  rfl

theorem sapArrayOfKeys_cons {β : Type*} [DecidableEq β] (w : β) (ws : List β) :
    sapArrayOfKeys (w :: ws) = false :: sapArrayOfKeysAux w ws :=
  rfl

theorem sapArrayOfKeysAux_replicate {β : Type*} [DecidableEq β] (w : β) (n : ℕ) :
    sapArrayOfKeysAux w (List.replicate n w) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, sapArrayOfKeysAux, ih]

@[simp]
theorem sapArrayOfKeysAux_length {β : Type*} [DecidableEq β] (prev : β) (ws : List β) :
    (sapArrayOfKeysAux prev ws).length = ws.length := by
  induction ws generalizing prev with
  | nil => rfl
  | cons w ws ih => simp [sapArrayOfKeysAux, ih]

@[simp]
theorem sapArrayOfKeys_length {β : Type*} [DecidableEq β] (ws : List β) :
    (sapArrayOfKeys ws).length = ws.length := by
  cases ws with
  | nil => rfl
  | cons w ws => simp [sapArrayOfKeys]

theorem sapArrayOfKeys_getElem_zero {β : Type*} [DecidableEq β] (ws : List β)
    (h0 : 0 < ws.length) :
    (sapArrayOfKeys ws)[0]'(by simpa using h0) = false := by
  cases ws with
  | nil => simp at h0
  | cons w ws => rfl

private theorem sapArrayOfKeysAux_getElem {β : Type*} [DecidableEq β] (prev : β) (ws : List β)
    (i : ℕ) (hi : i < ws.length) :
    (sapArrayOfKeysAux prev ws)[i]'(by simpa using hi) =
      decide (ws[i] = if i = 0 then prev else ws[i - 1]'(by omega)) := by
  induction ws generalizing prev i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [sapArrayOfKeysAux]
    | succ m =>
      simp only [sapArrayOfKeysAux, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hm : m < ws.length := by simpa using hi
      rw [ih w m hm]
      cases m <;> rfl

theorem sapArrayOfKeys_getElem_succ {β : Type*} [DecidableEq β] (ws : List β)
    (i : ℕ) (hi : i + 1 < ws.length) :
    (sapArrayOfKeys ws)[i + 1]'(by simpa using hi) =
      decide (ws[i + 1] = ws[i]'(by omega)) := by
  cases ws with
  | nil => simp at hi
  | cons w ws =>
    simp only [sapArrayOfKeys, List.getElem_cons_succ]
    have hi' : i < ws.length := by simpa using hi
    rw [sapArrayOfKeysAux_getElem w ws i hi']
    cases i <;> rfl

/-- The SAP-array of a string collection `M` (`Section 3`, `main.tex:335-336`):
`sapArray M [0] = false`, and `sapArray M [i + 1] = true` iff the `(i + 1)`-th sorted suffix
equals the `i`-th sorted suffix up to the terminating dollar. -/
@[expose] def sapArray {k : ℕ} [LinearOrder α] (M : Fin k → List α) : List Bool :=
  sapArrayOfKeys ((sortedSuffixList M).map (rawSuffix M))

theorem sapArray_eq_keys {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    sapArray M = sapArrayOfKeys ((sortedSuffixList M).map (rawSuffix M)) :=
  rfl

theorem sapArray_length {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    (sapArray M).length = totalLen M := by
  simp [sapArray, sortedSuffixList_length]

theorem sapArray_getElem_zero {k : ℕ} [LinearOrder α] (M : Fin k → List α)
    (h0 : 0 < totalLen M) :
    (sapArray M)[0]'(by rw [sapArray_length]; exact h0) = false :=
  sapArrayOfKeys_getElem_zero _ (by simp [sortedSuffixList_length, h0])

theorem sapArray_getElem_succ {k : ℕ} [LinearOrder α] (M : Fin k → List α)
    (i : ℕ) (hi : i + 1 < totalLen M) :
    (sapArray M)[i + 1]'(by rw [sapArray_length]; exact hi) =
      decide (rawSuffix M ((sortedSuffixList M)[i + 1]'(by
          rw [sortedSuffixList_length]; exact hi)) =
        rawSuffix M ((sortedSuffixList M)[i]'(by
          rw [sortedSuffixList_length]; omega))) := by
  have h1 := sapArrayOfKeys_getElem_succ ((sortedSuffixList M).map (rawSuffix M)) i
    (by simp [sortedSuffixList_length, hi])
  simpa [sapArray] using h1

/-- Split a list `xs` according to a SAP bitvector `sap` into maximal contiguous intervals where
`sap` is `true` after the starting position (`Section 3`, `main.tex:338-339`). -/
@[expose] def splitBySapAux {β : Type*} : List β → List Bool → List β → List (List β)
  | [], _, cur => [cur.reverse]
  | x :: xs, [], cur => cur.reverse :: splitBySapAux xs [] [x]
  | x :: xs, b :: bs, cur =>
    if b then splitBySapAux xs bs (x :: cur)
    else cur.reverse :: splitBySapAux xs bs [x]

/-- Partition `xs` into SAP-intervals defined by bitvector `sap` (`Section 3`, `main.tex:338`). -/
@[expose] def splitBySap {β : Type*} : List β → List Bool → List (List β)
  | [], _ => []
  | x :: xs, [] => splitBySapAux xs [] [x]
  | x :: xs, _ :: bs => splitBySapAux xs bs [x]

theorem splitBySapAux_nil {β : Type*} (bs : List Bool) (cur : List β) :
    splitBySapAux [] bs cur = [cur.reverse] :=
  rfl

theorem splitBySapAux_cons_cons {β : Type*} (x : β) (xs : List β) (b : Bool) (bs : List Bool)
    (cur : List β) :
    splitBySapAux (x :: xs) (b :: bs) cur =
      if b then splitBySapAux xs bs (x :: cur) else cur.reverse :: splitBySapAux xs bs [x] :=
  rfl

theorem splitBySap_cons_cons {β : Type*} (x : β) (xs : List β) (b : Bool) (bs : List Bool) :
    splitBySap (x :: xs) (b :: bs) = splitBySapAux xs bs [x] :=
  rfl

private theorem splitBySapAux_flatten {β : Type*} (xs : List β) (bs : List Bool) (cur : List β) :
    (splitBySapAux xs bs cur).flatten = cur.reverse ++ xs := by
  induction xs generalizing bs cur with
  | nil => simp [splitBySapAux]
  | cons x xs ih =>
    cases bs with
    | nil =>
      simp [splitBySapAux, ih]
    | cons b bs =>
      cases b <;> simp [splitBySapAux, ih]

theorem splitBySap_flatten {β : Type*} (xs : List β) (sap : List Bool) :
    (splitBySap xs sap).flatten = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases sap <;> simp [splitBySap, splitBySapAux_flatten]

private theorem splitBySapAux_ne_nil {β : Type*} (xs : List β) (bs : List Bool) (cur : List β)
    (hcur : cur ≠ []) : ∀ I ∈ splitBySapAux xs bs cur, I ≠ [] := by
  induction xs generalizing bs cur with
  | nil =>
    intro I hI
    simp only [splitBySapAux, List.mem_singleton] at hI
    subst hI
    simpa using hcur
  | cons x xs ih =>
    cases bs with
    | nil =>
      intro I hI
      simp only [splitBySapAux, List.mem_cons] at hI
      rcases hI with rfl | hmem
      · simpa using hcur
      · exact ih [] [x] (List.cons_ne_nil x []) I hmem
    | cons b bs =>
      cases b with
      | true =>
        exact ih bs (x :: cur) (List.cons_ne_nil x cur)
      | false =>
        intro I hI
        simp only [splitBySapAux, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hI
        rcases hI with rfl | hmem
        · simpa using hcur
        · exact ih bs [x] (List.cons_ne_nil x []) I hmem

theorem splitBySap_ne_nil {β : Type*} (xs : List β) (sap : List Bool) :
    ∀ I ∈ splitBySap xs sap, I ≠ [] := by
  cases xs with
  | nil => intro I hI; simp [splitBySap] at hI
  | cons x xs =>
    cases sap with
    | nil => exact splitBySapAux_ne_nil xs [] [x] (List.cons_ne_nil x [])
    | cons _ bs => exact splitBySapAux_ne_nil xs bs [x] (List.cons_ne_nil x [])

private theorem splitBySapAux_map {β γ : Type*} (f : β → γ) (xs : List β) (bs : List Bool)
    (cur : List β) :
    splitBySapAux (xs.map f) bs (cur.map f) = (splitBySapAux xs bs cur).map (List.map f) := by
  induction xs generalizing bs cur with
  | nil => simp [splitBySapAux, List.map_reverse]
  | cons x xs ih =>
    cases bs with
    | nil =>
      simp only [List.map_cons, splitBySapAux, List.map_reverse, List.cons.injEq, true_and]
      exact ih [] [x]
    | cons b bs =>
      cases b with
      | true =>
        simpa [splitBySapAux] using ih bs (x :: cur)
      | false =>
        simp only [List.map_cons, splitBySapAux, Bool.false_eq_true, ↓reduceIte, List.map_reverse,
          List.cons.injEq, true_and]
        exact ih bs [x]

theorem splitBySap_map {β γ : Type*} (f : β → γ) (xs : List β) (sap : List Bool) :
    splitBySap (xs.map f) sap = (splitBySap xs sap).map (List.map f) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases sap with
    | nil => simpa [splitBySap] using splitBySapAux_map f xs [] [x]
    | cons _ bs => simpa [splitBySap] using splitBySapAux_map f xs bs [x]

/-- The SAP-intervals of `mdolBWT M` (`Section 3`, `main.tex:338`). -/
@[expose] def sapIntervals {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    List (List (WithBot α)) :=
  splitBySap (mdolBWT M) (sapArray M)

theorem sapIntervals_eq_splitBySap {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    sapIntervals M = splitBySap (mdolBWT M) (sapArray M) :=
  rfl

/-- The SAP-intervals of suffix positions (grouped by equal dollar-stripped suffix). -/
@[expose] def sapPosGroups {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    List (List (SuffixPos M)) :=
  splitBySap (sortedSuffixList M) (sapArray M)

theorem sapPosGroups_eq_splitBySap {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    sapPosGroups M = splitBySap (sortedSuffixList M) (sapArray M) :=
  rfl

theorem sapIntervals_eq_map_sapPosGroups {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    sapIntervals M = (sapPosGroups M).map (List.map (mdolChar M)) :=
  splitBySap_map (mdolChar M) (sortedSuffixList M) (sapArray M)

theorem sapIntervals_flatten {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    (sapIntervals M).flatten = mdolBWT M :=
  splitBySap_flatten (mdolBWT M) (sapArray M)

theorem sapIntervals_ne_nil {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    ∀ I ∈ sapIntervals M, I ≠ [] :=
  splitBySap_ne_nil (mdolBWT M) (sapArray M)

/-- A SAP-interval is *interesting* iff it contains at least two distinct characters
(`Section 3`, `main.tex:343-346, 352`). -/
def IsInterestingInterval {β : Type*} [DecidableEq β] (I : List β) : Prop :=
  2 ≤ I.toFinset.card

instance {β : Type*} [DecidableEq β] : DecidablePred (IsInterestingInterval (β := β)) :=
  fun I ↦ inferInstanceAs (Decidable (2 ≤ I.toFinset.card))

theorem isInterestingInterval_iff {β : Type*} [DecidableEq β] (I : List β) :
    IsInterestingInterval I ↔ 2 ≤ I.toFinset.card :=
  Iff.rfl

/-- Convert a single SAP-interval `I` to its reduced SAP bits: all `false` if monochromatic,
else `false` followed by `I.length - 1` copies of `true` (`Section 3`, `main.tex:348-349`). -/
@[expose] def reducedSapBitsOfInterval {β : Type*} [DecidableEq β] (I : List β) : List Bool :=
  if I.toFinset.card ≤ 1 then
    List.replicate I.length false
  else
    match I with
    | [] => []
    | _ :: tl => false :: List.replicate tl.length true

theorem reducedSapBitsOfInterval_length {β : Type*} [DecidableEq β] (I : List β) :
    (reducedSapBitsOfInterval I).length = I.length := by
  unfold reducedSapBitsOfInterval
  split_ifs
  · simp
  · cases I <;> simp

theorem reducedSapBitsOfInterval_eq_of_perm {β : Type*} [DecidableEq β] {I J : List β}
    (hperm : I.Perm J) : reducedSapBitsOfInterval I = reducedSapBitsOfInterval J := by
  have hfin : I.toFinset = J.toFinset := by
    ext x
    simp [hperm.mem_iff]
  have hlen : I.length = J.length := hperm.length_eq
  unfold reducedSapBitsOfInterval
  rw [hfin, hlen]
  split_ifs
  · rfl
  · cases I <;> cases J <;> simp_all

/-- The reduced SAP-array `SAP_red` obtained from `SAP` by setting `SAP_red[i] = false` for
`b < i ≤ e` on every monochromatic SAP-interval `BWT[b..e]` (`Section 3`, `main.tex:348-349`). -/
@[expose] def reducedSapArray {k : ℕ} [LinearOrder α] (M : Fin k → List α) : List Bool :=
  (sapIntervals M).flatMap reducedSapBitsOfInterval

theorem reducedSapArray_eq_flatMap {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    reducedSapArray M = (sapIntervals M).flatMap reducedSapBitsOfInterval :=
  rfl

theorem reducedSapArray_length {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    (reducedSapArray M).length = totalLen M := by
  unfold reducedSapArray
  rw [List.length_flatMap]
  have hmap : (sapIntervals M).map (fun I ↦ (reducedSapBitsOfInterval I).length) =
      (sapIntervals M).map List.length :=
    List.map_congr_left fun I _ ↦ reducedSapBitsOfInterval_length I
  rw [hmap, ← List.length_flatten, sapIntervals_flatten, mdolBWT_length]

/-- The intervals obtained by splitting `mdolBWT M` according to `reducedSapArray M`. -/
@[expose] def reducedSapIntervals {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    List (List (WithBot α)) :=
  splitBySap (mdolBWT M) (reducedSapArray M)

theorem reducedSapIntervals_flatten {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    (reducedSapIntervals M).flatten = mdolBWT M :=
  splitBySap_flatten (mdolBWT M) (reducedSapArray M)

private theorem splitBySapAux_append_false {β : Type*}
    (xs ys : List β) (bs₁ bs₂ : List Bool) (cur : List β)
    (hlen : xs.length = bs₁.length) :
    splitBySapAux (xs ++ ys) (bs₁ ++ false :: bs₂) cur =
      splitBySapAux xs bs₁ cur ++
        match ys with
        | [] => []
        | y :: ys' => splitBySapAux ys' bs₂ [y] := by
  induction xs generalizing bs₁ cur with
  | nil =>
    cases bs₁ with
    | nil =>
      cases ys with
      | nil => simp [splitBySapAux]
      | cons y ys' => simp [splitBySapAux]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs₁ with
    | nil => simp at hlen
    | cons b bs₁ =>
      have hlen' : xs.length = bs₁.length := by simpa using hlen
      cases b with
      | true =>
        simpa [splitBySapAux] using ih bs₁ (x :: cur) hlen'
      | false =>
        simp [splitBySapAux, ih bs₁ [x] hlen']

private theorem splitBySapAux_replicate_true {β : Type*} (xs : List β) (cur : List β) :
    splitBySapAux xs (List.replicate xs.length true) cur = [(xs.reverse ++ cur).reverse] := by
  induction xs generalizing cur with
  | nil => simp [splitBySapAux]
  | cons x xs ih =>
    simp [splitBySapAux, List.replicate_succ, ih]

private theorem splitBySapAux_replicate_false {β : Type*} (xs : List β) (cur : List β) :
    splitBySapAux xs (List.replicate xs.length false) cur =
      cur.reverse :: xs.map (fun x ↦ [x]) := by
  induction xs generalizing cur with
  | nil => simp [splitBySapAux]
  | cons x xs ih =>
    simp [splitBySapAux, List.replicate_succ, ih]

private theorem splitBySap_flatMap_reducedSapBits {β : Type*} [DecidableEq β]
    (Gs : List (List β)) (hne : ∀ I ∈ Gs, I ≠ []) :
    splitBySap Gs.flatten (Gs.flatMap reducedSapBitsOfInterval) =
      Gs.flatMap (fun I ↦ if I.toFinset.card ≤ 1 then I.map (fun c ↦ [c]) else [I]) := by
  induction Gs with
  | nil => rfl
  | cons I Gs ih =>
    have hI : I ≠ [] := hne I List.mem_cons_self
    have hGs : ∀ J ∈ Gs, J ≠ [] := fun J hJ ↦ hne J (List.mem_cons_of_mem I hJ)
    cases I with
    | nil => exact absurd rfl hI
    | cons x tl =>
      simp only [List.flatten_cons, List.flatMap_cons]
      have hbits_head : ∃ rest : List Bool,
          reducedSapBitsOfInterval (x :: tl) = false :: rest ∧ rest.length = tl.length ∧
          (if (x :: tl).toFinset.card ≤ 1 then rest = List.replicate tl.length false
            else rest = List.replicate tl.length true) := by
        unfold reducedSapBitsOfInterval
        split_ifs with hc
        · exact ⟨List.replicate tl.length false, by simp [List.replicate_succ], by simp, rfl⟩
        · exact ⟨List.replicate tl.length true, rfl, by simp, rfl⟩
      rcases hbits_head with ⟨rest, hbits, hrest_len, hrest_eq⟩
      rw [hbits, List.cons_append, List.cons_append, splitBySap]
      cases Gs with
      | nil =>
        simp only [List.flatten_nil, List.append_nil, List.flatMap_nil]
        split_ifs at hrest_eq ⊢
        · rw [hrest_eq, splitBySapAux_replicate_false]
          simp
        · rw [hrest_eq, splitBySapAux_replicate_true]
          simp
      | cons J Gs' =>
        have hJ : J ≠ [] := hGs J List.mem_cons_self
        cases J with
        | nil => exact absurd rfl hJ
        | cons y tl' =>
          have hJbits : ∃ rJ : List Bool, reducedSapBitsOfInterval (y :: tl') = false :: rJ := by
            unfold reducedSapBitsOfInterval
            split_ifs
            · exact ⟨List.replicate tl'.length false, by simp [List.replicate_succ]⟩
            · exact ⟨List.replicate tl'.length true, rfl⟩
          rcases hJbits with ⟨rJ, hrJ⟩
          have htail :
              splitBySap ((y :: tl') ++ Gs'.flatten)
                (reducedSapBitsOfInterval (y :: tl') ++ Gs'.flatMap reducedSapBitsOfInterval) =
              splitBySapAux (tl' ++ Gs'.flatten)
                (rJ ++ Gs'.flatMap reducedSapBitsOfInterval) [y] := by
            rw [hrJ, List.cons_append, List.cons_append, splitBySap]
          rw [List.flatten_cons, List.flatMap_cons, hrJ, List.cons_append, List.cons_append]
          rw [splitBySapAux_append_false tl (y :: (tl' ++ Gs'.flatten)) rest
            (rJ ++ Gs'.flatMap reducedSapBitsOfInterval) [x] hrest_len.symm]
          have hrec := ih hGs
          rw [List.flatten_cons, List.flatMap_cons] at hrec
          dsimp only
          rw [← htail, hrec]
          split_ifs at hrest_eq ⊢
          · rw [hrest_eq, splitBySapAux_replicate_false]
            simp
          · rw [hrest_eq, splitBySapAux_replicate_true]
            simp

/-- Splitting `mdolBWT M` by `reducedSapArray M` keeps every interesting SAP-interval intact and
splits every monochromatic SAP-interval into singletons (`Section 3`, `main.tex:348-351`). -/
theorem reducedSapIntervals_eq_flatMap {k : ℕ} [LinearOrder α] (M : Fin k → List α) :
    reducedSapIntervals M =
      (sapIntervals M).flatMap (fun I ↦
        if I.toFinset.card ≤ 1 then I.map (fun c ↦ [c]) else [I]) := by
  unfold reducedSapIntervals reducedSapArray
  conv_lhs => rw [← sapIntervals_flatten M]
  exact splitBySap_flatMap_reducedSapBits (sapIntervals M) (sapIntervals_ne_nil M)

end SAPArray

end Papers.arxiv_2212_01156
