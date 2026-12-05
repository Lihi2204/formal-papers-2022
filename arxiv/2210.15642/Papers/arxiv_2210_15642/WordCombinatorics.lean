module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Word combinatorics for subword-ordering definability

This module develops the word-combinatorial tools used throughout the formalization of
Baumann–Ganardi–Thinniyam–Zetzsche: subalphabets `B*`, projection morphisms `π_B`, word powers
`w^n`, primitive words and Berstel's commutation criterion, binary projection injectivity
(`lem:binaryprojections`), unique reconstruction of words of length `≥ 3` from strict subwords
(`lem:uniquely-defining-subwords`, Karandikar–Schnoebelen 2015), and sublist normal forms for
unary and two-letter block languages.

## Main definitions

* `Papers.arxiv_2210_15642.Subalphabet`: the set `B*` of words using only letters in `B`.
* `Papers.arxiv_2210_15642.proj`: the projection morphism `π_B : A* → A*`.
* `Papers.arxiv_2210_15642.wordPow`: repeated concatenation `w^n`.
* `Papers.arxiv_2210_15642.IsPrimitive`: primitive words `p ∈ A+`.

## Main results

* `commute_iff_exists_wordPow` and `commute_primitive_iff`: Berstel's commutation criterion.
* `isPrimitive_of_count_eq_one` and `isPrimitive_hash_pair`: primitivity criteria.
* `eq_of_binary_proj` (`lem:binaryprojections`): words are determined by binary projections.
* `eq_iff_strict_subwords_eq` (`lem:uniquely-defining-subwords`): words of length `≥ 3` are
  determined by their strict subwords.
-/

public section

namespace Papers.arxiv_2210_15642

section WordCombinatorics

variable {A : Type*}

/-- The set `B*` of words whose letters all belong to `B ⊆ A`. -/
def Subalphabet (B : Set A) : Set (List A) :=
  { w | ∀ c ∈ w, c ∈ B }

theorem mem_subalphabet_iff {B : Set A} {w : List A} :
    w ∈ Subalphabet B ↔ ∀ c ∈ w, c ∈ B := Iff.rfl

theorem nil_mem_subalphabet (B : Set A) : ([] : List A) ∈ Subalphabet B := by
  simp [Subalphabet]

theorem append_mem_subalphabet {B : Set A} {u v : List A} :
    u ++ v ∈ Subalphabet B ↔ u ∈ Subalphabet B ∧ v ∈ Subalphabet B := by
  simp [Subalphabet, or_imp, forall_and]

theorem sublist_mem_subalphabet {B : Set A} {u v : List A}
    (h : u.Sublist v) (hv : v ∈ Subalphabet B) : u ∈ Subalphabet B :=
  fun c hc => hv c (h.subset hc)

theorem mem_subalphabet_iff_not_sublist {B : Set A} {w : List A} :
    w ∈ Subalphabet B ↔ ∀ c : A, c ∉ B → ¬ ([c].Sublist w) := by
  simp only [Subalphabet, Set.mem_ofPred_eq, List.singleton_sublist]
  exact ⟨fun h c hc hcw => hc (h c hcw), fun h c hcw => by_contra fun hc => h c hc hcw⟩

theorem reverse_mem_subalphabet {B : Set A} {w : List A} :
    w.reverse ∈ Subalphabet B ↔ w ∈ Subalphabet B := by
  simp [Subalphabet]

theorem singleton_mem_subalphabet {B : Set A} {c : A} :
    [c] ∈ Subalphabet B ↔ c ∈ B := by
  simp [Subalphabet]

theorem cons_mem_subalphabet {B : Set A} {c : A} {w : List A} :
    c :: w ∈ Subalphabet B ↔ c ∈ B ∧ w ∈ Subalphabet B := by
  simp [Subalphabet]

theorem Subalphabet.mono {B C : Set A} (hBC : B ⊆ C) {w : List A} (hw : w ∈ Subalphabet B) :
    w ∈ Subalphabet C :=
  fun c hc => hBC (hw c hc)

/-- Projection morphism `π_B : A* → A*` retaining only letters in `B`. -/
def proj (B : Set A) [DecidablePred (· ∈ B)] (w : List A) : List A :=
  w.filter (fun c => decide (c ∈ B))

@[simp]
theorem proj_nil (B : Set A) [DecidablePred (· ∈ B)] : proj B [] = [] := by
  simp [proj]

@[simp]
theorem proj_append (B : Set A) [DecidablePred (· ∈ B)] (u v : List A) :
    proj B (u ++ v) = proj B u ++ proj B v := by
  simp [proj, List.filter_append]

theorem proj_singleton_of_mem {B : Set A} [DecidablePred (· ∈ B)] {c : A} (hc : c ∈ B) :
    proj B [c] = [c] := by
  simp [proj, hc]

theorem proj_singleton_of_not_mem {B : Set A} [DecidablePred (· ∈ B)] {c : A} (hc : c ∉ B) :
    proj B [c] = [] := by
  simp [proj, hc]

theorem proj_sublist (B : Set A) [DecidablePred (· ∈ B)] (w : List A) :
    (proj B w).Sublist w := by
  exact List.filter_sublist

theorem proj_mem_subalphabet (B : Set A) [DecidablePred (· ∈ B)] (w : List A) :
    proj B w ∈ Subalphabet B := by
  intro c hc
  rw [proj, List.mem_filter] at hc
  exact of_decide_eq_true hc.2

theorem proj_eq_self_of_mem_subalphabet {B : Set A} [DecidablePred (· ∈ B)] {w : List A}
    (hw : w ∈ Subalphabet B) : proj B w = w := by
  rw [proj, List.filter_eq_self]
  intro c hc
  exact decide_eq_true (hw c hc)

theorem count_proj_of_mem [DecidableEq A] {B : Set A} [DecidablePred (· ∈ B)]
    {c : A} (hc : c ∈ B) (w : List A) :
    (proj B w).count c = w.count c := by
  induction w with
  | nil => simp [proj]
  | cons a t ih =>
    simp only [proj, List.filter_cons]
    by_cases ha : a ∈ B
    · simp only [decide_eq_true ha, ↓reduceIte, List.count_cons]
      rw [← proj, ih]
    · have hne : (a == c) = false := beq_false_of_ne (fun h => ha (h ▸ hc))
      simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, List.count_cons, hne,
        Nat.add_zero]
      exact ih

theorem count_proj_of_not_mem [DecidableEq A] {B : Set A} [DecidablePred (· ∈ B)]
    {c : A} (hc : c ∉ B) (w : List A) :
    (proj B w).count c = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  exact hc (proj_mem_subalphabet B w c hmem)

theorem sublist_filter_of_sublist_of_subalphabet {B : Set A} [DecidablePred (· ∈ B)]
    {u v : List A} (hsub : u.Sublist v) (hu : u ∈ Subalphabet B) :
    u.Sublist (proj B v) := by
  have h1 : (proj B u).Sublist (proj B v) := hsub.filter (fun c => decide (c ∈ B))
  rwa [proj_eq_self_of_mem_subalphabet hu] at h1

/-- Characterization of projection via subword ordering and letter counts (Section 3, line 352). -/
theorem eq_proj_iff [DecidableEq A] (B : Set A) [DecidablePred (· ∈ B)] (u v : List A) :
    v = proj B u ↔
      v.Sublist u ∧ (∀ b ∈ B, v.count b = u.count b) ∧ v ∈ Subalphabet B := by
  constructor
  · rintro rfl
    exact ⟨proj_sublist B u, fun b hb => count_proj_of_mem hb u, proj_mem_subalphabet B u⟩
  · rintro ⟨hsub, hcnt, hmem⟩
    have h1 : v.Sublist (proj B u) := sublist_filter_of_sublist_of_subalphabet hsub hmem
    have hlen : v.length = (proj B u).length := by
      have hsum : ∀ w : List A,
          ∀ (l : List A), (∀ c ∈ w, c ∈ l) → l.Nodup → w.length = (l.map w.count).sum := by
        intro w l hl hnd
        induction l generalizing w with
        | nil =>
          cases w with
          | nil => rfl
          | cons a _ => exact absurd (hl a (by simp)) (by simp)
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          let f : A → Bool := fun x => decide (x ≠ a)
          have hpart : w.length = w.count a + (w.filter f).length := by
            clear ih hl hnd t
            induction w with
            | nil => simp
            | cons x xs ihx =>
              by_cases hxa : x = a
              · subst hxa
                have hf : f x = false := by simp [f]
                simp only [List.length_cons, List.count_cons_self, List.filter_cons, hf,
                  Bool.false_eq_true, ↓reduceIte]
                omega
              · have hne : (x == a) = false := beq_false_of_ne hxa
                have hf : f x = true := by simp [f, hxa]
                simp only [List.length_cons, List.count_cons, hne, Bool.false_eq_true,
                  ↓reduceIte, Nat.add_zero, List.filter_cons, hf]
                omega
          rw [hpart, List.map_cons, List.sum_cons]
          congr 1
          have hsub' : ∀ c ∈ w.filter f, c ∈ t := by
            intro c hc
            rw [List.mem_filter] at hc
            have := hl c hc.1
            rcases List.mem_cons.mp this with rfl | hct
            · simp [f] at hc
            · exact hct
          rw [ih (w.filter f) hsub' hnd.2]
          congr 1
          refine List.map_congr_left fun c hc => ?_
          have hca : (a == c) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hc))
          clear ih hpart hsub' hnd hl
          induction w with
          | nil => simp
          | cons x xs ihx =>
            by_cases hxa : x = a
            · subst hxa
              simp only [f, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                Bool.false_eq_true, ↓reduceIte, List.count_cons, hca, Nat.add_zero]
              exact ihx
            · simp only [f, List.filter_cons, ne_eq, hxa, not_false_eq_true, decide_true,
                ↓reduceIte, List.count_cons, ihx]
      let l := (proj B u).dedup
      have hv_in : ∀ c ∈ v, c ∈ l := fun c hc => List.mem_dedup.mpr (h1.subset hc)
      have hp_in : ∀ c ∈ proj B u, c ∈ l := fun c hc => List.mem_dedup.mpr hc
      rw [hsum v l hv_in (List.nodup_dedup _), hsum (proj B u) l hp_in (List.nodup_dedup _)]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have hcB : c ∈ B := proj_mem_subalphabet B u c (List.mem_dedup.mp hc)
      rw [hcnt c hcB, count_proj_of_mem hcB u]
    exact h1.eq_of_length hlen

theorem length_eq_count_add_count_pair [DecidableEq A] {a b : A} (hab : a ≠ b)
    {w : List A} (hw : w ∈ Subalphabet ({a, b} : Set A)) :
    w.length = w.count a + w.count b := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hxs : xs ∈ Subalphabet ({a, b} : Set A) := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    have ih' := ih hxs
    rcases hw x List.mem_cons_self with hxa | hxb
    · subst x
      simp [hab]; omega
    · subst x
      simp [Ne.symm hab]; omega

/-- Repeated concatenation `w^n`. -/
def wordPow (w : List A) (n : ℕ) : List A :=
  (List.replicate n w).flatten

@[simp]
theorem wordPow_zero (w : List A) : wordPow w 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_one (w : List A) : wordPow w 1 = w := by
  simp [wordPow]

theorem wordPow_succ (w : List A) (n : ℕ) : wordPow w (n + 1) = w ++ wordPow w n := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_succ' (w : List A) (n : ℕ) : wordPow w (n + 1) = wordPow w n ++ w := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih =>
    calc wordPow w (n + 2) = w ++ wordPow w (n + 1) := wordPow_succ w (n + 1)
      _ = w ++ (wordPow w n ++ w) := by rw [ih]
      _ = (w ++ wordPow w n) ++ w := (List.append_assoc _ _ _).symm
      _ = wordPow w (n + 1) ++ w := by rw [← wordPow_succ]

theorem wordPow_add (w : List A) (m n : ℕ) : wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

@[simp]
theorem wordPow_length (w : List A) (n : ℕ) : (wordPow w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [wordPow_succ, ih, Nat.succ_mul]; omega

theorem count_wordPow [DecidableEq A] (w : List A) (n : ℕ) (a : A) :
    (wordPow w n).count a = n * w.count a := by
  induction n with
  | zero => simp
  | succ n ih => simp [wordPow_succ, List.count_append, ih, Nat.succ_mul]; omega

theorem wordPow_sublist_of_sublist {u v : List A} (h : u.Sublist v) (n : ℕ) :
    (wordPow u n).Sublist (wordPow v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPow_succ, wordPow_succ]
    exact h.append ih

theorem wordPow_mem_subalphabet {B : Set A} {w : List A} (hw : w ∈ Subalphabet B) (n : ℕ) :
    wordPow w n ∈ Subalphabet B := by
  induction n with
  | zero => exact nil_mem_subalphabet B
  | succ n ih => rw [wordPow_succ]; exact append_mem_subalphabet.mpr ⟨hw, ih⟩

theorem mem_kstar_singleton_iff (w u : List A) :
    u ∈ KStar.kstar ({w} : Language A) ↔ ∃ n, u = wordPow w n := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    have hEq : L = List.replicate L.length w :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => Set.mem_singleton_iff.mp (hL x hx)⟩
    rw [wordPow, ← hEq]
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n w, rfl, fun x hx => (List.mem_replicate.mp hx).2⟩

/-- A word `p` is primitive if it is nonempty and cannot be written as `r^n` for any shorter
word `r`. -/
def IsPrimitive (p : List A) : Prop :=
  p ≠ [] ∧ ∀ r : List A, r.length < p.length → ∀ n : ℕ, p ≠ wordPow r n

/-- Classical commutation criterion in the free monoid (Berstel 1979):
`u ++ v = v ++ u` iff `u` and `v` are both powers of a common word `r`. -/
theorem commute_iff_exists_wordPow (u₀ v₀ : List A) :
    u₀ ++ v₀ = v₀ ++ u₀ ↔ ∃ r : List A, (∃ m, u₀ = wordPow r m) ∧ (∃ n, v₀ = wordPow r n) := by
  constructor
  · intro h
    suffices ∀ N, ∀ u v : List A, u.length + v.length = N → u ++ v = v ++ u →
        ∃ r : List A, (∃ m, u = wordPow r m) ∧ (∃ n, v = wordPow r n) from
      this (u₀.length + v₀.length) u₀ v₀ rfl h
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u v hlen hcomm
      cases u with
      | nil => exact ⟨v, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
      | cons a u' =>
        cases v with
        | nil => exact ⟨a :: u', ⟨1, by simp⟩, ⟨0, by simp⟩⟩
        | cons b v' =>
          have hu_pos : 0 < (a :: u').length := by simp
          have hv_pos : 0 < (b :: v').length := by simp
          by_cases huv : (a :: u').length ≤ (b :: v').length
          · obtain ⟨w, hw⟩ : ∃ w, b :: v' = (a :: u') ++ w := by
              have htake : (a :: u') = (b :: v').take (a :: u').length := by
                have h1 := congrArg (List.take (a :: u').length) hcomm
                rwa [List.take_left, List.take_append_of_le_length huv] at h1
              refine ⟨(b :: v').drop (a :: u').length, ?_⟩
              calc b :: v' = (b :: v').take (a :: u').length ++ (b :: v').drop (a :: u').length :=
                    (List.take_append_drop _ _).symm
                _ = (a :: u') ++ (b :: v').drop (a :: u').length := by rw [← htake]
            have hcomm' : (a :: u') ++ w = w ++ (a :: u') := by
              apply List.append_cancel_left (as := a :: u')
              calc (a :: u') ++ ((a :: u') ++ w) = (a :: u') ++ (b :: v') := by rw [hw]
                _ = (b :: v') ++ (a :: u') := hcomm
                _ = ((a :: u') ++ w) ++ (a :: u') := by rw [hw]
                _ = (a :: u') ++ (w ++ (a :: u')) := List.append_assoc _ _ _
            have hlt : (a :: u').length + w.length < N := by
              have : (b :: v').length = (a :: u').length + w.length := by
                rw [hw, List.length_append]
              omega
            obtain ⟨r, ⟨m, hm⟩, ⟨k, hk⟩⟩ := ih _ hlt (a :: u') w rfl hcomm'
            exact ⟨r, ⟨m, hm⟩, ⟨m + k, by rw [hw, hm, hk, wordPow_add]⟩⟩
          · have hvu : (b :: v').length ≤ (a :: u').length := by omega
            obtain ⟨w, hw⟩ : ∃ w, a :: u' = (b :: v') ++ w := by
              have htake : (b :: v') = (a :: u').take (b :: v').length := by
                have h1 := congrArg (List.take (b :: v').length) hcomm.symm
                rwa [List.take_left, List.take_append_of_le_length hvu] at h1
              refine ⟨(a :: u').drop (b :: v').length, ?_⟩
              calc a :: u' = (a :: u').take (b :: v').length ++ (a :: u').drop (b :: v').length :=
                    (List.take_append_drop _ _).symm
                _ = (b :: v') ++ (a :: u').drop (b :: v').length := by rw [← htake]
            have hcomm' : w ++ (b :: v') = (b :: v') ++ w := by
              apply List.append_cancel_left (as := b :: v')
              calc (b :: v') ++ (w ++ (b :: v')) = ((b :: v') ++ w) ++ (b :: v') :=
                    (List.append_assoc _ _ _).symm
                _ = (a :: u') ++ (b :: v') := by rw [hw]
                _ = (b :: v') ++ (a :: u') := hcomm
                _ = (b :: v') ++ ((b :: v') ++ w) := by rw [hw]
            have hlt : w.length + (b :: v').length < N := by
              have : (a :: u').length = (b :: v').length + w.length := by
                rw [hw, List.length_append]
              omega
            obtain ⟨r, ⟨k, hk⟩, ⟨n, hn⟩⟩ := ih _ hlt w (b :: v') rfl hcomm'
            exact ⟨r, ⟨n + k, by rw [hw, hn, hk, wordPow_add]⟩, ⟨n, hn⟩⟩
  · rintro ⟨r, ⟨m, rfl⟩, ⟨n, rfl⟩⟩
    rw [← wordPow_add, ← wordPow_add, Nat.add_comm]

/-- For a primitive word `p`, `u ++ p = p ++ u` iff `u ∈ p*`. -/
theorem commute_primitive_iff {p : List A} (hp : IsPrimitive p) (u : List A) :
    u ++ p = p ++ u ↔ ∃ m, u = wordPow p m := by
  rw [commute_iff_exists_wordPow]
  constructor
  · rintro ⟨r, ⟨m, rfl⟩, ⟨n, hpn⟩⟩
    have hn : n ≠ 0 := by
      intro h0; subst h0; exact hp.1 (by simpa using hpn)
    have hrlen : r.length ≤ p.length := by
      have := congrArg List.length hpn
      rw [wordPow_length] at this
      have : 1 * r.length ≤ n * r.length := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
      omega
    rcases eq_or_lt_of_le hrlen with heq | hlt
    · have hn1 : n = 1 := by
        have hlen := congrArg List.length hpn
        rw [wordPow_length, heq] at hlen
        have hppos : 0 < p.length := List.length_pos_of_ne_nil hp.1
        exact Nat.eq_of_mul_eq_mul_right hppos (by simpa using hlen.symm)
      subst hn1
      simp only [wordPow_one] at hpn
      exact ⟨m, by rw [hpn]⟩
    · exact absurd hpn (hp.2 r hlt n)
  · rintro ⟨m, rfl⟩
    exact ⟨p, ⟨m, rfl⟩, ⟨1, by simp⟩⟩

/-- Any word containing some letter exactly once is primitive. -/
theorem isPrimitive_of_count_eq_one [DecidableEq A] {w : List A} {c : A}
    (hc : w.count c = 1) : IsPrimitive w := by
  refine ⟨?_, ?_⟩
  · intro h0; subst h0; simp at hc
  · intro r hlt n hwn
    have hcnt := congrArg (List.count c) hwn
    rw [hc, count_wordPow] at hcnt
    have hn1 : n = 1 := by
      rcases n with _ | _ | n
      · simp at hcnt
      · rfl
      · have hpos : 0 < r.count c := by
          by_contra h0
          have : r.count c = 0 := by omega
          rw [this, Nat.mul_zero] at hcnt
          omega
        have h2 : 2 * r.count c ≤ (n + 2) * r.count c := Nat.mul_le_mul_right _ (by omega)
        rw [← hcnt] at h2
        omega
    subst hn1
    simp only [wordPow_one] at hwn
    rw [hwn] at hlt
    omega

/-- If `p ≠ q` and `sep` does not occur in `p` or `q`, then `p ++ [sep] ++ q ++ [sep]` is
primitive. -/
theorem isPrimitive_hash_pair {p q : List A} {sep : A}
    (hp : sep ∉ p) (hq : sep ∉ q) (hpq : p ≠ q) :
    IsPrimitive (p ++ [sep] ++ q ++ [sep]) := by
  classical
  refine ⟨by simp, ?_⟩
  intro r hlt n hwn
  have hcnt_w : (p ++ [sep] ++ q ++ [sep]).count sep = 2 := by
    simp [List.count_append, List.count_eq_zero.mpr hp, List.count_eq_zero.mpr hq]
  have hcnt := congrArg (List.count sep) hwn
  rw [hcnt_w, count_wordPow] at hcnt
  rcases n with _ | _ | _ | n
  · simp only [Nat.zero_mul] at hcnt; omega
  · simp only [Nat.zero_add, wordPow_one] at hwn
    rw [hwn] at hlt
    omega
  · have hrc : r.count sep = 1 := by omega
    have hr_sep : sep ∈ r := List.count_pos_iff.mp (by omega)
    have hrr : p ++ [sep] ++ q ++ [sep] = r ++ r := by
      simpa [wordPow, List.replicate_succ] using hwn
    rcases r.eq_nil_or_concat with rfl | ⟨r', last, hr_eq⟩
    · simp at hr_sep
    · rw [List.concat_eq_append] at hr_eq
      have hlast : last = sep := by
        rw [hr_eq] at hrr
        have hrev := congrArg List.reverse hrr
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.cons.injEq] at hrev
        exact hrev.1.symm
      subst last
      have hr'_no_sep : sep ∉ r' := by
        intro hmem
        have : (r' ++ [sep]).count sep ≥ 2 := by
          rw [List.count_append]
          have := List.count_pos_iff.mpr hmem
          simp; omega
        rw [← hr_eq] at this
        omega
      have htake : ∀ u v : List A, sep ∉ u → sep ∉ v →
          ∀ s t : List A, u ++ [sep] ++ s = v ++ [sep] ++ t → u = v := by
        intro u v hu hv s t heq
        induction u generalizing v with
        | nil =>
          cases v with
          | nil => rfl
          | cons b bs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact absurd (heq.1 ▸ List.mem_cons_self) hv
        | cons a as iha =>
          cases v with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact absurd (heq.1.symm ▸ List.mem_cons_self) hu
          | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨hab, htl⟩
            subst hab
            congr 1
            exact iha bs (fun h => hu (List.mem_cons_of_mem _ h))
              (fun h => hv (List.mem_cons_of_mem _ h)) htl
      have hpr' : p = r' := htake p r' hp hr'_no_sep (q ++ [sep]) (r' ++ [sep]) (by
        simpa [hr_eq, List.append_assoc] using hrr)
      have hrest : q ++ [sep] = r' ++ [sep] := by
        have : p ++ ([sep] ++ (q ++ [sep])) = r' ++ ([sep] ++ (r' ++ [sep])) := by
          simpa [hr_eq, List.append_assoc] using hrr
        rw [hpr'] at this
        simpa [List.cons_append] using List.append_cancel_left this
      exact hpq (hpr'.trans (List.append_cancel_right hrest).symm)
  · have hpos : 0 < r.count sep := by
      by_contra h0
      have : r.count sep = 0 := by omega
      rw [this, Nat.mul_zero] at hcnt
      omega
    have h3 : 3 * r.count sep ≤ (n + 3) * r.count sep := Nat.mul_le_mul_right _ (by omega)
    rw [← hcnt] at h3
    omega

/-- **Lemma `lem:binaryprojections`** (Section 3, Step VI): If `|A| ≥ 2` and two words `u, v ∈ A*`
have the same projection onto every binary subalphabet `{a, b} ⊆ A`, then `u = v`. -/
theorem eq_of_binary_proj [DecidableEq A] [Fintype A] (hcard : 2 ≤ Fintype.card A)
    {u v : List A}
    (hproj : ∀ a b : A, a ≠ b → proj ({a, b} : Set A) u = proj ({a, b} : Set A) v) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      obtain ⟨a, hab⟩ : ∃ a : A, a ≠ b := by
        have hlt : 1 < Fintype.card A := by omega
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hlt
        by_cases hxb : x = b
        · exact ⟨y, fun h => hxy (hxb.trans h.symm)⟩
        · exact ⟨x, hxb⟩
      have h := hproj a b hab
      simp [proj] at h
  | cons a as ih =>
    cases v with
    | nil =>
      obtain ⟨b, hba⟩ : ∃ b : A, b ≠ a := by
        have hlt : 1 < Fintype.card A := by omega
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hlt
        by_cases hxa : x = a
        · exact ⟨y, fun h => hxy (hxa.trans h.symm)⟩
        · exact ⟨x, hxa⟩
      have h := hproj b a hba
      simp [proj] at h
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        congr 1
        refine ih fun x y hxy => ?_
        have h := hproj x y hxy
        simp only [proj, List.filter_cons] at h
        by_cases ha : a ∈ ({x, y} : Set A)
        · simp only [decide_eq_true ha, ↓reduceIte, List.cons.injEq, true_and] at h
          exact h
        · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte] at h
          exact h
      · have h := hproj a b hab
        have ha_mem : a ∈ ({a, b} : Set A) := Or.inl rfl
        have hb_mem : b ∈ ({a, b} : Set A) := Or.inr rfl
        simp only [proj, List.filter_cons, decide_eq_true ha_mem, decide_eq_true hb_mem,
          ↓reduceIte, List.cons.injEq] at h
        exact absurd h.1 hab

/-! ### Lemma `lem:uniquely-defining-subwords` (Karandikar–Schnoebelen 2015) -/

theorem replicate_sublist_iff [DecidableEq A] (a : A) (n : ℕ) (w : List A) :
    (List.replicate n a).Sublist w ↔ n ≤ w.count a := by
  induction w generalizing n with
  | nil =>
    cases n with
    | zero => simp
    | succ n => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ, List.count_cons]
      by_cases hxa : x = a
      · subst hxa
        simp only [List.cons_sublist_cons, ih, beq_self_eq_true, ↓reduceIte]
        omega
      · simp only [beq_iff_eq, hxa, ↓reduceIte, Nat.add_zero]
        constructor
        · intro h
          cases h with
          | cons _ h' => exact (ih (n + 1)).mp (by rwa [List.replicate_succ])
          | cons_cons _ => exact absurd rfl hxa
        · intro h
          exact List.Sublist.cons x ((ih (n + 1)).mpr h |> fun h' => by rwa [← List.replicate_succ])

private theorem strict_subwords_eq_length {u v : List A}
    (hu : 1 ≤ u.length) (hv : 1 ≤ v.length)
    (h : ∀ w : List A, (w.Sublist u ∧ w ≠ u) ↔ (w.Sublist v ∧ w ≠ v)) :
    u.length = v.length := by
  have hle : ∀ u v : List A, 1 ≤ u.length →
      (∀ w : List A, (w.Sublist u ∧ w ≠ u) → (w.Sublist v ∧ w ≠ v)) → u.length ≤ v.length := by
    intro u v hu hsub
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hu)
    have h1 : as.Sublist (a :: as) ∧ as ≠ a :: as :=
      ⟨List.sublist_cons_self a as, fun heq => by have := congrArg List.length heq; simp at this⟩
    obtain ⟨h2, hne⟩ := hsub as h1
    have hlt : as.length < v.length :=
      lt_of_le_of_ne h2.length_le fun hlen => hne (h2.eq_of_length hlen)
    simp; omega
  exact le_antisymm (hle u v hu fun w hw => (h w).mp hw) (hle v u hv fun w hw => (h w).mpr hw)

private theorem strict_subwords_eq_count [DecidableEq A] {u v : List A}
    (hu : 2 ≤ u.length) (hlen : u.length = v.length)
    (h : ∀ w : List A, (w.Sublist u ∧ w ≠ u) ↔ (w.Sublist v ∧ w ≠ v)) :
    ∀ c : A, u.count c = v.count c := by
  intro c
  by_cases huall : u.count c = u.length
  · have huc : u = List.replicate u.length c := by
      have hsub : (List.replicate u.length c).Sublist u :=
        (replicate_sublist_iff c u.length u).mpr (le_of_eq huall.symm)
      exact (hsub.eq_of_length (by simp)).symm
    have hvall : v.count c = v.length := by
      by_contra hne
      obtain ⟨d, hdv, hdc⟩ : ∃ d ∈ v, d ≠ c := by
        by_contra hall
        push Not at hall
        exact hne (List.count_eq_length.mpr fun b hb => (hall b hb).symm)
      have h1 : [d].Sublist v ∧ [d] ≠ v := by
        refine ⟨List.singleton_sublist.mpr hdv, fun heq => ?_⟩
        have := congrArg List.length heq; simp at this; omega
      have hdu : [d].Sublist u := ((h [d]).mpr h1).1
      rw [List.singleton_sublist, huc, List.mem_replicate] at hdu
      exact hdc hdu.2
    omega
  · have hult : u.count c < u.length := lt_of_le_of_ne List.count_le_length huall
    have hvlt : v.count c < v.length := by
      by_contra hge
      have hvall : v.count c = v.length := le_antisymm List.count_le_length (by omega)
      have hvc : v = List.replicate v.length c := by
        have hsub : (List.replicate v.length c).Sublist v :=
          (replicate_sublist_iff c v.length v).mpr (le_of_eq hvall.symm)
        exact (hsub.eq_of_length (by simp)).symm
      obtain ⟨d, hdu, hdc⟩ : ∃ d ∈ u, d ≠ c := by
        by_contra hall
        push Not at hall
        exact huall (List.count_eq_length.mpr fun b hb => (hall b hb).symm)
      have h1 : [d].Sublist u ∧ [d] ≠ u := by
        refine ⟨List.singleton_sublist.mpr hdu, fun heq => ?_⟩
        have := congrArg List.length heq; simp at this; omega
      have hdv : [d].Sublist v := ((h [d]).mp h1).1
      rw [List.singleton_sublist, hvc, List.mem_replicate] at hdv
      exact hdc hdv.2
    have h1 : (List.replicate (u.count c) c).Sublist u ∧ List.replicate (u.count c) c ≠ u := by
      refine ⟨(replicate_sublist_iff c (u.count c) u).mpr le_rfl, fun heq => ?_⟩
      have := congrArg List.length heq; simp at this; omega
    have h2 : (List.replicate (v.count c) c).Sublist v ∧ List.replicate (v.count c) c ≠ v := by
      refine ⟨(replicate_sublist_iff c (v.count c) v).mpr le_rfl, fun heq => ?_⟩
      have := congrArg List.length heq; simp at this; omega
    have hle1 : u.count c ≤ v.count c := (replicate_sublist_iff c _ v).mp ((h _).mp h1).1
    have hle2 : v.count c ≤ u.count c := (replicate_sublist_iff c _ u).mp ((h _).mpr h2).1
    omega

private theorem strict_subwords_head_eq {a b : A} {as bs : List A}
    (hlen : (a :: as).length = (b :: bs).length)
    (h3 : 3 ≤ (a :: as).length)
    (h : ∀ w : List A, (w.Sublist (a :: as) ∧ w ≠ a :: as) ↔ (w.Sublist (b :: bs) ∧ w ≠ b :: bs)) :
    a = b := by
  by_contra hab
  rcases as.eq_nil_or_concat with rfl | ⟨u₀, x, hu₀⟩
  · simp at h3
  · rw [List.concat_eq_append] at hu₀
    rcases bs.eq_nil_or_concat with rfl | ⟨v₀, y, hv₀⟩
    · simp only [List.length_cons, List.length_nil] at hlen h3
      omega
    · rw [List.concat_eq_append] at hv₀
      have hdrop_u : (a :: u₀).Sublist (a :: as) ∧ a :: u₀ ≠ a :: as := by
        refine ⟨?_, fun heq => by have := congrArg List.length heq; simp [hu₀] at this⟩
        rw [hu₀]
        exact List.Sublist.cons_cons a (List.sublist_append_left u₀ [x])
      have hsub1 : (a :: u₀).Sublist (b :: bs) := ((h _).mp hdrop_u).1
      have hsub1' : (a :: u₀).Sublist bs := by
        cases hsub1 with
        | cons _ h' => exact h'
        | cons_cons _ => exact absurd rfl hab
      have heq1 : a :: u₀ = bs := hsub1'.eq_of_length (by
        simp only [List.length_cons] at hlen ⊢
        rw [hu₀, List.length_append, List.length_singleton] at hlen
        omega)
      have hdrop_v : (b :: v₀).Sublist (b :: bs) ∧ b :: v₀ ≠ b :: bs := by
        refine ⟨?_, fun heq => by have := congrArg List.length heq; simp [hv₀] at this⟩
        rw [hv₀]
        exact List.Sublist.cons_cons b (List.sublist_append_left v₀ [y])
      have hsub2 : (b :: v₀).Sublist (a :: as) := ((h _).mpr hdrop_v).1
      have hsub2' : (b :: v₀).Sublist as := by
        cases hsub2 with
        | cons _ h' => exact h'
        | cons_cons _ => exact absurd rfl (Ne.symm hab)
      have heq2 : b :: v₀ = as := hsub2'.eq_of_length (by
        simp only [List.length_cons] at hlen ⊢
        rw [hv₀, List.length_append, List.length_singleton] at hlen
        omega)
      cases u₀ with
      | nil => simp [hu₀] at h3
      | cons a2 u₁ =>
        have ha2 : a2 = b := by
          have : b :: v₀ = a2 :: (u₁ ++ [x]) := heq2.trans hu₀
          exact (List.cons.inj this).1.symm
        subst a2
        let w := a :: (u₁ ++ [x])
        have hw : w.Sublist (a :: as) ∧ w ≠ a :: as := by
          refine ⟨?_, fun heq => by have := congrArg List.length heq; simp [w, hu₀] at this⟩
          rw [hu₀]
          exact List.Sublist.cons_cons a (List.sublist_cons_self b _)
        have hwv : w.Sublist (b :: bs) := ((h w).mp hw).1
        have hwbs : w.Sublist bs := by
          dsimp only [w] at hwv
          cases hwv with
          | cons _ h' => exact h'
          | cons_cons _ => exact absurd rfl hab
        have hweq : w = bs := hwbs.eq_of_length (by
          simp only [w, List.length_cons, List.length_append]
          simp only [List.length_cons, hu₀, List.length_append] at hlen
          omega)
        have hu1x : u₁ ++ [x] = b :: u₁ := (List.cons.inj (hweq.trans heq1.symm)).2
        have hall_b : ∀ z ∈ u₁ ++ [x], z = b := by
          clear hw hwv hwbs hweq hdrop_u hsub1 hsub1' hdrop_v hsub2 hsub2' h heq1 heq2
          clear hlen h3 hu₀ hv₀
          induction u₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, and_true] at hu1x
            simp [hu1x]
          | cons z zs ih =>
            simp only [List.cons_append, List.cons.injEq] at hu1x
            rcases hu1x with ⟨hzb, hzs⟩
            subst z
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · rfl
            · exact ih hzs t ht'
        have hba_in_v : [b, a].Sublist (b :: bs) ∧ [b, a] ≠ b :: bs := by
          refine ⟨?_, fun heq => by
            have := congrArg List.length heq
            simp only [List.length_cons, List.length_nil] at this hlen h3
            omega⟩
          rw [← heq1]
          exact List.Sublist.cons_cons b (List.Sublist.cons_cons a (List.nil_sublist _))
        have hba_in_u : [b, a].Sublist (a :: as) := ((h [b, a]).mpr hba_in_v).1
        rw [hu₀] at hba_in_u
        cases hba_in_u with
        | cons _ h1 =>
          cases h1 with
          | cons _ h2 =>
            have ha_mem : a ∈ u₁ ++ [x] := h2.subset (by simp)
            exact hab (hall_b a ha_mem)
          | cons_cons _ h2 =>
            have ha_mem : a ∈ u₁ ++ [x] := List.singleton_sublist.mp h2
            exact hab (hall_b a ha_mem)
        | cons_cons _ => exact absurd rfl (Ne.symm hab)

/-- **Lemma `lem:uniquely-defining-subwords`** (Karandikar–Schnoebelen 2015, Section 4):
Two words of length at least `3` are equal iff they have the same set of strict subwords. -/
theorem eq_iff_strict_subwords_eq {u₀ v₀ : List A}
    (hu : 3 ≤ u₀.length) (hv : 3 ≤ v₀.length) :
    u₀ = v₀ ↔ ∀ w : List A, (w.Sublist u₀ ∧ w ≠ u₀) ↔ (w.Sublist v₀ ∧ w ≠ v₀) := by
  classical
  constructor
  · rintro rfl _; rfl
  · intro h
    suffices ∀ n, 3 ≤ n → ∀ u v : List A, u.length = n → v.length = n →
        (∀ w : List A, (w.Sublist u ∧ w ≠ u) ↔ (w.Sublist v ∧ w ≠ v)) → u = v by
      have hlen := strict_subwords_eq_length (by omega) (by omega) h
      exact this u₀.length hu u₀ v₀ rfl hlen.symm h
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hlu hlv hsub
      obtain ⟨a, as, rfl⟩ :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < u.length))
      obtain ⟨b, bs, rfl⟩ :=
        List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < v.length))
      have hcnt := strict_subwords_eq_count (by omega) (by omega) hsub
      have hab : a = b := strict_subwords_head_eq (by omega) (by omega) hsub
      subst hab
      congr 1
      by_cases hn3 : n = 3
      · have hsub_rev : ∀ w : List A,
            (w.Sublist (a :: as).reverse ∧ w ≠ (a :: as).reverse) ↔
              (w.Sublist (a :: bs).reverse ∧ w ≠ (a :: bs).reverse) := by
          intro w
          have h1 := hsub w.reverse
          rw [← List.reverse_sublist (l₁ := w) (l₂ := (a :: as).reverse), List.reverse_reverse,
            ← List.reverse_sublist (l₁ := w) (l₂ := (a :: bs).reverse), List.reverse_reverse]
          simpa [List.reverse_eq_iff] using h1
        rcases as.eq_nil_or_concat with rfl | ⟨u', x, hux⟩
        · simp at hlu; omega
        · rw [List.concat_eq_append] at hux
          rcases bs.eq_nil_or_concat with rfl | ⟨v', y, hvy⟩
          · simp at hlv; omega
          · rw [List.concat_eq_append] at hvy
            have hrev_u : (a :: as).reverse = x :: (a :: u').reverse := by
              rw [hux]; simp [List.reverse_append]
            have hrev_v : (a :: bs).reverse = y :: (a :: v').reverse := by
              rw [hvy]; simp [List.reverse_append]
            rw [hrev_u, hrev_v] at hsub_rev
            have hxy : x = y := strict_subwords_head_eq
              (by simp [hux, hvy] at hlu hlv; simp; omega)
              (by simp [hux, hn3] at hlu; simp; omega) hsub_rev
            subst hxy
            cases u' with
            | nil => simp [hux] at hlu; omega
            | cons p ps =>
              cases ps with
              | cons _ _ => simp [hux] at hlu; omega
              | nil =>
                cases v' with
                | nil => simp [hvy] at hlv; omega
                | cons q qs =>
                  cases qs with
                  | cons _ _ => simp [hvy] at hlv; omega
                  | nil =>
                    have hpq := hcnt p
                    rw [hux, hvy] at hpq
                    simp only [List.count_cons, List.count_append, List.count_nil,
                      beq_self_eq_true, ↓reduceIte] at hpq
                    have : p = q := by
                      by_contra hne
                      simp [beq_iff_eq, Ne.symm hne] at hpq
                    rw [hux, hvy, this]
      · have hn4 : 3 ≤ n - 1 := by omega
        refine ih (n - 1) (by omega) hn4 as bs (by simp at hlu; omega) (by simp at hlv; omega) ?_
        intro w
        have h1 := hsub (a :: w)
        simp only [List.cons_sublist_cons, ne_eq, List.cons.injEq, true_and] at h1
        exact h1

/-! ### Sublist normal forms for unary and block languages -/

theorem mem_star_singleton_iff (a : A) (w : List A) :
    w ∈ Subalphabet ({a} : Set A) ↔ ∃ n, w = List.replicate n a := by
  constructor
  · intro hw
    refine ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, fun c hc => hw c hc⟩⟩
  · rintro ⟨n, rfl⟩ c hc
    exact (List.mem_replicate.mp hc).2

theorem subalphabet_pair_no_ba_iff {a b : A} (hab : a ≠ b) (w : List A) :
    (w ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [b, a].Sublist w) ↔
      ∃ m n, w = List.replicate m a ++ List.replicate n b := by
  constructor
  · rintro ⟨hw, hba⟩
    induction w with
    | nil => exact ⟨0, 0, rfl⟩
    | cons x xs ih =>
      have hxs : xs ∈ Subalphabet ({a, b} : Set A) :=
        fun c hc => hw c (List.mem_cons_of_mem _ hc)
      have hba' : ¬ [b, a].Sublist xs := fun h => hba (List.Sublist.cons x h)
      obtain ⟨m, n, rfl⟩ := ih hxs hba'
      rcases hw x List.mem_cons_self with hxa | hxb
      · subst x
        exact ⟨m + 1, n, by simp [List.replicate_succ]⟩
      · subst x
        cases m with
        | zero => exact ⟨0, n + 1, by simp [List.replicate_succ]⟩
        | succ m =>
          exfalso
          apply hba
          refine List.Sublist.cons_cons b ?_
          rw [List.replicate_succ, List.cons_append]
          exact List.Sublist.cons_cons a (List.nil_sublist _)
  · rintro ⟨m, n, rfl⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact Or.inl (List.mem_replicate.mp h1).2
      · exact Or.inr (List.mem_replicate.mp h2).2
    · intro hsub
      induction m with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at hsub
        have ha : a ∈ List.replicate n b := hsub.subset (by simp)
        exact hab (List.mem_replicate.mp ha).2
      | succ m ih =>
        rw [List.replicate_succ, List.cons_append] at hsub
        cases hsub with
        | cons _ h' => exact ih h'
        | cons_cons _ => exact hab rfl

theorem a_star_b_a_star_iff {a b : A} (hab : a ≠ b) (w : List A) :
    (w ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist w ∧ ¬ [b, b].Sublist w) ↔
      ∃ p q, w = List.replicate p a ++ [b] ++ List.replicate q a := by
  classical
  constructor
  · rintro ⟨hw, hb, hbb⟩
    have hcnt : w.count b = 1 := by
      have h1 : 1 ≤ w.count b := (replicate_sublist_iff b 1 w).mp hb
      have h2 : ¬ 2 ≤ w.count b := fun h => hbb ((replicate_sublist_iff b 2 w).mpr h)
      omega
    induction w with
    | nil => simp at hcnt
    | cons x xs ih =>
      have hxs : xs ∈ Subalphabet ({a, b} : Set A) :=
        fun c hc => hw c (List.mem_cons_of_mem _ hc)
      rcases hw x List.mem_cons_self with hxa | hxb
      · subst x
        have hcnt' : xs.count b = 1 := by
          simpa [List.count_cons, beq_iff_eq, hab] using hcnt
        have hb' : [b].Sublist xs := (replicate_sublist_iff b 1 xs).mpr (by omega)
        have hbb' : ¬ [b, b].Sublist xs := fun h => hbb (List.Sublist.cons a h)
        obtain ⟨p, q, rfl⟩ := ih hxs hb' hbb' hcnt'
        exact ⟨p + 1, q, by simp [List.replicate_succ]⟩
      · subst x
        have hcnt' : xs.count b = 0 := by
          simpa [List.count_cons] using hcnt
        have hxs_a : xs ∈ Subalphabet ({a} : Set A) := by
          intro c hc
          rcases hxs c hc with hca | hcb
          · exact hca
          · subst c; exact absurd (List.count_pos_iff.mpr hc) (by omega)
        obtain ⟨q, rfl⟩ := (mem_star_singleton_iff a xs).mp hxs_a
        exact ⟨0, q, by simp⟩
  · rintro ⟨p, q, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
      rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact List.singleton_sublist.mpr (by simp)
    · rw [show [b, b] = List.replicate 2 b from rfl, replicate_sublist_iff]
      simp [List.count_append, List.count_replicate, hab]

theorem a_star_b_iff {a b : A} (hab : a ≠ b) (w : List A) :
    (w ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist w ∧ ¬ [b, b].Sublist w ∧ ¬ [b, a].Sublist w) ↔
      ∃ p, w = List.replicate p a ++ [b] := by
  constructor
  · rintro ⟨hw, hb, hbb, hba⟩
    obtain ⟨p, q, rfl⟩ := (a_star_b_a_star_iff hab w).mp ⟨hw, hb, hbb⟩
    cases q with
    | zero => exact ⟨p, by simp⟩
    | succ q =>
      exfalso
      apply hba
      have h1 : [b, a].Sublist ([b] ++ List.replicate (q + 1) a) := by
        rw [List.replicate_succ]
        exact List.Sublist.cons_cons b (List.Sublist.cons_cons a (List.nil_sublist _))
      exact h1.trans (by rw [List.append_assoc]; exact List.sublist_append_right _ _)
  · rintro ⟨p, rfl⟩
    have h1 := (a_star_b_a_star_iff hab (List.replicate p a ++ [b] ++ List.replicate 0 a)).mpr
      ⟨p, 0, rfl⟩
    simp only [List.replicate_zero, List.append_nil] at h1
    refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
    exact ((subalphabet_pair_no_ba_iff hab _).mpr ⟨p, 1, rfl⟩).2

theorem sublist_a_star_b_a_star_left {a b : A} (hab : a ≠ b) (p q r : ℕ) :
    (List.replicate p a ++ [b]).Sublist (List.replicate q a ++ [b] ++ List.replicate r a) ↔
      p ≤ q := by
  induction p generalizing q with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_le, iff_true]
    exact List.singleton_sublist.mpr (by simp)
  | succ p ih =>
    cases q with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        Nat.not_add_one_le_zero, iff_false]
      intro h
      cases h with
      | cons _ h' =>
        have hb : b ∈ List.replicate r a := h'.subset (by simp)
        exact hab (List.mem_replicate.mp hb).2.symm
      | cons_cons _ => exact hab rfl
    | succ q =>
      simp only [List.replicate_succ, List.cons_append, List.cons_sublist_cons,
        Nat.succ_le_succ_iff]
      exact ih q

theorem sublist_a_star_b_a_star_right {a b : A} (hab : a ≠ b) (p q r : ℕ) :
    ([b] ++ List.replicate r a).Sublist (List.replicate p a ++ [b] ++ List.replicate q a) ↔
      r ≤ q := by
  classical
  induction p with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons_append, List.cons_sublist_cons]
    rw [replicate_sublist_iff, List.count_replicate_self]
  | succ p ih =>
    rw [List.replicate_succ (n := p), List.cons_append, List.cons_append]
    constructor
    · intro h
      cases h with
      | cons _ h' => exact ih.mp h'
      | cons_cons _ => exact absurd rfl hab
    · intro hr
      exact List.Sublist.cons a (ih.mpr hr)

theorem a_star_b_a3_iff {a b : A} (hab : a ≠ b) (w : List A) :
    (w ∈ Subalphabet ({a, b} : Set A) ∧ [b, a, a, a].Sublist w ∧
      ¬ [b, b].Sublist w ∧ ¬ [b, a, a, a, a].Sublist w) ↔
      ∃ p, w = List.replicate p a ++ [b] ++ List.replicate 3 a := by
  constructor
  · rintro ⟨hw, hba3, hbb, hba4⟩
    have hb : [b].Sublist w := (List.Sublist.cons_cons b (List.nil_sublist _)).trans hba3
    obtain ⟨p, q, rfl⟩ := (a_star_b_a_star_iff hab w).mp ⟨hw, hb, hbb⟩
    have h3 : 3 ≤ q := (sublist_a_star_b_a_star_right hab p q 3).mp hba3
    have h4 : ¬ 4 ≤ q := fun h => hba4 ((sublist_a_star_b_a_star_right hab p q 4).mpr h)
    have hq : q = 3 := by omega
    exact ⟨p, by rw [hq]⟩
  · rintro ⟨p, rfl⟩
    have h1 := (a_star_b_a_star_iff hab _).mpr ⟨p, 3, rfl⟩
    exact ⟨h1.1, (sublist_a_star_b_a_star_right hab p 3 3).mpr le_rfl, h1.2.2,
      fun h => by have := (sublist_a_star_b_a_star_right hab p 3 4).mp h; omega⟩

/-- If `b` does not occur in `t`, then `(u ++ [b]) ≼ (p ++ t)` implies `(u ++ [b]) ≼ p`. -/
theorem sublist_append_left_of_not_mem_right {b : A} {u p t : List A}
    (ht : b ∉ t) (h : (u ++ [b]).Sublist (p ++ t)) :
    (u ++ [b]).Sublist p := by
  induction p generalizing u with
  | nil =>
    simp only [List.nil_append] at h
    exact absurd (h.subset (by simp)) ht
  | cons y ys ihy =>
    cases u with
    | nil =>
      simp only [List.nil_append, List.singleton_sublist, List.mem_append] at h ⊢
      exact h.resolve_right ht
    | cons z zs =>
      rw [List.cons_append, List.cons_append] at h
      cases h with
      | cons _ h' => exact List.Sublist.cons y (ihy h')
      | cons_cons _ h' => exact List.Sublist.cons_cons y (ihy h')

/-- If `w ∈ {a, b}*` has `w.count b = m`, then `b^m a^r <+ w` iff `w` ends with `a^r`. -/
theorem replicate_b_a_sublist_iff_suffix [DecidableEq A] {a b : A} (hab : a ≠ b)
    {w : List A} (hw : w ∈ Subalphabet ({a, b} : Set A)) {m r : ℕ} (hm : w.count b = m) :
    (List.replicate m b ++ List.replicate r a).Sublist w ↔
      ∃ p : List A, w = p ++ List.replicate r a ∧ p.count b = m := by
  constructor
  · intro hsub
    induction w generalizing m with
    | nil =>
      have hm0 : m = 0 := by simpa using hm.symm
      subst hm0
      cases r with
      | zero => exact ⟨[], rfl, rfl⟩
      | succ r => simp at hsub
    | cons x xs ih =>
      have hxs : xs ∈ Subalphabet ({a, b} : Set A) :=
        fun c hc => hw c (List.mem_cons_of_mem _ hc)
      rcases hw x List.mem_cons_self with hxa | hxb
      · subst x
        have hm' : xs.count b = m := by simpa [List.count_cons, beq_iff_eq, hab] using hm
        cases m with
        | zero =>
          have hw_a : a :: xs ∈ Subalphabet ({a} : Set A) := by
            intro c hc
            rcases hw c hc with hca | hcb
            · exact hca
            · subst c; exact absurd (List.count_pos_iff.mpr hc) (by omega)
          obtain ⟨k, hk⟩ := (mem_star_singleton_iff a (a :: xs)).mp hw_a
          have hrk : r ≤ k := by
            rw [List.replicate_zero, List.nil_append, hk, replicate_sublist_iff,
              List.count_replicate_self] at hsub
            exact hsub
          refine ⟨List.replicate (k - r) a, ?_, ?_⟩
          · rw [hk, ← List.replicate_add, Nat.sub_add_cancel hrk]
          · simp [List.count_replicate, hab]
        | succ m' =>
          rw [List.replicate_succ, List.cons_append] at hsub
          cases hsub with
          | cons _ h' =>
            obtain ⟨p, hp, hpc⟩ := ih hxs hm' (by rwa [List.replicate_succ, List.cons_append])
            exact ⟨a :: p, by rw [hp, List.cons_append], by
              simpa [List.count_cons, beq_iff_eq, hab] using hpc⟩
          | cons_cons _ => exact absurd rfl hab
      · subst x
        cases m with
        | zero => simp at hm
        | succ m' =>
          have hm' : xs.count b = m' := by simpa [List.count_cons] using hm
          rw [List.replicate_succ, List.cons_append] at hsub
          cases hsub with
          | cons _ h' =>
            have hcnt_le : m' + 1 ≤ xs.count b := by
              have hsub_b : (List.replicate (m' + 1) b).Sublist xs :=
                (List.sublist_append_left _ _).trans
                  (by rwa [List.replicate_succ, List.cons_append])
              exact (replicate_sublist_iff b _ xs).mp hsub_b
            omega
          | cons_cons _ h' =>
            obtain ⟨p, hp, hpc⟩ := ih hxs hm' h'
            exact ⟨b :: p, by rw [hp, List.cons_append], by simp [hpc]⟩
  · rintro ⟨p, rfl, hpc⟩
    exact ((replicate_sublist_iff b m p).mpr (le_of_eq hpc.symm)).append (List.Sublist.refl _)

end WordCombinatorics

end Papers.arxiv_2210_15642
