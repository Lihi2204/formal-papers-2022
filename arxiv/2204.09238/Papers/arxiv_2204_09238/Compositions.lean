module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwoBridge.EvenContinuedFraction
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Group.Even

import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# Compositions, Sign Vectors, and Signed Even Continued Fraction Lists

This module provides finite-set enumeration of positive integer compositions, Boolean sign vectors
with prescribed numbers of sign changes, their palindromic and anti-palindromic subsets, and the
correspondence `applySigns` with nonzero integer lists, supporting the counting arguments of
Masaaki Suzuki and Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots*
(`arXiv:2204.09238v1`), using only standard Lean axioms.

## Main results

* `compositions`, `mem_compositions`, `card_compositions`: positive integer compositions of `N`
  into `r` parts and their count $\binom{N - 1}{r - 1}$.
* `even_of_mem_compositions_palindromic`, `card_compositions_palindromic_even`,
  `card_compositions_palindromic_odd`: palindromic compositions of even length.
* `signChangesBool`, `signVecs`, `mem_signVecs`, `card_signVecs`: Boolean sign vectors of length
  `n` with `ℓ` sign changes and their count $2\binom{n - 1}{\ell}$.
* `card_signVecs_palindromic_even`, `card_signVecs_palindromic_odd`,
  `card_signVecs_antiPalindromic_odd`, `card_signVecs_antiPalindromic_even`: palindromic and
  anti-palindromic sign vectors of even length.
* `applySigns`, `applySigns_signChanges`, `applySigns_injective`, `exists_applySigns_eq`:
  bijection between pairs of positive integer lists and equal-length Boolean sign lists and nonzero
  integer lists, compatible with reversal, negation, and `KnotTheory.TwoBridge.signChanges`.
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Positive integer compositions -/

/-- The finite set of positive integer compositions of `N` into `r` parts, represented as lists
`b : List ℕ` of length `r` with all entries at least `1` and sum `N`. -/
def compositions : ℕ → ℕ → Finset (List ℕ)
  | N, 0 => if N = 0 then {[]} else ∅
  | N, r + 1 => (Finset.Icc 1 N).biUnion fun a ↦ (compositions (N - a) r).image (a :: ·)

/-- Membership in `compositions N r` characterizes lists of length `r` with positive entries
summing to `N`. -/
theorem mem_compositions {N r : ℕ} {b : List ℕ} :
    b ∈ compositions N r ↔ b.length = r ∧ (∀ x ∈ b, 1 ≤ x) ∧ b.sum = N := by
  induction r generalizing N b with
  | zero =>
    simp only [compositions]
    split_ifs with hN
    · subst hN
      simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨rfl, -, -⟩; rfl
    · simp only [Finset.notMem_empty, false_iff, not_and]
      rintro hlen - hsum
      have hb : b = [] := List.length_eq_zero_iff.mp hlen
      subst hb
      exact hN hsum.symm
  | succ r ih =>
    simp only [compositions, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ⟨ha1, haN⟩, t, ⟨htlen, htpos, htsum⟩, rfl⟩
      refine ⟨by simp [htlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha1
        · exact htpos x hx'
      · simp only [List.sum_cons, htsum]
        omega
    · rintro ⟨hlen, hpos, hsum⟩
      cases b with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.sum_cons] at hsum
        have ha1 : 1 ≤ a := hpos a List.mem_cons_self
        have haN : a ≤ N := by omega
        refine ⟨a, ⟨ha1, haN⟩, t, ⟨hlen, ?_, by omega⟩, rfl⟩
        intro x hx
        exact hpos x (List.mem_cons_of_mem a hx)

/-- Auxiliary helper: increasing the head of a nonempty list by `1`. -/
private def incHead : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

private theorem compositions_one_right {N : ℕ} (hN : 1 ≤ N) : compositions N 1 = {[N]} := by
  ext b
  rw [mem_compositions, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, -, hsum⟩
    cases b with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
      subst hlen
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      subst hsum
      rfl
  · rintro rfl
    refine ⟨rfl, ?_, by simp⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    omega

private theorem compositions_empty_of_lt {N r : ℕ} (h : N < r) : compositions N r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_compositions] at hb
  rcases hb with ⟨hlen, hpos, hsum⟩
  have hle : b.length ≤ b.sum := by
    clear h hlen hsum
    induction b with
    | nil => simp
    | cons a t ih =>
      have ha : 1 ≤ a := hpos a List.mem_cons_self
      have ht : t.length ≤ t.sum := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

/-- The number of positive integer compositions of `N` into `r` parts is $\binom{N - 1}{r - 1}$
for all `N ≥ 1` and `r ≥ 1`. -/
theorem card_compositions {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (compositions N r).card = (N - 1).choose (r - 1) := by
  induction N generalizing r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      cases r with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          rw [compositions_one_right (by omega), Finset.card_singleton]
          simp
        | succ m =>
          rw [compositions_empty_of_lt (by omega), Finset.card_empty]
          simp
    | succ m =>
      cases r with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          rw [compositions_one_right (by omega), Finset.card_singleton]
          simp
        | succ j =>
          have hsplit :
              compositions (m + 2) (j + 2) =
                (compositions (m + 1) (j + 1)).image (1 :: ·) ∪
                  (compositions (m + 1) (j + 2)).image incHead := by
            ext b
            simp only [Finset.mem_union, Finset.mem_image, mem_compositions]
            constructor
            · rintro ⟨hlen, hpos, hsum⟩
              cases b with
              | nil => simp at hlen
              | cons a t =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                simp only [List.sum_cons] at hsum
                have ha : 1 ≤ a := hpos a List.mem_cons_self
                have htpos : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
                by_cases ha1 : a = 1
                · left
                  refine ⟨t, ⟨hlen, htpos, by omega⟩, by simp [ha1]⟩
                · right
                  refine ⟨(a - 1) :: t, ⟨by simp [hlen], ?_, ?_⟩, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · omega
                    · exact htpos x hx'
                  · simp only [List.sum_cons]
                    omega
                  · simp only [incHead]
                    congr 1
                    omega
            · rintro (⟨t, ⟨htlen, htpos, htsum⟩, rfl⟩ | ⟨c, ⟨hclen, hcpos, hcsum⟩, rfl⟩)
              · refine ⟨by simp [htlen], ?_, by simp [htsum]; omega⟩
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · exact htpos x hx'
              · cases c with
                | nil => simp at hclen
                | cons a t =>
                  simp only [incHead, List.length_cons, List.sum_cons] at hclen hcsum ⊢
                  refine ⟨hclen, ?_, by omega⟩
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · omega
                  · exact hcpos x (List.mem_cons_of_mem a hx')
          have hdisj :
              Disjoint ((compositions (m + 1) (j + 1)).image (1 :: ·))
                ((compositions (m + 1) (j + 2)).image incHead) := by
            rw [Finset.disjoint_left]
            intro b hb1 hb2
            simp only [Finset.mem_image, mem_compositions] at hb1 hb2
            rcases hb1 with ⟨t, -, rfl⟩
            rcases hb2 with ⟨c, ⟨hclen, hcpos, -⟩, hc⟩
            cases c with
            | nil => simp at hclen
            | cons a u =>
              have ha : 1 ≤ a := hcpos a List.mem_cons_self
              simp only [incHead, List.cons.injEq] at hc
              omega
          have hinj1 :
              Set.InjOn (1 :: ·) (compositions (m + 1) (j + 1) : Set (List ℕ)) := by
            intro u _ v _ huv
            exact (List.cons.inj huv).2
          have hinj2 :
              Set.InjOn incHead (compositions (m + 1) (j + 2) : Set (List ℕ)) := by
            intro u hu v hv huv
            simp only [Finset.mem_coe, mem_compositions] at hu hv
            cases u with
            | nil => simp at hu
            | cons a ut =>
              cases v with
              | nil => simp at hv
              | cons b vt =>
                simp only [incHead, List.cons.injEq] at huv
                rcases huv with ⟨hab, hut⟩
                rw [Nat.add_right_cancel hab, hut]
          rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
            Finset.card_image_of_injOn hinj2, ih (by omega) (by omega), ih (by omega) (by omega)]
          simp only [Nat.add_sub_cancel]
          exact (Nat.choose_succ_succ m j).symm

/-- Reversal preserves membership in `compositions N r`. -/
theorem reverse_mem_compositions {N r : ℕ} {b : List ℕ} (hb : b ∈ compositions N r) :
    b.reverse ∈ compositions N r := by
  rw [mem_compositions] at hb ⊢
  rcases hb with ⟨hlen, hpos, hsum⟩
  refine ⟨by simp [hlen], ?_, by simp [hsum]⟩
  intro x hx
  exact hpos x (List.mem_reverse.mp hx)

/-- Any palindromic list of even length `2 * m` is the concatenation of its first half and the
reversal of its first half. -/
private theorem eq_take_append_take_reverse {α : Type*} {l : List α} {m : ℕ}
    (hlen : l.length = 2 * m) (hpal : l = l.reverse) :
    l = l.take m ++ (l.take m).reverse := by
  have hdrop : l.drop m = (l.take m).reverse := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take]
      have hlen_take : (l.take m).length = m := by simp [hlen]; omega
      have him : i < m := by simp [hlen] at hi1; omega
      have hmi : m + i < l.length := by omega
      have hget : l[m + i] = l.reverse[m + i]'(by simp [hmi]) := by
        congr 1
      rw [hget, List.getElem_reverse]
      congr 1
      omega
  conv_lhs => rw [← List.take_append_drop m l]
  rw [hdrop]

/-- Every palindromic composition of `N` into `2 * m` parts forces `N` to be even. -/
theorem even_of_mem_compositions_palindromic {N m : ℕ} {b : List ℕ}
    (hb : b ∈ compositions N (2 * m)) (hpal : b = b.reverse) : Even N := by
  rw [mem_compositions] at hb
  rcases hb with ⟨hlen, -, hsum⟩
  have heq := eq_take_append_take_reverse hlen hpal
  refine ⟨(b.take m).sum, ?_⟩
  rw [← hsum]
  conv_lhs => rw [heq]
  simp [List.sum_append, List.sum_reverse]

/-- The number of palindromic positive compositions of `2 * M` into `2 * m` parts is
$\binom{M - 1}{m - 1}$ for `M ≥ 1` and `m ≥ 1`. -/
theorem card_compositions_palindromic_even {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) :
    ((compositions (2 * M) (2 * m)).filter (fun b ↦ b = b.reverse)).card =
      (M - 1).choose (m - 1) := by
  have hbij :
      (compositions (2 * M) (2 * m)).filter (fun b ↦ b = b.reverse) =
        (compositions M m).image (fun h ↦ h ++ h.reverse) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image, mem_compositions]
    constructor
    · rintro ⟨⟨hlen, hpos, hsum⟩, hpal⟩
      have heq := eq_take_append_take_reverse hlen hpal
      refine ⟨b.take m, ⟨by simp [hlen]; omega, ?_, ?_⟩, heq.symm⟩
      · intro x hx
        exact hpos x (List.mem_of_mem_take hx)
      · have hsum' : b.sum = (b.take m).sum + (b.take m).sum := by
          conv_lhs => rw [heq]
          simp [List.sum_append, List.sum_reverse]
        omega
    · rintro ⟨h, ⟨hlen, hpos, hsum⟩, rfl⟩
      refine ⟨⟨by simp [hlen]; omega, ?_, by simp [List.sum_append, List.sum_reverse, hsum]; omega⟩,
        by simp [List.reverse_append]⟩
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hpos x hx'
      · exact hpos x (List.mem_reverse.mp hx')
  have hinj :
      Set.InjOn (fun h : List ℕ ↦ h ++ h.reverse) (compositions M m : Set (List ℕ)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.mem_coe, mem_compositions] at hh₁ hh₂
    have htake := congrArg (List.take m) heq
    simpa [List.take_left', hh₁.1, hh₂.1] using htake
  rw [hbij, Finset.card_image_of_injOn hinj, card_compositions hM hm]

/-- There are no palindromic positive compositions of an odd integer `N` into `2 * m` parts. -/
theorem card_compositions_palindromic_odd {N m : ℕ} (hN : Odd N) :
    ((compositions N (2 * m)).filter (fun b ↦ b = b.reverse)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hpal
  exact Nat.not_even_iff_odd.mpr hN (even_of_mem_compositions_palindromic hb hpal)

/-! ### Boolean sign vectors and sign changes -/

/-- The number of adjacent sign changes in a Boolean list. -/
def signChangesBool : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a != b then 1 else 0) + signChangesBool (b :: t)

@[simp]
theorem signChangesBool_nil : signChangesBool [] = 0 := by rfl

@[simp]
theorem signChangesBool_singleton (a : Bool) : signChangesBool [a] = 0 := by rfl

@[simp]
theorem signChangesBool_cons_cons (a b : Bool) (t : List Bool) :
    signChangesBool (a :: b :: t) = (if a != b then 1 else 0) + signChangesBool (b :: t) := by
  rfl

/-- Negating every Boolean entry preserves the number of sign changes. -/
theorem signChangesBool_map_not (s : List Bool) :
    signChangesBool (s.map (! ·)) = signChangesBool s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.map_cons, signChangesBool_cons_cons] at ih ⊢
      rw [ih]
      cases a <;> cases b <;> rfl

/-- Sign changes of a concatenation of two nonempty Boolean lists. -/
private theorem signChangesBool_append {s₁ s₂ : List Bool} (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    signChangesBool (s₁ ++ s₂) =
      signChangesBool s₁ + (if s₁.getLast h₁ != s₂.head h₂ then 1 else 0) +
        signChangesBool s₂ := by
  induction s₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases s₂ with
      | nil => exact absurd rfl h₂
      | cons b u =>
        simp [signChangesBool_cons_cons]
    | cons b u =>
      simp only [List.cons_append, signChangesBool_cons_cons]
      rw [← List.cons_append, ih (List.cons_ne_nil b u)]
      simp only [List.getLast_cons (List.cons_ne_nil b u)]
      omega

/-- Reversing a Boolean list preserves the number of sign changes. -/
theorem signChangesBool_reverse (s : List Bool) :
    signChangesBool s.reverse = signChangesBool s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      have hne1 : (b :: u).reverse ≠ [] := by simp
      have hne2 : ([a] : List Bool) ≠ [] := by simp
      rw [List.reverse_cons, signChangesBool_append hne1 hne2, ih]
      simp only [signChangesBool_singleton, add_zero, List.head_cons,
        List.getLast_reverse, List.head_cons, signChangesBool_cons_cons]
      cases a <;> cases b <;> simp <;> omega

/-- All Boolean lists of length `n`. -/
private def allBoolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allBoolLists n).image (false :: ·) ∪ (allBoolLists n).image (true :: ·)

private theorem mem_allBoolLists {n : ℕ} {s : List Bool} :
    s ∈ allBoolLists n ↔ s.length = n := by
  induction n generalizing s with
  | zero =>
    simp [allBoolLists, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBoolLists, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ht]
    · intro hlen
      cases s with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases a
        · left; exact ⟨t, hlen, rfl⟩
        · right; exact ⟨t, hlen, rfl⟩

/-- The finite set of Boolean sign vectors of length `n` with exactly `ℓ` sign changes. -/
def signVecs (n ℓ : ℕ) : Finset (List Bool) :=
  (allBoolLists n).filter (fun s ↦ signChangesBool s = ℓ)

/-- Membership in `signVecs n ℓ` characterizes Boolean lists of length `n` with `ℓ` sign changes. -/
theorem mem_signVecs {n ℓ : ℕ} {s : List Bool} :
    s ∈ signVecs n ℓ ↔ s.length = n ∧ signChangesBool s = ℓ := by
  simp [signVecs, mem_allBoolLists]

private def dupHead : List Bool → List Bool
  | [] => []
  | b :: t => b :: b :: t

private def flipHead : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: b :: t

private theorem signVecs_one (ℓ : ℕ) :
    (signVecs 1 ℓ).card = 2 * (0 : ℕ).choose ℓ := by
  cases ℓ with
  | zero =>
    have hset : signVecs 1 0 = {[false], [true]} := by
      ext s
      rw [mem_signVecs]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, -⟩
        cases s with
        | nil => simp at hlen
        | cons a t =>
          simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
          subst hlen
          cases a <;> simp
      · rintro (rfl | rfl) <;> simp
    rw [hset]
    decide
  | succ k =>
    have hset : signVecs 1 (k + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_signVecs] at hs
      rcases hs with ⟨hlen, hsc⟩
      cases s with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
        subst hlen
        simp at hsc
    rw [hset, Finset.card_empty]
    simp

/-- The number of Boolean sign vectors of length `n` with `ℓ` sign changes is
$2\binom{n - 1}{\ell}$ for all `n ≥ 1`. -/
theorem card_signVecs {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (signVecs n ℓ).card = 2 * (n - 1).choose ℓ := by
  induction n generalizing ℓ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact signVecs_one ℓ
    | succ k =>
      have hinj_dup :
          ∀ ℓ', Set.InjOn dupHead (signVecs (k + 1) ℓ' : Set (List Bool)) := by
        intro ℓ' u hu v hv huv
        simp only [Finset.mem_coe, mem_signVecs] at hu hv
        cases u with
        | nil => simp at hu
        | cons a ut =>
          cases v with
          | nil => simp at hv
          | cons b vt =>
            simp only [dupHead, List.cons.injEq] at huv
            rw [huv.1, huv.2.2]
      have hinj_flip :
          ∀ ℓ', Set.InjOn flipHead (signVecs (k + 1) ℓ' : Set (List Bool)) := by
        intro ℓ' u hu v hv huv
        simp only [Finset.mem_coe, mem_signVecs] at hu hv
        cases u with
        | nil => simp at hu
        | cons a ut =>
          cases v with
          | nil => simp at hv
          | cons b vt =>
            simp only [flipHead, List.cons.injEq] at huv
            rw [huv.2.1, huv.2.2]
      cases ℓ with
      | zero =>
        have hsplit : signVecs (k + 2) 0 = (signVecs (k + 1) 0).image dupHead := by
          ext s
          simp only [Finset.mem_image, mem_signVecs]
          constructor
          · rintro ⟨hlen, hsc⟩
            cases s with
            | nil => simp at hlen
            | cons a t =>
              cases t with
              | nil => simp at hlen
              | cons b u =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                simp only [signChangesBool_cons_cons] at hsc
                have hab : a = b := by
                  cases a <;> cases b <;> simp at hsc ⊢
                subst hab
                exact ⟨a :: u, ⟨by simp [hlen], by simpa using hsc⟩, rfl⟩
          · rintro ⟨t, ⟨htlen, htsc⟩, rfl⟩
            cases t with
            | nil => simp at htlen
            | cons b u =>
              simp only [dupHead, List.length_cons, signChangesBool_cons_cons] at htlen ⊢
              refine ⟨by omega, ?_⟩
              cases b <;> simp [htsc]
        rw [hsplit, Finset.card_image_of_injOn (hinj_dup 0), ih (by omega) 0]
        simp
      | succ j =>
        have hsplit :
            signVecs (k + 2) (j + 1) =
              (signVecs (k + 1) (j + 1)).image dupHead ∪
                (signVecs (k + 1) j).image flipHead := by
          ext s
          simp only [Finset.mem_union, Finset.mem_image, mem_signVecs]
          constructor
          · rintro ⟨hlen, hsc⟩
            cases s with
            | nil => simp at hlen
            | cons a t =>
              cases t with
              | nil => simp at hlen
              | cons b u =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                simp only [signChangesBool_cons_cons] at hsc
                by_cases hab : a = b
                · subst hab
                  left
                  refine ⟨a :: u, ⟨by simp [hlen], ?_⟩, rfl⟩
                  cases a <;> simpa using hsc
                · right
                  have hflip : a = !b := by cases a <;> cases b <;> simp_all
                  subst hflip
                  refine ⟨b :: u, ⟨by simp [hlen], ?_⟩, rfl⟩
                  cases b <;> simp at hsc ⊢ <;> omega
          · rintro (⟨t, ⟨htlen, htsc⟩, rfl⟩ | ⟨t, ⟨htlen, htsc⟩, rfl⟩)
            · cases t with
              | nil => simp at htlen
              | cons b u =>
                simp only [dupHead, List.length_cons, signChangesBool_cons_cons] at htlen ⊢
                refine ⟨by omega, ?_⟩
                cases b <;> simp [htsc]
            · cases t with
              | nil => simp at htlen
              | cons b u =>
                simp only [flipHead, List.length_cons, signChangesBool_cons_cons] at htlen ⊢
                refine ⟨by omega, ?_⟩
                cases b <;> simp [htsc] <;> omega
        have hdisj :
            Disjoint ((signVecs (k + 1) (j + 1)).image dupHead)
              ((signVecs (k + 1) j).image flipHead) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_image, mem_signVecs] at hs1 hs2
          rcases hs1 with ⟨u, ⟨hu, -⟩, rfl⟩
          rcases hs2 with ⟨v, ⟨hv, -⟩, hvu⟩
          cases u with
          | nil => simp at hu
          | cons a ut =>
            cases v with
            | nil => simp at hv
            | cons b vt =>
              simp only [dupHead, flipHead, List.cons.injEq] at hvu
              rcases hvu with ⟨h1, h2, -⟩
              subst h2
              cases b <;> simp at h1
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injOn (hinj_dup (j + 1)),
          Finset.card_image_of_injOn (hinj_flip j),
          ih (by omega) (j + 1), ih (by omega) j]
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ k j]
        simp only [Nat.succ_eq_add_one]
        omega

/-- Sign changes of a palindromic concatenation `h ++ h.reverse` for nonempty `h`. -/
private theorem signChangesBool_append_reverse {h : List Bool} (hne : h ≠ []) :
    signChangesBool (h ++ h.reverse) = 2 * signChangesBool h := by
  have hrev : h.reverse ≠ [] := by simp [hne]
  rw [signChangesBool_append hne hrev, signChangesBool_reverse]
  have hlast : h.reverse.head hrev = h.getLast hne := by
    rw [List.head_reverse]
  rw [hlast]
  cases h.getLast hne <;> simp <;> omega

/-- Any anti-palindromic Boolean list of even length `2 * m` splits as
`h ++ (h.map (! ·)).reverse`. -/
private theorem eq_take_append_not_reverse {s : List Bool} {m : ℕ}
    (hlen : s.length = 2 * m) (hanti : s = (s.map (!·)).reverse) :
    s = s.take m ++ ((s.take m).map (! ·)).reverse := by
  have hdrop : s.drop m = ((s.take m).map (! ·)).reverse := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_map, List.getElem_take]
      have hlen_take : (s.take m).length = m := by simp [hlen]; omega
      have him : i < m := by simp [hlen] at hi1; omega
      have hmi : m + i < s.length := by omega
      have hget : s[m + i] = ((s.map (! ·)).reverse)[m + i]'(by simp [hmi]) := by
        congr 1
      rw [hget, List.getElem_reverse, List.getElem_map]
      congr 2
      simp only [List.length_map, hlen, hlen_take]
      omega
  conv_lhs => rw [← List.take_append_drop m s]
  rw [hdrop]

/-- Sign changes of an anti-palindromic concatenation `h ++ (h.map (! ·)).reverse` for
nonempty `h`. -/
private theorem signChangesBool_append_not_reverse {h : List Bool} (hne : h ≠ []) :
    signChangesBool (h ++ (h.map (! ·)).reverse) = 2 * signChangesBool h + 1 := by
  have hrev : (h.map (! ·)).reverse ≠ [] := by simp [hne]
  rw [signChangesBool_append hne hrev, signChangesBool_reverse, signChangesBool_map_not]
  have hhead : (h.map (! ·)).reverse.head hrev = !(h.getLast hne) := by
    rw [List.head_reverse, List.getLast_map]
  rw [hhead]
  cases h.getLast hne <;> simp <;> omega

/-- The number of palindromic Boolean sign vectors of length `2 * m` with `2 * l` sign changes is
$2\binom{m - 1}{l}$ for `m ≥ 1`. -/
theorem card_signVecs_palindromic_even {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    ((signVecs (2 * m) (2 * l)).filter (fun s ↦ s = s.reverse)).card =
      2 * (m - 1).choose l := by
  have hbij :
      (signVecs (2 * m) (2 * l)).filter (fun s ↦ s = s.reverse) =
        (signVecs m l).image (fun h ↦ h ++ h.reverse) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, mem_signVecs]
    constructor
    · rintro ⟨⟨hlen, hsc⟩, hpal⟩
      have heq := eq_take_append_take_reverse hlen hpal
      have htake_len : (s.take m).length = m := by simp [hlen]; omega
      have hne : s.take m ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨s.take m, ⟨htake_len, ?_⟩, heq.symm⟩
      have hsc' : signChangesBool s = 2 * signChangesBool (s.take m) := by
        conv_lhs => rw [heq]
        exact signChangesBool_append_reverse hne
      omega
    · rintro ⟨h, ⟨hlen, hsc⟩, rfl⟩
      have hne : h ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨⟨by simp [hlen]; omega, ?_⟩, by simp [List.reverse_append]⟩
      rw [signChangesBool_append_reverse hne, hsc]
  have hinj :
      Set.InjOn (fun h : List Bool ↦ h ++ h.reverse) (signVecs m l : Set (List Bool)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.mem_coe, mem_signVecs] at hh₁ hh₂
    have htake := congrArg (List.take m) heq
    simpa [List.take_left', hh₁.1, hh₂.1] using htake
  rw [hbij, Finset.card_image_of_injOn hinj, card_signVecs hm l]

/-- There are no palindromic Boolean sign vectors of even length `2 * m` with an odd number of
sign changes. -/
theorem card_signVecs_palindromic_odd {m : ℕ} (ℓ : ℕ) (hℓ : Odd ℓ) :
    ((signVecs (2 * m) ℓ).filter (fun s ↦ s = s.reverse)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hpal
  rw [mem_signVecs] at hs
  rcases hs with ⟨hlen, hsc⟩
  rcases hℓ with ⟨k, rfl⟩
  cases m with
  | zero =>
    have hnil : s = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    simp at hsc
  | succ m' =>
    have heq := eq_take_append_take_reverse hlen hpal
    have htake_len : (s.take (m' + 1)).length = m' + 1 := by simp [hlen]
    have hne : s.take (m' + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsc' : signChangesBool s = 2 * signChangesBool (s.take (m' + 1)) := by
      conv_lhs => rw [heq]
      exact signChangesBool_append_reverse hne
    omega

/-- The number of anti-palindromic Boolean sign vectors of length `2 * m` with `2 * l + 1` sign
changes is $2\binom{m - 1}{l}$ for `m ≥ 1`. -/
theorem card_signVecs_antiPalindromic_odd {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    ((signVecs (2 * m) (2 * l + 1)).filter (fun s ↦ s = (s.map (! ·)).reverse)).card =
      2 * (m - 1).choose l := by
  have hbij :
      (signVecs (2 * m) (2 * l + 1)).filter (fun s ↦ s = (s.map (! ·)).reverse) =
        (signVecs m l).image (fun h ↦ h ++ (h.map (! ·)).reverse) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, mem_signVecs]
    constructor
    · rintro ⟨⟨hlen, hsc⟩, hanti⟩
      have heq := eq_take_append_not_reverse hlen hanti
      have htake_len : (s.take m).length = m := by simp [hlen]; omega
      have hne : s.take m ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨s.take m, ⟨htake_len, ?_⟩, heq.symm⟩
      have hsc' : signChangesBool s = 2 * signChangesBool (s.take m) + 1 := by
        conv_lhs => rw [heq]
        exact signChangesBool_append_not_reverse hne
      omega
    · rintro ⟨h, ⟨hlen, hsc⟩, rfl⟩
      have hne : h ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨⟨by simp [hlen]; omega, ?_⟩, ?_⟩
      · rw [signChangesBool_append_not_reverse hne, hsc]
      · simp [List.map_append, List.reverse_append, List.map_reverse, Function.comp_def]
  have hinj :
      Set.InjOn (fun h : List Bool ↦ h ++ (h.map (! ·)).reverse)
        (signVecs m l : Set (List Bool)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.mem_coe, mem_signVecs] at hh₁ hh₂
    have htake := congrArg (List.take m) heq
    simpa [List.take_left', hh₁.1, hh₂.1] using htake
  rw [hbij, Finset.card_image_of_injOn hinj, card_signVecs hm l]

/-- There are no anti-palindromic Boolean sign vectors of positive even length `2 * m` (`m ≥ 1`)
with an even number of sign changes. -/
theorem card_signVecs_antiPalindromic_even {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) (hℓ : Even ℓ) :
    ((signVecs (2 * m) ℓ).filter (fun s ↦ s = (s.map (! ·)).reverse)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hanti
  rw [mem_signVecs] at hs
  rcases hs with ⟨hlen, hsc⟩
  rcases hℓ with ⟨k, rfl⟩
  have heq := eq_take_append_not_reverse hlen hanti
  have htake_len : (s.take m).length = m := by simp [hlen]; omega
  have hne : s.take m ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsc' : signChangesBool s = 2 * signChangesBool (s.take m) + 1 := by
    conv_lhs => rw [heq]
    exact signChangesBool_append_not_reverse hne
  omega

/-! ### Signed integer lists via `applySigns` -/

/-- Combines a list of magnitudes `b : List ℕ` and a list of signs `s : List Bool` into a list of
integers, taking `+x` when the sign is `true` and `-x` when the sign is `false`. -/
def applySigns (b : List ℕ) (s : List Bool) : List ℤ :=
  List.zipWith (fun x sg ↦ if sg then (x : ℤ) else -(x : ℤ)) b s

/-- Unapplied definitional equation for `applySigns`. -/
theorem applySigns_def :
    applySigns = fun b s ↦ List.zipWith (fun x sg ↦ if sg then (x : ℤ) else -(x : ℤ)) b s := by
  rfl

@[simp]
theorem applySigns_nil_left (s : List Bool) : applySigns [] s = [] := by rfl

@[simp]
theorem applySigns_nil_right (b : List ℕ) : applySigns b [] = [] := by
  cases b <;> rfl

@[simp]
theorem applySigns_cons (x : ℕ) (b : List ℕ) (sg : Bool) (s : List Bool) :
    applySigns (x :: b) (sg :: s) =
      (if sg then (x : ℤ) else -(x : ℤ)) :: applySigns b s := by
  rfl

/-- When `b` and `s` have the same length, `applySigns b s` has that length. -/
theorem applySigns_length {b : List ℕ} {s : List Bool} (h : b.length = s.length) :
    (applySigns b s).length = b.length := by
  simp [applySigns_def, h]

/-- If every entry of `b` is at least `1`, every entry of `applySigns b s` is nonzero. -/
theorem applySigns_ne_zero {b : List ℕ} {s : List Bool} (hb : ∀ x ∈ b, 1 ≤ x) :
    ∀ a ∈ applySigns b s, a ≠ 0 := by
  induction b generalizing s with
  | nil => simp
  | cons x t ih =>
    cases s with
    | nil => simp
    | cons sg u =>
      intro a ha
      rw [applySigns_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · have hx : 1 ≤ x := hb x List.mem_cons_self
        cases sg <;> simp <;> omega
      · exact ih (fun y hy ↦ hb y (List.mem_cons_of_mem x hy)) a ha'

/-- Taking `Int.natAbs` of each entry of `applySigns b s` recovers `b` when `b` and `s` have
equal length. -/
theorem applySigns_map_natAbs {b : List ℕ} {s : List Bool} (h : b.length = s.length) :
    (applySigns b s).map Int.natAbs = b := by
  induction b generalizing s with
  | nil => simp
  | cons x t ih =>
    cases s with
    | nil => simp at h
    | cons sg u =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [applySigns_cons, List.map_cons, ih h]
      cases sg <;> simp

/-- When `b` and `s` have equal length and all entries of `b` are positive, the integer sign
changes of `applySigns b s` equal the Boolean sign changes of `s`. -/
theorem applySigns_signChanges {b : List ℕ} {s : List Bool} (h : b.length = s.length)
    (hb : ∀ x ∈ b, 1 ≤ x) :
    KnotTheory.TwoBridge.signChanges (applySigns b s) = signChangesBool s := by
  induction b generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons _ _ => simp at h
  | cons x t ih =>
    cases s with
    | nil => simp at h
    | cons sg u =>
      cases t with
      | nil =>
        cases u with
        | nil => simp
        | cons _ _ => simp at h
      | cons y t' =>
        cases u with
        | nil => simp at h
        | cons sg' u' =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have hx : 1 ≤ x := hb x List.mem_cons_self
          have hy : 1 ≤ y := hb y (List.mem_cons_of_mem x List.mem_cons_self)
          have ht : ∀ z ∈ y :: t', 1 ≤ z := fun z hz ↦ hb z (List.mem_cons_of_mem x hz)
          rw [applySigns_cons, applySigns_cons, KnotTheory.TwoBridge.signChanges_cons_cons,
            signChangesBool_cons_cons]
          have htail := ih (s := sg' :: u') (by simp [h]) ht
          rw [applySigns_cons] at htail
          rw [htail]
          cases sg <;> cases sg' <;> simp <;> omega

/-- Negating every entry of `applySigns b s` corresponds to negating every Boolean sign in `s`. -/
theorem applySigns_map_neg (b : List ℕ) (s : List Bool) :
    (applySigns b s).map (- ·) = applySigns b (s.map (! ·)) := by
  induction b generalizing s with
  | nil => simp
  | cons x t ih =>
    cases s with
    | nil => simp
    | cons sg u =>
      rw [applySigns_cons, List.map_cons, List.map_cons, applySigns_cons, ih u]
      cases sg <;> simp

/-- Reversing `applySigns b s` reverses both `b` and `s` when they have equal length. -/
theorem applySigns_reverse {b : List ℕ} {s : List Bool} (h : b.length = s.length) :
    (applySigns b s).reverse = applySigns b.reverse s.reverse := by
  rw [applySigns_def]
  exact List.reverse_zipWith h

/-- Negating and reversing `applySigns b s` reverses `b` and reverses the negated sign vector
`s.map (! ·)`. -/
theorem applySigns_neg_reverse {b : List ℕ} {s : List Bool} (h : b.length = s.length) :
    ((applySigns b s).map (- ·)).reverse = applySigns b.reverse (s.map (! ·)).reverse := by
  rw [applySigns_map_neg, applySigns_reverse (by simp [h])]

/-- `applySigns` is injective on pairs `(b, s)` of equal-length positive magnitude lists and
Boolean sign lists. -/
theorem applySigns_injective {b₁ b₂ : List ℕ} {s₁ s₂ : List Bool}
    (h₁ : b₁.length = s₁.length) (h₂ : b₂.length = s₂.length)
    (hb₁ : ∀ x ∈ b₁, 1 ≤ x)
    (heq : applySigns b₁ s₁ = applySigns b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  have hb : b₁ = b₂ := by
    have hnat := congrArg (List.map Int.natAbs) heq
    rwa [applySigns_map_natAbs h₁, applySigns_map_natAbs h₂] at hnat
  refine ⟨hb, ?_⟩
  subst hb
  induction b₁ generalizing s₁ s₂ with
  | nil =>
    cases s₁ <;> cases s₂ <;> simp_all
  | cons x t ih =>
    cases s₁ with
    | nil => simp at h₁
    | cons sg₁ u₁ =>
      cases s₂ with
      | nil => simp at h₂
      | cons sg₂ u₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at h₁ h₂
        simp only [applySigns_cons, List.cons.injEq] at heq
        rcases heq with ⟨hhead, htail⟩
        have hx : 1 ≤ x := hb₁ x List.mem_cons_self
        have hsg : sg₁ = sg₂ := by
          cases sg₁ <;> cases sg₂ <;> simp at hhead ⊢ <;> omega
        rw [hsg, ih h₁ (fun y hy ↦ hb₁ y (List.mem_cons_of_mem x hy)) h₂ htail]

/-- Every list of nonzero integers arises via `applySigns` from its list of absolute values and a
matching Boolean sign list. -/
theorem exists_applySigns_eq {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    ∃ b s, b = L.map Int.natAbs ∧ s.length = b.length ∧ (∀ x ∈ b, 1 ≤ x) ∧
      applySigns b s = L := by
  refine ⟨L.map Int.natAbs, L.map (fun a ↦ decide (0 < a)), rfl, by simp, ?_, ?_⟩
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have hne : a ≠ 0 := hL a ha
    omega
  · induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, applySigns_cons]
      have ha : a ≠ 0 := hL a List.mem_cons_self
      have htail : applySigns (t.map Int.natAbs) (t.map (fun x ↦ decide (0 < x))) = t :=
        ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
      rw [htail]
      congr 1
      by_cases hpos : 0 < a
      · simp [hpos]
        omega
      · have hle : a ≤ 0 := by omega
        have hnat : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hle
        simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, hnat, neg_neg]

end

end Papers.arxiv_2204_09238
