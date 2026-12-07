module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024v4,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12024.Defs
import Papers.arxiv_2212_12024.UpperBounds
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Outbidding Games (Section 5, Figures 3 and 4)

This module formalizes the three-color alphabet `Color3 = {a, b, c}` and the Outbidding Games
application from Section 5 of Thomas Colcombet, Nathanaël Fijalkow, and Florian Horn,
*"Playing Safe, Ten Years Later"* (`arXiv:2212.12024v4`, LMCS 20(1:10), 2024; `main.tex:649-765`):

* `outbiddingObj`: `W = { a^n b^p c^ω | n ≤ p } ∪ { a^ω } ∪ a* b^ω` (`main.tex:651`).
* `isSafety_outbiddingObj`: `outbiddingObj` is a safety objective (`main.tex:652`).
* `infinite_residuals_outbiddingObj`: `Res(outbiddingObj)` is infinite (non-regular,
  `main.tex:652`).
* `posetWidth_residuals_outbiddingObj`: `posetWidth (residuals outbiddingObj) = 3`
  (`main.tex:654`).
* `memFD_outbiddingObj`: `memFD(outbiddingObj) = 3` unconditionally over finite-degree arenas
  (`main.tex:726`), proved using Lemma 5 (`memFD_le_posetWidth`) for the upper bound and a direct
  7-vertex finite-degree arena for the lower bound.
* `exists_outbidding_infinite_memory` & `mem_outbiddingObj`: the infinite-degree arena of Figure 4
  (`fig:infinite_memory`, `main.tex:727-765`) where Eve wins `outbiddingObj`, yet every winning
  memory strategy requires infinite memory (`mem(outbiddingObj) = ⊤`), demonstrating that the
  finite-degree / well-foundedness hypotheses of Theorem 1 cannot be dropped.

## Main definitions

* `Color3`: three-letter alphabet `{a, b, c}`.
* `outbiddingObj`: the outbidding safety objective (`main.tex:651`).

## Main results

* `isSafety_outbiddingObj`, `infinite_residuals_outbiddingObj`,
  `posetWidth_residuals_outbiddingObj`, `memFD_outbiddingObj`.
* `exists_outbidding_infinite_memory`, `mem_outbiddingObj`.
-/

open Cslib

namespace Papers.arxiv_2212_12024

public section

universe v

/-! ### Three-Color Alphabet -/

/-- The three-letter alphabet `{a, b, c}` used in Figure 1 (`main.tex:229`) and Outbidding Games
(`main.tex:651`). -/
inductive Color3 : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype Color3 where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-! ### Outbidding Objective and Deterministic Automaton -/

/-- The **outbidding objective** (`main.tex:651`):
`W = { a^n b^p c^ω | n ≤ p } ∪ { a^ω } ∪ a* b^ω`. -/
def outbiddingObj : ωLanguage Color3 :=
  ⟨{ w |
    (∃ n p : ℕ, n ≤ p ∧
      w = (List.replicate n .a ++ List.replicate p .b) ++ω ωSequence.const .c) ∨
    w = ωSequence.const .a ∨
    (∃ n : ℕ, w = List.replicate n .a ++ω ωSequence.const .b) }⟩

/-- Membership characterization of `outbiddingObj`. -/
theorem mem_outbiddingObj_iff {w : ωSequence Color3} :
    w ∈ outbiddingObj ↔
      (∃ n p : ℕ, n ≤ p ∧
        w = (List.replicate n .a ++ List.replicate p .b) ++ω ωSequence.const .c) ∨
      w = ωSequence.const .a ∨
      (∃ n : ℕ, w = List.replicate n .a ++ω ωSequence.const .b) :=
  Iff.rfl

/-- Automaton states tracking the residual of a finite prefix in `outbiddingObj`. -/
private inductive OutbiddingState : Type
  | as (n : ℕ)
  | bs (deficit : ℕ)
  | cs
  | dead
  deriving DecidableEq

private def stepOut : OutbiddingState → Color3 → OutbiddingState
  | .as n, .a => .as (n + 1)
  | .as n, .b => .bs (n - 1)
  | .as 0, .c => .cs
  | .as (_ + 1), .c => .dead
  | .bs _, .a => .dead
  | .bs d, .b => .bs (d - 1)
  | .bs 0, .c => .cs
  | .bs (_ + 1), .c => .dead
  | .cs, .c => .cs
  | .cs, _ => .dead
  | .dead, _ => .dead

private def runOutFrom (q : OutbiddingState) (u : List Color3) : OutbiddingState :=
  u.foldl stepOut q

private def runOut (u : List Color3) : OutbiddingState :=
  runOutFrom (.as 0) u

private def langOf (q : OutbiddingState) : ωLanguage Color3 :=
  ⟨{ w | ∀ k : ℕ, runOutFrom q (w.take k) ≠ .dead }⟩

private theorem mem_langOf {q : OutbiddingState} {w : ωSequence Color3} :
    w ∈ langOf q ↔ ∀ k : ℕ, runOutFrom q (w.take k) ≠ .dead :=
  Iff.rfl

private theorem runOutFrom_append (q : OutbiddingState) (u v : List Color3) :
    runOutFrom q (u ++ v) = runOutFrom (runOutFrom q u) v :=
  List.foldl_append

private theorem runOutFrom_cons (q : OutbiddingState) (x : Color3) (u : List Color3) :
    runOutFrom q (x :: u) = runOutFrom (stepOut q x) u :=
  rfl

private theorem runOut_concat (u : List Color3) (x : Color3) :
    runOut (u ++ [x]) = stepOut (runOut u) x :=
  List.foldl_append

private theorem runOutFrom_dead (u : List Color3) : runOutFrom .dead u = .dead := by
  induction u with
  | nil => rfl
  | cons x xs ih => simpa [runOutFrom_cons, stepOut] using ih

private theorem runOutFrom_replicate_a (n k : ℕ) :
    runOutFrom (.as n) (List.replicate k .a) = .as (n + k) := by
  induction k generalizing n with
  | zero => simp [runOutFrom]
  | succ k ih =>
    rw [List.replicate_succ, runOutFrom_cons, stepOut, ih (n + 1)]
    congr 1; omega

private theorem runOutFrom_replicate_b_bs (d k : ℕ) :
    runOutFrom (.bs d) (List.replicate k .b) = .bs (d - k) := by
  induction k generalizing d with
  | zero => simp [runOutFrom]
  | succ k ih =>
    rw [List.replicate_succ, runOutFrom_cons, stepOut, ih (d - 1)]
    congr 1; omega

private theorem runOutFrom_replicate_b_as (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → runOutFrom (.as n) (List.replicate k .b) = .bs (n - k) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    rw [List.replicate_succ, runOutFrom_cons, stepOut, runOutFrom_replicate_b_bs]
    congr 1; omega

private theorem runOutFrom_replicate_c_cs (k : ℕ) :
    runOutFrom .cs (List.replicate k .c) = .cs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, runOutFrom_cons, stepOut] using ih

private theorem take_const {α : Type*} (x : α) (k : ℕ) :
    (ωSequence.const x).take k = List.replicate k x := by
  apply List.ext_getElem (by simp [ωSequence.length_take])
  intro i hi _
  rw [ωSequence.take_get, List.getElem_replicate]
  rfl

private theorem take_append_gt {α : Type*} (u : List α) (w : ωSequence α) {k : ℕ}
    (hk : u.length ≤ k) :
    (u ++ω w).take k = u ++ w.take (k - u.length) := by
  apply List.ext_getElem (by simp [ωSequence.length_take]; omega)
  intro i hi _
  rw [ωSequence.take_get]
  by_cases hiu : i < u.length
  · rw [ωSequence.get_append_left i u w hiu, List.getElem_append_left hiu]
  · rw [ωSequence.get_append_right' (by omega), List.getElem_append_right (by omega),
      ωSequence.take_get]

private theorem mem_outbiddingObj_iff_runOut {w : ωSequence Color3} :
    w ∈ outbiddingObj ↔ ∀ k : ℕ, runOut (w.take k) ≠ .dead := by
  rw [mem_outbiddingObj_iff]
  constructor
  · intro hw k
    rcases hw with ⟨n, p, hnp, rfl⟩ | rfl | ⟨n, rfl⟩
    · by_cases hk1 : k ≤ n
      · have htake :
            (((List.replicate n Color3.a ++ List.replicate p Color3.b) ++ω
                ωSequence.const Color3.c).take k) =
              List.replicate k Color3.a := by
          rw [ωSequence.take_append_of_le_length k _ _ (by simp; omega),
            List.take_append_of_le_length (by simp; omega),
            List.take_replicate, Nat.min_eq_left hk1]
        rw [htake, runOut, runOutFrom_replicate_a]; simp
      · by_cases hk2 : k ≤ n + p
        · have htake :
              (((List.replicate n Color3.a ++ List.replicate p Color3.b) ++ω
                  ωSequence.const Color3.c).take k) =
                List.replicate n Color3.a ++ List.replicate (k - n) Color3.b := by
            rw [ωSequence.take_append_of_le_length k _ _ (by simp; omega),
              List.take_append, List.take_of_length_le (by simp; omega), List.length_replicate,
              List.take_replicate, Nat.min_eq_left (by omega)]
          rw [htake, runOut, runOutFrom_append, runOutFrom_replicate_a,
            runOutFrom_replicate_b_as _ _ (by omega)]
          simp
        · have htake :
              (((List.replicate n Color3.a ++ List.replicate p Color3.b) ++ω
                  ωSequence.const Color3.c).take k) =
                (List.replicate n Color3.a ++ List.replicate p Color3.b) ++
                  List.replicate (k - (n + p)) Color3.c := by
            rw [take_append_gt _ _ (by simp; omega), take_const]; simp
          rw [htake, runOut, runOutFrom_append, runOutFrom_append, runOutFrom_replicate_a]
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · have hn0 : n = 0 := by omega
            subst hn0
            obtain ⟨r, hr⟩ : ∃ r, k - (0 + 0) = r + 1 := ⟨k - 1, by omega⟩
            rw [hr, List.replicate_zero, List.replicate_succ]
            simp only [runOutFrom, List.foldl_nil, List.foldl_cons, stepOut]
            change runOutFrom .cs (List.replicate r .c) ≠ .dead
            rw [runOutFrom_replicate_c_cs]; simp
          · rw [runOutFrom_replicate_b_as _ _ hp]
            have hsub : 0 + n - p = 0 := by omega
            rw [hsub]
            obtain ⟨r, hr⟩ : ∃ r, k - (n + p) = r + 1 := ⟨k - (n + p) - 1, by omega⟩
            rw [hr, List.replicate_succ]
            simp only [runOutFrom, List.foldl_cons, stepOut]
            change runOutFrom .cs (List.replicate r .c) ≠ .dead
            rw [runOutFrom_replicate_c_cs]; simp
    · rw [take_const, runOut, runOutFrom_replicate_a]; simp
    · by_cases hkn : k ≤ n
      · rw [ωSequence.take_append_of_le_length k _ _ (by simp; omega), List.take_replicate,
          Nat.min_eq_left hkn, runOut, runOutFrom_replicate_a]
        simp
      · rw [take_append_gt _ _ (by simp; omega), take_const, List.length_replicate,
          runOut, runOutFrom_append, runOutFrom_replicate_a,
          runOutFrom_replicate_b_as _ _ (by omega)]
        simp
  · intro hok
    have hcs_tail : ∀ m, runOut (w.take m) = .cs →
        ∀ j ≥ m, w j = .c ∧ runOut (w.take (j + 1)) = .cs := by
      intro m hm j hj
      induction j, hj using Nat.le_induction with
      | base =>
        have hstep : runOut (w.take (m + 1)) = stepOut .cs (w m) := by
          rw [← ωSequence.concat_take_get, runOut_concat, hm]
        have hne := hok (m + 1)
        rw [hstep] at hne ⊢
        cases hw : w m <;> simp [hw, stepOut] at hne ⊢
      | succ k hk ih =>
        have hstep : runOut (w.take (k + 2)) = stepOut .cs (w (k + 1)) := by
          rw [← ωSequence.concat_take_get, runOut_concat, ih.2]
        have hne := hok (k + 2)
        rw [hstep] at hne ⊢
        cases hw : w (k + 1) <;> simp [hw, stepOut] at hne ⊢
    by_cases halla : ∀ k, w k = .a
    · right; left; ext k; exact halla k
    · push Not at halla
      classical
      obtain ⟨n, hn_ne, hlt_a⟩ : ∃ n, w n ≠ .a ∧ ∀ i < n, w i = .a :=
        ⟨Nat.find halla, Nat.find_spec halla, fun i hi ↦ of_not_not (Nat.find_min halla hi)⟩
      have htake_n : w.take n = List.replicate n .a := by
        apply List.ext_getElem (by simp [ωSequence.length_take])
        intro i hi _
        rw [ωSequence.take_get, List.getElem_replicate]
        exact hlt_a i (by simpa [ωSequence.length_take] using hi)
      have hrun_n : runOut (w.take n) = .as n := by
        rw [htake_n, runOut, runOutFrom_replicate_a]; simp
      cases hwn : w n with
      | a => exact (hn_ne hwn).elim
      | c =>
        have hstep : runOut (w.take (n + 1)) = stepOut (.as n) .c := by
          rw [← ωSequence.concat_take_get, runOut_concat, hrun_n, hwn]
        have hne := hok (n + 1)
        rw [hstep] at hne
        have hn0 : n = 0 := by cases n with | zero => rfl | succ m => simp [stepOut] at hne
        subst hn0
        have hcs1 : runOut (w.take 1) = .cs := by simpa [stepOut] using hstep
        left
        refine ⟨0, 0, le_rfl, ?_⟩
        ext j
        cases j with
        | zero => simpa using hwn
        | succ k => simpa using (hcs_tail 1 hcs1 (k + 1) (by omega)).1
      | b =>
        by_cases hallb : ∀ j ≥ n, w j = .b
        · right; right
          refine ⟨n, ?_⟩
          ext j
          by_cases hjn : j < n
          · rw [ωSequence.get_append_left j _ _ (by simp; omega), List.getElem_replicate]
            exact hlt_a j hjn
          · rw [ωSequence.get_append_right' (by simp; omega)]
            exact hallb j (by omega)
        · push Not at hallb
          obtain ⟨m, hm_ge, hm_ne, hm_min⟩ :
              ∃ m, m ≥ n ∧ w m ≠ .b ∧ ∀ j, n ≤ j → j < m → w j = .b :=
            ⟨Nat.find hallb, (Nat.find_spec hallb).1, (Nat.find_spec hallb).2,
              fun j hnj hjm ↦ by
                by_contra hne
                exact Nat.find_min hallb hjm ⟨hnj, hne⟩⟩
          have hm_gt : n < m := by
            rcases eq_or_lt_of_le hm_ge with rfl | hlt
            · exact (hm_ne hwn).elim
            · exact hlt
          let p := m - n
          have hp_pos : 1 ≤ p := by omega
          have htake_m : w.take m = List.replicate n .a ++ List.replicate p .b := by
            apply List.ext_getElem (by simp [ωSequence.length_take]; omega)
            intro i hi _
            have hi' : i < m := by simpa [ωSequence.length_take] using hi
            rw [ωSequence.take_get]
            by_cases hin : i < n
            · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
              exact hlt_a i hin
            · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
              exact hm_min i (by omega) hi'
          have hrun_m : runOut (w.take m) = .bs (n - p) := by
            rw [htake_m, runOut, runOutFrom_append, runOutFrom_replicate_a,
              runOutFrom_replicate_b_as _ _ hp_pos]
            simp
          have hstep : runOut (w.take (m + 1)) = stepOut (.bs (n - p)) (w m) := by
            rw [← ωSequence.concat_take_get, runOut_concat, hrun_m]
          have hne := hok (m + 1)
          rw [hstep] at hne
          cases hwm : w m with
          | a => simp [hwm, stepOut] at hne
          | b => exact (hm_ne hwm).elim
          | c =>
            have hnp : n ≤ p := by
              by_contra hlt
              obtain ⟨d, hd⟩ : ∃ d, n - p = d + 1 := ⟨n - p - 1, by omega⟩
              simp [hwm, hd, stepOut] at hne
            have hsub0 : n - p = 0 := by omega
            have hcs_m1 : runOut (w.take (m + 1)) = .cs := by
              simpa [hwm, hsub0, stepOut] using hstep
            left
            refine ⟨n, p, hnp, ?_⟩
            ext j
            by_cases hjn : j < n
            · rw [ωSequence.get_append_left j _ _ (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_replicate]
              exact hlt_a j hjn
            · by_cases hjm : j < m
              · rw [ωSequence.get_append_left j _ _ (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_replicate]
                exact hm_min j (by omega) hjm
              · rw [ωSequence.get_append_right' (by simp; omega)]
                rcases eq_or_lt_of_le (show m ≤ j by omega) with rfl | hjgt
                · exact hwm
                · exact (hcs_tail (m + 1) hcs_m1 j (by omega)).1

/-- `outbiddingObj` is a safety objective (`main.tex:652`). -/
theorem isSafety_outbiddingObj : outbiddingObj.IsSafety := by
  have heq : outbiddingObj = safeObj { u : List Color3 | runOut u = .dead } := by
    apply ωLanguage.mem_ext
    intro w
    rw [mem_outbiddingObj_iff_runOut, mem_safeObj]
    constructor
    · intro h i; exact h (i + 1)
    · intro h k
      cases k with
      | zero => simp [runOut, runOutFrom]
      | succ i => exact h i
  rw [heq]
  exact isSafety_safeObj _

private theorem leftQuotient_outbiddingObj (u : List Color3) :
    leftQuotient outbiddingObj u = langOf (runOut u) := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_leftQuotient, mem_outbiddingObj_iff_runOut, mem_langOf]
  constructor
  · intro h k
    have hne := h (u.length + k)
    rw [take_append_gt u w (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      runOut, runOutFrom_append] at hne
    exact hne
  · intro h k
    by_cases hku : k ≤ u.length
    · intro hdead
      have hdead_u : runOut u = .dead := by
        have hsplit : u = (u ++ω w).take k ++ u.drop k := by
          rw [ωSequence.take_append_of_le_length k u w hku, List.take_append_drop]
        rw [hsplit, runOut, runOutFrom_append]
        change runOutFrom (runOut ((u ++ω w).take k)) (u.drop k) = .dead
        rw [hdead, runOutFrom_dead]
      have h0 := h 0
      simp [runOutFrom, hdead_u] at h0
    · rw [take_append_gt u w (by omega), runOut, runOutFrom_append]
      exact h (k - u.length)

private theorem runOutFrom_bs_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (u : List Color3) :
    runOutFrom (.bs d₁) u = .dead → runOutFrom (.bs d₂) u = .dead := by
  induction u generalizing d₁ d₂ with
  | nil => intro hd; cases hd
  | cons x xs ih =>
    cases x with
    | a => intro _; exact runOutFrom_dead xs
    | b =>
      simp only [runOutFrom, List.foldl_cons, stepOut]
      exact ih (by omega)
    | c =>
      cases d₁ with
      | zero =>
        cases d₂ with
        | zero => exact id
        | succ _ => intro _; exact runOutFrom_dead xs
      | succ _ =>
        obtain ⟨d₂', rfl⟩ : ∃ d₂', d₂ = d₂' + 1 := ⟨d₂ - 1, by omega⟩
        intro _; exact runOutFrom_dead xs

private theorem runOutFrom_as_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (u : List Color3) :
    runOutFrom (.as n₁) u = .dead → runOutFrom (.as n₂) u = .dead := by
  induction u generalizing n₁ n₂ with
  | nil => intro hd; cases hd
  | cons x xs ih =>
    cases x with
    | a =>
      simp only [runOutFrom, List.foldl_cons, stepOut]
      exact ih (by omega)
    | b =>
      simp only [runOutFrom, List.foldl_cons, stepOut]
      exact runOutFrom_bs_mono (by omega) xs
    | c =>
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero => exact id
        | succ _ => intro _; exact runOutFrom_dead xs
      | succ _ =>
        obtain ⟨n₂', rfl⟩ : ∃ n₂', n₂ = n₂' + 1 := ⟨n₂ - 1, by omega⟩
        intro _; exact runOutFrom_dead xs

private theorem langOf_as_anti {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    langOf (.as n₂) ≤ langOf (.as n₁) :=
  fun _ hw k hdead ↦ (mem_langOf.1 hw k) (runOutFrom_as_mono h _ hdead)

private theorem langOf_bs_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    langOf (.bs d₂) ≤ langOf (.bs d₁) :=
  fun _ hw k hdead ↦ (mem_langOf.1 hw k) (runOutFrom_bs_mono h _ hdead)

private theorem langOf_dead : langOf .dead = ⊥ := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_langOf]
  simp only [ωLanguage.notMem_bot, iff_false, not_forall, not_not]
  exact ⟨0, rfl⟩

private theorem const_a_mem_langOf_as (n : ℕ) : ωSequence.const .a ∈ langOf (.as n) :=
  mem_langOf.2 fun k ↦ by rw [take_const, runOutFrom_replicate_a]; simp

private theorem const_b_mem_langOf_bs (d : ℕ) : ωSequence.const .b ∈ langOf (.bs d) :=
  mem_langOf.2 fun k ↦ by rw [take_const, runOutFrom_replicate_b_bs]; simp

private theorem const_c_mem_langOf_cs : ωSequence.const .c ∈ langOf .cs :=
  mem_langOf.2 fun k ↦ by rw [take_const, runOutFrom_replicate_c_cs]; simp

private theorem langOf_as_mem_residuals (n : ℕ) : langOf (.as n) ∈ residuals outbiddingObj := by
  refine mem_residuals_iff.2 ⟨?_, List.replicate n .a, ?_⟩
  · intro hbot
    have hmem := const_a_mem_langOf_as n
    rw [hbot] at hmem
    exact hmem
  · rw [leftQuotient_outbiddingObj, runOut, runOutFrom_replicate_a]; simp

private theorem langOf_bs_mem_residuals (d : ℕ) : langOf (.bs d) ∈ residuals outbiddingObj := by
  refine mem_residuals_iff.2 ⟨?_, List.replicate (d + 1) .a ++ [.b], ?_⟩
  · intro hbot
    have hmem := const_b_mem_langOf_bs d
    rw [hbot] at hmem
    exact hmem
  · rw [leftQuotient_outbiddingObj, runOut, runOutFrom_append, runOutFrom_replicate_a]
    simp [runOutFrom, stepOut]

private theorem langOf_cs_mem_residuals : langOf .cs ∈ residuals outbiddingObj := by
  refine mem_residuals_iff.2 ⟨?_, [.c], ?_⟩
  · intro hbot
    have hmem := const_c_mem_langOf_cs
    rw [hbot] at hmem
    exact hmem
  · rw [leftQuotient_outbiddingObj]; rfl

private theorem langOf_as_strictAnti : StrictAnti (fun n : ℕ ↦ langOf (.as n)) := by
  intro n₁ n₂ hlt
  refine lt_of_le_of_ne (langOf_as_anti (le_of_lt hlt)) ?_
  intro heq
  have heq' : langOf (.as n₂) = langOf (.as n₁) := heq
  let w : ωSequence Color3 := List.replicate n₁ .b ++ω ωSequence.const .c
  have hmem1 : w ∈ langOf (.as n₁) := by
    have hu : leftQuotient outbiddingObj (List.replicate n₁ .a) = langOf (.as n₁) := by
      rw [leftQuotient_outbiddingObj, runOut, runOutFrom_replicate_a]; simp
    rw [← hu, mem_leftQuotient, mem_outbiddingObj_iff]
    left
    refine ⟨n₁, n₁, le_rfl, ?_⟩
    rw [ωSequence.append_append_ωSequence]
  have hnot2 : w ∉ langOf (.as n₂) := by
    have hu : leftQuotient outbiddingObj (List.replicate n₂ .a) = langOf (.as n₂) := by
      rw [leftQuotient_outbiddingObj, runOut, runOutFrom_replicate_a]; simp
    rw [← hu, mem_leftQuotient, mem_outbiddingObj_iff_runOut]
    push Not
    refine ⟨n₂ + n₁ + 1, ?_⟩
    have htake : (List.replicate n₂ .a ++ω w).take (n₂ + n₁ + 1) =
        (List.replicate n₂ .a ++ List.replicate n₁ .b) ++ [.c] := by
      rw [← ωSequence.append_append_ωSequence, take_append_gt _ _ (by simp), take_const]
      simp
    rw [htake, runOut, runOutFrom_append, runOutFrom_append, runOutFrom_replicate_a]
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn1
    · obtain ⟨d, hd⟩ : ∃ d, n₂ = d + 1 := ⟨n₂ - 1, by omega⟩
      simp [hd, runOutFrom, stepOut]
    · rw [runOutFrom_replicate_b_as _ _ hn1, Nat.zero_add]
      obtain ⟨d, hd⟩ : ∃ d, n₂ - n₁ = d + 1 := ⟨n₂ - n₁ - 1, by omega⟩
      rw [hd]
      rfl
  exact hnot2 (heq' ▸ hmem1)

/-- **Section 5 (`main.tex:652`)**: `outbiddingObj` is non-regular (its residual set is
infinite). -/
theorem infinite_residuals_outbiddingObj : (residuals outbiddingObj).Infinite :=
  Set.infinite_of_injective_forall_mem langOf_as_strictAnti.injective langOf_as_mem_residuals

/-- **Section 5 (`main.tex:654`)**: the width of `(Res(outbiddingObj), ⊆)` is `3`. -/
theorem posetWidth_residuals_outbiddingObj : posetWidth (residuals outbiddingObj) = 3 := by
  apply le_antisymm
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, posetWidth_le_nat_iff]
    intro t hts hanti
    classical
    let tag : ωLanguage Color3 → Fin 3 := fun L ↦
      if ∃ n, L = langOf (.as n) then 0
      else if ∃ d, L = langOf (.bs d) then 1
      else 2
    have hclass : ∀ L ∈ residuals outbiddingObj,
        (∃ n, L = langOf (.as n)) ∨ (∃ d, L = langOf (.bs d)) ∨ L = langOf .cs := by
      intro L hL
      obtain ⟨hneL, u, hu⟩ := mem_residuals_iff.1 hL
      rw [leftQuotient_outbiddingObj] at hu
      cases hq : runOut u with
      | as n => left; exact ⟨n, by rw [hu, hq]⟩
      | bs d => right; left; exact ⟨d, by rw [hu, hq]⟩
      | cs => right; right; rw [hu, hq]
      | dead => exact absurd (by rw [hu, hq, langOf_dead]) hneL
    have hinj : Set.InjOn tag (t : Set (ωLanguage Color3)) := by
      intro L₁ hL₁ L₂ hL₂ htag
      by_contra hne
      by_cases ha1 : ∃ n, L₁ = langOf (.as n)
      · have h0 : tag L₁ = 0 := by simp [tag, ha1]
        rw [h0] at htag
        have ha2 : ∃ n, L₂ = langOf (.as n) := by
          by_contra hnot
          by_cases hb2 : ∃ d, L₂ = langOf (.bs d) <;> simp [tag, hnot, hb2] at htag
        obtain ⟨n₁, rfl⟩ := ha1
        obtain ⟨n₂, rfl⟩ := ha2
        rcases le_total n₁ n₂ with hle | hle
        · exact hanti hL₂ hL₁ (Ne.symm hne) (langOf_as_anti hle)
        · exact hanti hL₁ hL₂ hne (langOf_as_anti hle)
      · by_cases hb1 : ∃ d, L₁ = langOf (.bs d)
        · have h1 : tag L₁ = 1 := by simp [tag, ha1, hb1]
          rw [h1] at htag
          have hb2 : ∃ d, L₂ = langOf (.bs d) := by
            by_contra hnot
            by_cases ha2 : ∃ n, L₂ = langOf (.as n) <;> simp [tag, ha2, hnot] at htag
          obtain ⟨d₁, rfl⟩ := hb1
          obtain ⟨d₂, rfl⟩ := hb2
          rcases le_total d₁ d₂ with hle | hle
          · exact hanti hL₂ hL₁ (Ne.symm hne) (langOf_bs_anti hle)
          · exact hanti hL₁ hL₂ hne (langOf_bs_anti hle)
        · have hc1 : L₁ = langOf .cs := by
            rcases hclass L₁ (hts hL₁) with h | h | h
            · exact (ha1 h).elim
            · exact (hb1 h).elim
            · exact h
          have h2 : tag L₁ = 2 := by simp [tag, ha1, hb1]
          rw [h2] at htag
          have hc2 : L₂ = langOf .cs := by
            rcases hclass L₂ (hts hL₂) with ha2 | hb2 | hc2
            · simp [tag, ha2] at htag
            · by_cases ha2 : ∃ n, L₂ = langOf (.as n) <;> simp [tag, ha2, hb2] at htag
            · exact hc2
          exact hne (hc1.trans hc2.symm)
    calc
      t.card = (t.image tag).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := by simp
  · let L0 := langOf .cs
    let L1 := langOf (.as 2)
    let L2 := langOf (.bs 1)
    have h0_not_1 : ¬ L0 ≤ L1 := fun hle ↦ mem_langOf.1 (hle const_c_mem_langOf_cs) 1 rfl
    have h0_not_2 : ¬ L0 ≤ L2 := fun hle ↦ mem_langOf.1 (hle const_c_mem_langOf_cs) 1 rfl
    have h1_not_0 : ¬ L1 ≤ L0 := fun hle ↦ mem_langOf.1 (hle (const_a_mem_langOf_as 2)) 1 rfl
    have h1_not_2 : ¬ L1 ≤ L2 := fun hle ↦ mem_langOf.1 (hle (const_a_mem_langOf_as 2)) 1 rfl
    have h2_not_0 : ¬ L2 ≤ L0 := fun hle ↦ mem_langOf.1 (hle (const_b_mem_langOf_bs 1)) 1 rfl
    have h2_not_1 : ¬ L2 ≤ L1 := by
      intro hle
      let w : ωSequence Color3 := [.b] ++ω ωSequence.const .c
      have hw2 : w ∈ L2 := mem_langOf.2 fun k ↦ by
        cases k with
        | zero => simp [runOutFrom]
        | succ k =>
          change runOutFrom (.bs 1) (([Color3.b] ++ω ωSequence.const Color3.c).take (k + 1)) ≠ .dead
          rw [take_append_gt [Color3.b] _ (by simp), take_const, runOutFrom_append]
          simp only [List.length_singleton, Nat.add_sub_cancel]
          cases k with
          | zero => simp [runOutFrom, stepOut]
          | succ r =>
            rw [List.replicate_succ]
            simp only [runOutFrom, List.foldl_cons, stepOut]
            change runOutFrom .cs (List.replicate r .c) ≠ .dead
            rw [runOutFrom_replicate_c_cs]; simp
      have h2 := mem_langOf.1 (hle hw2) 2
      have htake2 : w.take 2 = [.b, .c] := by
        change ([Color3.b] ++ω ωSequence.const Color3.c).take 2 = [.b, .c]
        rw [take_append_gt [Color3.b] _ (by simp), take_const]; rfl
      rw [htake2] at h2
      exact h2 rfl
    have h01 : L0 ≠ L1 := fun h ↦ h0_not_1 (le_of_eq h)
    have h02 : L0 ≠ L2 := fun h ↦ h0_not_2 (le_of_eq h)
    have h12 : L1 ≠ L2 := fun h ↦ h1_not_2 (le_of_eq h)
    have hsub : ({L0, L1, L2} : Set (ωLanguage Color3)) ⊆ residuals outbiddingObj := by
      intro L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl
      · exact langOf_cs_mem_residuals
      · exact langOf_as_mem_residuals 2
      · exact langOf_bs_mem_residuals 1
    have hanti : IsAntichain (· ≤ ·) ({L0, L1, L2} : Set (ωLanguage Color3)) := by
      intro x hx y hy hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact h0_not_1
      · exact h0_not_2
      · exact h1_not_0
      · exact (hne rfl).elim
      · exact h1_not_2
      · exact h2_not_0
      · exact h2_not_1
      · exact (hne rfl).elim
    have hcard : ({L0, L1, L2} : Set (ωLanguage Color3)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [h01, h02]), Set.encard_pair h12]
      norm_num
    exact hcard ▸ encard_le_posetWidth hsub hanti

/-! #### Direct Finite-Degree Lower-Bound Arena (`memFD(outbiddingObj) = 3`) -/

private inductive OutLbV : Type
  | v0 | a1 | a2 | mid | u0 | u1 | u2
  deriving DecidableEq

private inductive OutLbE : Type
  | eC | eA1 | eA2 | eA2_b | eB | f0 | f1 | f2 | l0 | l1 | l2
  deriving DecidableEq

private instance : Fintype OutLbE where
  elems := {.eC, .eA1, .eA2, .eA2_b, .eB, .f0, .f1, .f2, .l0, .l1, .l2}
  complete e := by cases e <;> simp

/-- **Section 5 (`main.tex:726`)**: the finite-degree memory requirement of the outbidding
objective is `memFD(outbiddingObj) = 3`. -/
theorem memFD_outbiddingObj : memFD.{0, v} outbiddingObj = 3 := by
  apply le_antisymm
  · rw [← posetWidth_residuals_outbiddingObj]
    exact memFD_le_posetWidth isSafety_outbiddingObj
  · let 𝒜 : Arena.{0, v} Color3 :=
      { V := ULift.{v} OutLbV
        E := ULift.{v} OutLbE
        src := fun e ↦ match e.down with
          | .eC | .eA1 => ⟨.v0⟩
          | .eA2 | .eA2_b => ⟨.a1⟩
          | .eB => ⟨.a2⟩
          | .f0 | .f1 | .f2 => ⟨.mid⟩
          | .l0 => ⟨.u0⟩
          | .l1 => ⟨.u1⟩
          | .l2 => ⟨.u2⟩
        tgt := fun e ↦ match e.down with
          | .eC | .eA2 | .eB => ⟨.mid⟩
          | .eA1 => ⟨.a1⟩
          | .eA2_b => ⟨.a2⟩
          | .f0 => ⟨.u0⟩
          | .f1 => ⟨.u1⟩
          | .f2 => ⟨.u2⟩
          | .l0 => ⟨.u0⟩
          | .l1 => ⟨.u1⟩
          | .l2 => ⟨.u2⟩
        eveVertices := { x | x.down = .mid }
        color := fun e ↦ match e.down with
          | .eC | .f0 | .l0 | .l2 => .c
          | .eA1 | .eA2 | .eA2_b | .f1 | .l1 => .a
          | .eB | .f2 => .b
        noDeadEnd := fun x ↦ by
          rcases x with ⟨x⟩
          cases x with
          | v0 => exact ⟨⟨.eC⟩, rfl⟩
          | a1 => exact ⟨⟨.eA2⟩, rfl⟩
          | a2 => exact ⟨⟨.eB⟩, rfl⟩
          | mid => exact ⟨⟨.f0⟩, rfl⟩
          | u0 => exact ⟨⟨.l0⟩, rfl⟩
          | u1 => exact ⟨⟨.l1⟩, rfl⟩
          | u2 => exact ⟨⟨.l2⟩, rfl⟩ }
    have hfd : 𝒜.FiniteDegree := Arena.finiteDegree_iff.2 fun _ ↦ by
      have : Finite (ULift.{v} OutLbE) := Finite.of_equiv OutLbE Equiv.ulift.symm
      exact Set.toFinite _
    have hwin : EveWins 𝒜 outbiddingObj ⟨.v0⟩ := by
      let σ : EveStrategy 𝒜 :=
        { next := fun h x ↦ match x.down with
            | .mid => match h.length with | 1 => ⟨.f0⟩ | 2 => ⟨.f1⟩ | _ => ⟨.f2⟩
            | .v0 => ⟨.eC⟩ | .a1 => ⟨.eA2⟩ | .a2 => ⟨.eB⟩
            | .u0 => ⟨.l0⟩ | .u1 => ⟨.l1⟩ | .u2 => ⟨.l2⟩
          src_next := fun h x hx ↦ by
            rcases x with ⟨x⟩; have hx' : x = .mid := hx; subst hx'
            cases h.length with
            | zero => rfl
            | succ n => cases n with | zero => rfl | succ m => cases m <;> rfl }
      refine eveWins_iff.2 ⟨σ, (isWinning_iff_consistent).2 fun π hπ ↦ ?_⟩
      have hloop : ∀ (k : ℕ) (e : OutLbE),
          (e = .l0 ∨ e = .l1 ∨ e = .l2) → π k = ⟨e⟩ → ∀ j ≥ k, π j = ⟨e⟩ := by
        intro k e he hke j hj
        induction j, hj using Nat.le_induction with
        | base => exact hke
        | succ m hm ih =>
          have hsrc := hπ.isPlayFrom.src_succ m
          rw [ih] at hsrc
          rcases hnext : π (m + 1) with ⟨en⟩
          rw [hnext] at hsrc
          rcases he with rfl | rfl | rfl <;> (cases en <;> simp [𝒜] at hsrc ⊢)
      have h0src := hπ.isPlayFrom.src_zero
      rcases h0 : π 0 with ⟨e0⟩
      rw [h0] at h0src
      cases e0 with
      | eC =>
        have h1src : 𝒜.src (π 1) = ⟨.mid⟩ := by rw [hπ.isPlayFrom.src_succ 0, h0]
        have h1 : π 1 = ⟨.f0⟩ := by
          have hs := hπ.step_eve 1 (by rw [h1src, Arena.isEve_iff]; rfl)
          rw [h1src] at hs; simpa [σ, ωSequence.length_take] using hs
        have h2 : π 2 = ⟨.l0⟩ := by
          have h2src : 𝒜.src (π 2) = ⟨.u0⟩ := by rw [hπ.isPlayFrom.src_succ 1, h1]
          rcases h2' : π 2 with ⟨e2⟩; rw [h2'] at h2src
          cases e2 <;> simp [𝒜] at h2src ⊢
        rw [mem_outbiddingObj_iff]; left; refine ⟨0, 0, le_rfl, ?_⟩
        ext k
        match k with
        | 0 => simp [h0, 𝒜]
        | 1 => simp [h1, 𝒜]
        | n + 2 => simp [hloop 2 .l0 (Or.inl rfl) h2 (n + 2) (by omega), 𝒜]
      | eA1 =>
        have h1src : 𝒜.src (π 1) = ⟨.a1⟩ := by rw [hπ.isPlayFrom.src_succ 0, h0]
        rcases h1 : π 1 with ⟨e1⟩
        rw [h1] at h1src
        cases e1 with
        | eA2 =>
          have h2src : 𝒜.src (π 2) = ⟨.mid⟩ := by rw [hπ.isPlayFrom.src_succ 1, h1]
          have h2 : π 2 = ⟨.f1⟩ := by
            have hs := hπ.step_eve 2 (by rw [h2src, Arena.isEve_iff]; rfl)
            rw [h2src] at hs; simpa [σ, ωSequence.length_take] using hs
          have h3 : π 3 = ⟨.l1⟩ := by
            have h3src : 𝒜.src (π 3) = ⟨.u1⟩ := by rw [hπ.isPlayFrom.src_succ 2, h2]
            rcases h3' : π 3 with ⟨e3⟩; rw [h3'] at h3src
            cases e3 <;> simp [𝒜] at h3src ⊢
          rw [mem_outbiddingObj_iff]; right; left
          ext k
          match k with
          | 0 => simp [h0, 𝒜]
          | 1 => simp [h1, 𝒜]
          | 2 => simp [h2, 𝒜]
          | n + 3 =>
            simp [hloop 3 .l1 (Or.inr (Or.inl rfl)) h3 (n + 3) (by omega), 𝒜]
        | eA2_b =>
          have h2 : π 2 = ⟨.eB⟩ := by
            have h2src : 𝒜.src (π 2) = ⟨.a2⟩ := by rw [hπ.isPlayFrom.src_succ 1, h1]
            rcases h2' : π 2 with ⟨e2⟩; rw [h2'] at h2src
            cases e2 <;> simp [𝒜] at h2src ⊢
          have h3src : 𝒜.src (π 3) = ⟨.mid⟩ := by rw [hπ.isPlayFrom.src_succ 2, h2]
          have h3 : π 3 = ⟨.f2⟩ := by
            have hs := hπ.step_eve 3 (by rw [h3src, Arena.isEve_iff]; rfl)
            rw [h3src] at hs; simpa [σ, ωSequence.length_take] using hs
          have h4 : π 4 = ⟨.l2⟩ := by
            have h4src : 𝒜.src (π 4) = ⟨.u2⟩ := by rw [hπ.isPlayFrom.src_succ 3, h3]
            rcases h4' : π 4 with ⟨e4⟩; rw [h4'] at h4src
            cases e4 <;> simp [𝒜] at h4src ⊢
          rw [mem_outbiddingObj_iff]; left; refine ⟨2, 2, le_rfl, ?_⟩
          ext k
          match k with
          | 0 => simp [h0, 𝒜]
          | 1 => simp [h1, 𝒜]; rfl
          | 2 => simp [h2, 𝒜]; rfl
          | 3 => simp [h3, 𝒜]; rfl
          | n + 4 =>
            rw [ωSequence.get_append_right' (by simp)]
            simp [hloop 4 .l2 (Or.inr (Or.inr rfl)) h4 (n + 4) (by omega), 𝒜]
        | eC | eA1 | eB | f0 | f1 | f2 | l0 | l1 | l2 => simp [𝒜] at h1src
      | eA2 | eA2_b | eB | f0 | f1 | f2 | l0 | l1 | l2 => simp [𝒜] at h0src
    have hge : (3 : ℕ∞) ≤ gameMem 𝒜 outbiddingObj ⟨.v0⟩ := by
      rw [le_gameMem_iff]
      intro ℳ ν hν
      let p0 : List 𝒜.E := [⟨.eC⟩]
      let p1 : List 𝒜.E := [⟨.eA1⟩, ⟨.eA2⟩]
      let p2 : List 𝒜.E := [⟨.eA1⟩, ⟨.eA2_b⟩, ⟨.eB⟩]
      have hplay_win : ∀ (p : List 𝒜.E), (p = p0 ∨ p = p1 ∨ p = p2) →
          ∀ (ef el : OutLbE),
            ν.nextMove ⟨.mid⟩ (ℳ.updateStar p) = ⟨ef⟩ →
            𝒜.src ⟨ef⟩ = ⟨.mid⟩ → 𝒜.tgt ⟨ef⟩ = 𝒜.src ⟨el⟩ →
            𝒜.tgt ⟨el⟩ = 𝒜.src ⟨el⟩ → ¬ 𝒜.isEve (𝒜.src ⟨el⟩) →
            (p ++ [(⟨ef⟩ : 𝒜.E)]).map 𝒜.color ++ω ωSequence.const (𝒜.color ⟨el⟩) ∈
              outbiddingObj := by
        intro p hp ef el hef hsrc_ef htgt_ef hloop_el hnot_eve
        let π : ωSequence 𝒜.E := (p ++ [⟨ef⟩]) ++ω ωSequence.const ⟨el⟩
        have hcons : PlayConsistentWith 𝒜 ⟨.v0⟩ ν.toEveStrategy π := by
          refine playConsistentWith_iff.2 ⟨Arena.isPlayFrom_iff.2 ⟨?_, ?_⟩, ?_⟩
          · rcases hp with rfl | rfl | rfl <;> rfl
          · intro k
            rcases hp with rfl | rfl | rfl
            · match k with
              | 0 => exact hsrc_ef
              | 1 => exact htgt_ef.symm
              | n + 2 => exact hloop_el.symm
            · match k with
              | 0 => rfl
              | 1 => exact hsrc_ef
              | 2 => exact htgt_ef.symm
              | n + 3 => exact hloop_el.symm
            · match k with
              | 0 => rfl
              | 1 => rfl
              | 2 => exact hsrc_ef
              | 3 => exact htgt_ef.symm
              | n + 4 => exact hloop_el.symm
          · intro k hk
            rcases hp with rfl | rfl | rfl
            · match k with
              | 0 => simp [π, p0, 𝒜, Arena.isEve_iff] at hk
              | 1 =>
                rw [MemoryStrategy.toEveStrategy_next]
                have htake : π.take 1 = p0 := by
                  rw [ωSequence.take_append_of_le_length 1 _ _ (by simp [p0])]; rfl
                change (⟨ef⟩ : 𝒜.E) = ν.nextMove (𝒜.src ⟨ef⟩) (ℳ.updateStar (π.take 1))
                rw [htake, hsrc_ef, hef]
              | n + 2 => exact absurd hk hnot_eve
            · match k with
              | 0 => change 𝒜.isEve (𝒜.src ⟨.eA1⟩) at hk; simp [𝒜, Arena.isEve_iff] at hk
              | 1 => change 𝒜.isEve (𝒜.src ⟨.eA2⟩) at hk; simp [𝒜, Arena.isEve_iff] at hk
              | 2 =>
                rw [MemoryStrategy.toEveStrategy_next]
                have htake : π.take 2 = p1 := by
                  rw [ωSequence.take_append_of_le_length 2 _ _ (by simp [p1])]; rfl
                change (⟨ef⟩ : 𝒜.E) = ν.nextMove (𝒜.src ⟨ef⟩) (ℳ.updateStar (π.take 2))
                rw [htake, hsrc_ef, hef]
              | n + 3 => exact absurd hk hnot_eve
            · match k with
              | 0 => change 𝒜.isEve (𝒜.src ⟨.eA1⟩) at hk; simp [𝒜, Arena.isEve_iff] at hk
              | 1 => change 𝒜.isEve (𝒜.src ⟨.eA2_b⟩) at hk; simp [𝒜, Arena.isEve_iff] at hk
              | 2 => change 𝒜.isEve (𝒜.src ⟨.eB⟩) at hk; simp [𝒜, Arena.isEve_iff] at hk
              | 3 =>
                rw [MemoryStrategy.toEveStrategy_next]
                have htake : π.take 3 = p2 := by
                  rw [ωSequence.take_append_of_le_length 3 _ _ (by simp [p2])]; rfl
                change (⟨ef⟩ : 𝒜.E) = ν.nextMove (𝒜.src ⟨ef⟩) (ℳ.updateStar (π.take 3))
                rw [htake, hsrc_ef, hef]
              | n + 4 => exact absurd hk hnot_eve
        have hw := (isWinning_iff_consistent.1 hν) π hcons
        simpa [π, ωSequence.map_append_ωSequence, ωSequence.map_cons, ωSequence.map_const] using hw
      have hm_eq : ∀ (p : List 𝒜.E), (p = p0 ∨ p = p1 ∨ p = p2) →
          (ν.nextMove ⟨.mid⟩ (ℳ.updateStar p) = ⟨.f0⟩ ∧
            (p ++ [(⟨.f0⟩ : 𝒜.E)]).map 𝒜.color ++ω ωSequence.const .c ∈ outbiddingObj) ∨
          (ν.nextMove ⟨.mid⟩ (ℳ.updateStar p) = ⟨.f1⟩ ∧
            (p ++ [(⟨.f1⟩ : 𝒜.E)]).map 𝒜.color ++ω ωSequence.const .a ∈ outbiddingObj) ∨
          (ν.nextMove ⟨.mid⟩ (ℳ.updateStar p) = ⟨.f2⟩ ∧
            (p ++ [(⟨.f2⟩ : 𝒜.E)]).map 𝒜.color ++ω ωSequence.const .c ∈ outbiddingObj) := by
        intro p hp
        have hsrc := ν.src_nextMove ⟨.mid⟩ (ℳ.updateStar p) rfl
        rcases he : ν.nextMove ⟨.mid⟩ (ℳ.updateStar p) with ⟨em⟩
        rw [he] at hsrc
        cases em with
        | f0 =>
          exact Or.inl ⟨rfl, hplay_win p hp .f0 .l0 he rfl rfl rfl (by simp [𝒜, Arena.isEve_iff])⟩
        | f1 =>
          exact Or.inr (Or.inl ⟨rfl,
            hplay_win p hp .f1 .l1 he rfl rfl rfl (by simp [𝒜, Arena.isEve_iff])⟩)
        | f2 =>
          exact Or.inr (Or.inr ⟨rfl,
            hplay_win p hp .f2 .l2 he rfl rfl rfl (by simp [𝒜, Arena.isEve_iff])⟩)
        | eC | eA1 | eA2 | eA2_b | eB | l0 | l1 | l2 => simp [𝒜] at hsrc
      have hm0 : ν.nextMove ⟨.mid⟩ (ℳ.updateStar p0) = ⟨.f0⟩ := by
        rcases hm_eq p0 (Or.inl rfl) with ⟨h, _⟩ | ⟨_, hw⟩ | ⟨_, hw⟩
        · exact h
        · exfalso
          have h2 := (mem_outbiddingObj_iff_runOut.1 hw) 2
          rw [ωSequence.take_append_of_le_length 2 _ _ (by simp [p0])] at h2
          exact h2 rfl
        · exfalso
          have h2 := (mem_outbiddingObj_iff_runOut.1 hw) 2
          rw [ωSequence.take_append_of_le_length 2 _ _ (by simp [p0])] at h2
          exact h2 rfl
      have hm1 : ν.nextMove ⟨.mid⟩ (ℳ.updateStar p1) = ⟨.f1⟩ := by
        rcases hm_eq p1 (Or.inr (Or.inl rfl)) with ⟨_, hw⟩ | ⟨h, _⟩ | ⟨_, hw⟩
        · exfalso
          have h3 := (mem_outbiddingObj_iff_runOut.1 hw) 3
          rw [ωSequence.take_append_of_le_length 3 _ _ (by simp [p1])] at h3
          exact h3 rfl
        · exact h
        · exfalso
          have h4 := (mem_outbiddingObj_iff_runOut.1 hw) 4
          rw [take_append_gt _ _ (by simp [p1]), take_const] at h4
          exact h4 rfl
      have hm2 : ν.nextMove ⟨.mid⟩ (ℳ.updateStar p2) = ⟨.f2⟩ := by
        rcases hm_eq p2 (Or.inr (Or.inr rfl)) with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨h, _⟩
        · exfalso
          have h4 := (mem_outbiddingObj_iff_runOut.1 hw) 4
          rw [ωSequence.take_append_of_le_length 4 _ _ (by simp [p2])] at h4
          exact h4 rfl
        · exfalso
          have h4 := (mem_outbiddingObj_iff_runOut.1 hw) 4
          rw [ωSequence.take_append_of_le_length 4 _ _ (by simp [p2])] at h4
          exact h4 rfl
        · exact h
      have h01 : ℳ.updateStar p0 ≠ ℳ.updateStar p1 := fun h ↦ by
        have := hm0.symm.trans ((congrArg (ν.nextMove ⟨.mid⟩) h).trans hm1); cases this
      have h02 : ℳ.updateStar p0 ≠ ℳ.updateStar p2 := fun h ↦ by
        have := hm0.symm.trans ((congrArg (ν.nextMove ⟨.mid⟩) h).trans hm2); cases this
      have h12 : ℳ.updateStar p1 ≠ ℳ.updateStar p2 := fun h ↦ by
        have := hm1.symm.trans ((congrArg (ν.nextMove ⟨.mid⟩) h).trans hm2); cases this
      have hinj : Function.Injective ![ℳ.updateStar p0, ℳ.updateStar p1, ℳ.updateStar p2] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      calc
        (3 : ℕ∞) = ENat.card (Fin 3) := by simp
        _ ≤ ENat.card ℳ.State := ENat.card_le_card_of_injective hinj
    exact hge.trans (gameMem_le_memFD 𝒜 hfd ⟨.v0⟩ hwin)

/-! #### Figure 4 (`fig:infinite_memory`): Infinite-Degree Game Requiring Infinite Memory -/

private inductive OutInfV : Type
  | v0
  | mid
  | bStep (p j : ℕ)
  | vEnd (p : ℕ)
  deriving DecidableEq

private inductive OutInfE : Type
  | loopA
  | toMid
  | startB (p : ℕ)
  | nextB (p j : ℕ)
  | loopC (p : ℕ)
  deriving DecidableEq

/-- **Section 5, Figure 4 (`main.tex:727-765`)**: there exists an (infinite-degree) outbidding
game where Eve has a winning strategy, yet every winning memory strategy requires infinite
memory. -/
theorem exists_outbidding_infinite_memory :
    ∃ (𝒜 : Arena.{0, v} Color3) (v₀ : 𝒜.V),
      EveWins 𝒜 outbiddingObj v₀ ∧
      ∀ (ℳ : Memory 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
        ν.toEveStrategy.IsWinning outbiddingObj v₀ → ENat.card ℳ.State = ⊤ := by
  let 𝒜 : Arena.{0, v} Color3 :=
    { V := ULift.{v} OutInfV
      E := ULift.{v} OutInfE
      src := fun e ↦ match e.down with
        | .loopA | .toMid => ⟨.v0⟩
        | .startB _ => ⟨.mid⟩
        | .nextB p j => ⟨.bStep p j⟩
        | .loopC p => ⟨.vEnd p⟩
      tgt := fun e ↦ match e.down with
        | .loopA => ⟨.v0⟩
        | .toMid => ⟨.mid⟩
        | .startB p => if p = 0 then ⟨.vEnd 0⟩ else ⟨.bStep p 0⟩
        | .nextB p j => if j + 1 < p then ⟨.bStep p (j + 1)⟩ else ⟨.vEnd p⟩
        | .loopC p => ⟨.vEnd p⟩
      eveVertices := { x | x.down = .mid }
      color := fun e ↦ match e.down with
        | .loopA | .toMid => .a
        | .startB _ | .nextB _ _ => .b
        | .loopC _ => .c
      noDeadEnd := fun x ↦ by
        rcases x with ⟨x⟩
        cases x with
        | v0 => exact ⟨⟨.loopA⟩, rfl⟩
        | mid => exact ⟨⟨.startB 0⟩, rfl⟩
        | bStep p j => exact ⟨⟨.nextB p j⟩, rfl⟩
        | vEnd p => exact ⟨⟨.loopC p⟩, rfl⟩ }
  refine ⟨𝒜, ⟨.v0⟩, ?_, ?_⟩
  · let σ : EveStrategy 𝒜 :=
      { next := fun h x ↦ match x.down with
          | .mid => ⟨.startB (h.length - 1)⟩
          | .v0 => ⟨.loopA⟩
          | .bStep p j => ⟨.nextB p j⟩
          | .vEnd p => ⟨.loopC p⟩
        src_next := fun _ x hx ↦ by
          rcases x with ⟨x⟩; have hx' : x = .mid := hx; subst hx'; rfl }
    refine eveWins_iff.2 ⟨σ, (isWinning_iff_consistent).2 fun π hπ ↦ ?_⟩
    by_cases hall : ∀ k, π k = ⟨.loopA⟩
    · rw [mem_outbiddingObj_iff]; right; left
      ext k; simp [hall k, 𝒜]
    · push Not at hall
      classical
      obtain ⟨n, hn_ne, hlt_loop⟩ : ∃ n, π n ≠ ⟨.loopA⟩ ∧ ∀ i < n, π i = ⟨.loopA⟩ :=
        ⟨Nat.find hall, Nat.find_spec hall, fun i hi ↦ of_not_not (Nat.find_min hall hi)⟩
      have hn_src : 𝒜.src (π n) = ⟨.v0⟩ := by
        cases n with
        | zero => exact hπ.isPlayFrom.src_zero
        | succ m => rw [hπ.isPlayFrom.src_succ m, hlt_loop m (by omega)]
      have hn_eq : π n = ⟨.toMid⟩ := by
        rcases h : π n with ⟨en⟩; rw [h] at hn_src hn_ne
        cases en with
        | loopA => exact (hn_ne rfl).elim
        | toMid => rfl
        | startB _ | nextB _ _ | loopC _ => simp [𝒜] at hn_src
      have hmid_src : 𝒜.src (π (n + 1)) = ⟨.mid⟩ := by rw [hπ.isPlayFrom.src_succ n, hn_eq]
      have hstart : π (n + 1) = ⟨.startB n⟩ := by
        have hs := hπ.step_eve (n + 1) (by rw [hmid_src, Arena.isEve_iff]; rfl)
        rw [hmid_src] at hs; simpa [σ, ωSequence.length_take] using hs
      have hb_chain : ∀ j < n, π (n + 2 + j) = ⟨.nextB n j⟩ := by
        intro j hj
        induction j with
        | zero =>
          have hsrc : 𝒜.src (π (n + 2)) = ⟨.bStep n 0⟩ := by
            rw [hπ.isPlayFrom.src_succ (n + 1), hstart]
            have hn0 : n ≠ 0 := by omega
            simp [𝒜, hn0]
          rcases h : π (n + 2) with ⟨e⟩; rw [h] at hsrc
          cases e with
          | nextB p' j' => simpa [𝒜] using hsrc
          | loopA | toMid | startB _ | loopC _ => simp [𝒜] at hsrc
        | succ j ih =>
          have hprev := ih (by omega)
          have hsrc : 𝒜.src (π (n + 2 + (j + 1))) = ⟨.bStep n (j + 1)⟩ := by
            rw [show n + 2 + (j + 1) = (n + 2 + j) + 1 by omega,
              hπ.isPlayFrom.src_succ (n + 2 + j), hprev]
            simp [𝒜, hj]
          rcases h : π (n + 2 + (j + 1)) with ⟨e⟩; rw [h] at hsrc
          cases e with
          | nextB p' j' => simpa [𝒜] using hsrc
          | loopA | toMid | startB _ | loopC _ => simp [𝒜] at hsrc
      have hc_start : π (2 * n + 2) = ⟨.loopC n⟩ := by
        have hsrc : 𝒜.src (π (2 * n + 2)) = ⟨.vEnd n⟩ := by
          cases n with
          | zero => rw [show 2 * 0 + 2 = 1 + 1 by omega, hπ.isPlayFrom.src_succ 1, hstart]; simp [𝒜]
          | succ m =>
            have hlast := hb_chain m (by omega)
            rw [show 2 * (m + 1) + 2 = (m + 1 + 2 + m) + 1 by omega,
              hπ.isPlayFrom.src_succ (m + 1 + 2 + m), hlast]
            simp [𝒜]
        rcases h : π (2 * n + 2) with ⟨e⟩; rw [h] at hsrc
        cases e with
        | loopC p' => simpa [𝒜] using hsrc
        | loopA | toMid | startB _ | nextB _ _ => simp [𝒜] at hsrc
      have hc_chain : ∀ k ≥ 2 * n + 2, π k = ⟨.loopC n⟩ := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hc_start
        | succ m hm ih =>
          have hsrc : 𝒜.src (π (m + 1)) = ⟨.vEnd n⟩ := by rw [hπ.isPlayFrom.src_succ m, ih]
          rcases h : π (m + 1) with ⟨e⟩; rw [h] at hsrc
          cases e with
          | loopC p' => simpa [𝒜] using hsrc
          | loopA | toMid | startB _ | nextB _ _ => simp [𝒜] at hsrc
      rw [mem_outbiddingObj_iff]; left
      refine ⟨n + 1, n + 1, le_rfl, ?_⟩
      ext k
      by_cases hk1 : k ≤ n
      · rw [ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · simp [hn_eq, 𝒜]
        · simp [hlt_loop k hlt, 𝒜]
      · by_cases hk2 : k < 2 * n + 2
        · rw [ωSequence.get_append_left k _ _ (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_replicate]
          rcases eq_or_lt_of_le (show n + 1 ≤ k by omega) with rfl | hgt
          · simp [hstart, 𝒜]
          · have hk' : π k = ⟨.nextB n (k - (n + 2))⟩ := by
              have h := hb_chain (k - (n + 2)) (by omega)
              rwa [show n + 2 + (k - (n + 2)) = k by omega] at h
            simp [hk', 𝒜]
        · rw [ωSequence.get_append_right' (by simp; omega)]
          simp [hc_chain k (by omega), 𝒜]
  · intro ℳ ν hν
    by_contra hne_top
    have : Finite ℳ.State := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      exact hne_top ENat.card_eq_top_of_infinite
    classical
    let chosenP : ℳ.State → ℕ := fun st ↦
      match (ν.nextMove ⟨.mid⟩ st).down with | .startB p => p | _ => 0
    have hchosen_eq : ∀ st, ν.nextMove ⟨.mid⟩ st = ⟨.startB (chosenP st)⟩ := by
      intro st
      have hsrc := ν.src_nextMove ⟨.mid⟩ st rfl
      rcases h : ν.nextMove ⟨.mid⟩ st with ⟨e⟩; rw [h] at hsrc
      cases e with
      | startB p => simp [chosenP, h]
      | loopA | toMid | nextB _ _ | loopC _ => simp [𝒜] at hsrc
    let F : Finset ℳ.State := Set.Finite.toFinset Set.finite_univ
    let P : ℕ := F.sup chosenP
    let pref : List 𝒜.E := List.replicate (P + 1) ⟨.loopA⟩ ++ [⟨.toMid⟩]
    let p : ℕ := chosenP (ℳ.updateStar pref)
    have hp_le : p ≤ P := Finset.le_sup (f := chosenP) (by simp [F])
    let bPath : List 𝒜.E := ⟨.startB p⟩ :: List.ofFn (fun j : Fin p ↦ ⟨.nextB p j.1⟩)
    let π : ωSequence 𝒜.E := (pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩
    have hpref_len : pref.length = P + 2 := by simp [pref]
    have hb_len : bPath.length = p + 1 := by simp [bPath]
    have hget_lt_pref : ∀ i < P + 1, π i = ⟨.loopA⟩ := fun i hi ↦ by
      change ((pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩) i = ⟨.loopA⟩
      rw [ωSequence.get_append_left i _ _ (by simp [hpref_len, hb_len]; omega),
        List.getElem_append_left (by simp [hpref_len]; omega),
        List.getElem_append_left (by simp; omega)]
      simp
    have hget_toMid : π (P + 1) = ⟨.toMid⟩ := by
      change ((pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩) (P + 1) = ⟨.toMid⟩
      rw [ωSequence.get_append_left (P + 1) _ _ (by simp [hpref_len, hb_len]; omega),
        List.getElem_append_left (by simp [hpref_len]),
        List.getElem_append_right (by simp)]
      simp
    have hget_startB : π (P + 2) = ⟨.startB p⟩ := by
      change ((pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩) (P + 2) = ⟨.startB p⟩
      rw [ωSequence.get_append_left (P + 2) _ _ (by simp [hpref_len, hb_len]),
        List.getElem_append_right (by simp [hpref_len])]
      simp [hpref_len, bPath]
    have hget_nextB : ∀ j < p, π (P + 3 + j) = ⟨.nextB p j⟩ := fun j hj ↦ by
      change ((pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩) (P + 3 + j) = ⟨.nextB p j⟩
      rw [ωSequence.get_append_left (P + 3 + j) _ _ (by simp [hpref_len, hb_len]; omega),
        List.getElem_append_right (by simp [hpref_len]; omega)]
      have hidx : P + 3 + j - pref.length = j + 1 := by omega
      simp [hidx, bPath]
    have hget_loopC : ∀ j ≥ P + 3 + p, π j = ⟨.loopC p⟩ := fun j hj ↦ by
      change ((pref ++ bPath) ++ω ωSequence.const ⟨.loopC p⟩) j = ⟨.loopC p⟩
      rw [ωSequence.get_append_right' (by simp [hpref_len, hb_len]; omega)]; rfl
    have hcons : PlayConsistentWith 𝒜 ⟨.v0⟩ ν.toEveStrategy π := by
      refine playConsistentWith_iff.2 ⟨Arena.isPlayFrom_iff.2 ⟨?_, ?_⟩, ?_⟩
      · rw [hget_lt_pref 0 (by omega)]
      · intro k
        by_cases h1 : k < P + 1
        · rw [hget_lt_pref k h1]
          rcases eq_or_lt_of_le (show k + 1 ≤ P + 1 by omega) with hk1 | hk1
          · rw [hk1, hget_toMid]
          · rw [hget_lt_pref (k + 1) hk1]
        · by_cases h2 : k = P + 1
          · subst h2; rw [hget_toMid, hget_startB]
          · by_cases h3 : k = P + 2
            · subst h3; rw [hget_startB]
              rcases Nat.eq_zero_or_pos p with hp0 | hppos
              · rw [show P + 2 + 1 = P + 3 by omega, hget_loopC (P + 3) (by omega)]
                simp [𝒜, hp0]
              · rw [show P + 2 + 1 = P + 3 + 0 by omega, hget_nextB 0 hppos]
                have hpne : p ≠ 0 := by omega
                simp [𝒜, hpne]
            · by_cases h4 : k < P + 3 + p
              · obtain ⟨j, hjlt, hjk⟩ : ∃ j < p, k = P + 3 + j :=
                  ⟨k - (P + 3), by omega, by omega⟩
                subst hjk
                rw [hget_nextB j hjlt]
                rcases Nat.lt_or_ge (j + 1) p with hj1 | hj1
                · rw [show P + 3 + j + 1 = P + 3 + (j + 1) by omega, hget_nextB (j + 1) hj1]
                  simp [𝒜, hj1]
                · rw [hget_loopC (P + 3 + j + 1) (by omega)]
                  simp [𝒜, not_lt.2 hj1]
              · rw [hget_loopC k (by omega), hget_loopC (k + 1) (by omega)]
      · intro k hk
        have hmid_k : k = P + 2 := by
          by_contra hne
          by_cases h1 : k < P + 1
          · simp [hget_lt_pref k h1, 𝒜, Arena.isEve_iff] at hk
          · by_cases h2 : k = P + 1
            · subst h2; simp [hget_toMid, 𝒜, Arena.isEve_iff] at hk
            · by_cases h4 : k < P + 3 + p
              · have hjk : k = P + 3 + (k - (P + 3)) := by omega
                rw [hjk] at hk
                simp [hget_nextB (k - (P + 3)) (by omega), 𝒜, Arena.isEve_iff] at hk
              · simp [hget_loopC k (by omega), 𝒜, Arena.isEve_iff] at hk
        subst hmid_k
        have htake : π.take (P + 2) = pref := by
          rw [ωSequence.take_append_of_le_length (P + 2) _ _ (by simp [hpref_len, hb_len]),
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [MemoryStrategy.toEveStrategy_next, htake, hget_startB]
        exact (hchosen_eq (ℳ.updateStar pref)).symm
    have hwin := (isWinning_iff_consistent.1 hν) π hcons
    have hdead := (mem_outbiddingObj_iff_runOut.1 hwin) (P + 2 + (p + 1) + 1)
    have htake_col : (π.map 𝒜.color).take (P + 2 + (p + 1) + 1) =
        (List.replicate (P + 2) .a ++ List.replicate (p + 1) .b) ++ [.c] := by
      apply List.ext_getElem (by simp [ωSequence.length_take]; omega)
      intro i hi _
      have hi' : i < P + 2 + (p + 1) + 1 := by simpa [ωSequence.length_take] using hi
      rw [ωSequence.take_get]
      change 𝒜.color (π i) = _
      by_cases h1 : i < P + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate, hget_lt_pref i h1]
      · by_cases h1' : i = P + 1
        · subst h1'
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp),
            List.getElem_replicate, hget_toMid]
        · by_cases h2 : i = P + 2
          · subst h2
            rw [List.getElem_append_left (by simp),
              List.getElem_append_right (by simp), List.getElem_replicate, hget_startB]
          · by_cases h3 : i < P + 3 + p
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate]
              have hij : i = P + 3 + (i - (P + 3)) := by omega
              rw [hij, hget_nextB (i - (P + 3)) (by omega)]
            · have hi_eq : i = P + 2 + (p + 1) := by omega
              subst hi_eq
              rw [List.getElem_append_right (by simp), hget_loopC (P + 2 + (p + 1)) (by omega)]
              simp [𝒜]
    rw [htake_col, runOut, runOutFrom_append, runOutFrom_append, runOutFrom_replicate_a,
      runOutFrom_replicate_b_as _ _ (by omega), Nat.zero_add] at hdead
    obtain ⟨d, hd⟩ : ∃ d, P + 2 - (p + 1) = d + 1 := ⟨P - p, by omega⟩
    rw [hd] at hdead
    exact hdead rfl

/-- **Section 5, Figure 4 (`main.tex:727-765`)**: over all arenas (without the finite-degree
restriction), the outbidding objective has infinite memory requirement `mem(outbiddingObj) = ⊤`. -/
theorem mem_outbiddingObj : mem.{0, v} outbiddingObj = ⊤ := by
  obtain ⟨𝒜, v₀, hwin, hinf⟩ := exists_outbidding_infinite_memory.{v}
  rw [eq_top_iff]
  have htop : (⊤ : ℕ∞) ≤ gameMem 𝒜 outbiddingObj v₀ := by
    rw [le_gameMem_iff]
    intro ℳ ν hν
    exact le_of_eq (hinf ℳ ν hν).symm
  exact htop.trans (gameMem_le_mem 𝒜 v₀ hwin)

end

end Papers.arxiv_2212_12024
