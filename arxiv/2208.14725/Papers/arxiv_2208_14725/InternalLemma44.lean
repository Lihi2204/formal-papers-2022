module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Internal Contextual Grammars: Lemma 4.4 (`l-ic-35`) and Public Disproof

This module formalizes Section 4, Lemma 4.4 (`l-ic-35`, `main.tex:973-999`) of Dassow and Truthe
(`arXiv:2208.14725`), together with a public disproof showing that the paper's 5-block language
actually belongs to `IC (SLT 2) ⊆ IC SLTAll`:

- `exactCountB_mem_ord`: words over `{a, b}` with `w.count b = m` form an ordered language
  (via an `(m + 2)`-state linearly ordered monotone DFA).
- `langIC35`: the paper's 5-block language
  `{a^{p_1} b a^{p_2} b a^{p_3 + p_1} b a^{p_2} b a^{p_3} | p_1, p_2, p_3 ≥ 1}`.
- `lemma_ic_35_mem_ord`: `langIC35 a b ∈ IC ORD` (via the 4-state ordered DFA from `main.tex:984`).
- `lemma_ic_35_disproof`: **public disproof** of Lemma 4.4 (`l-ic-35`, `main.tex:973-999`),
  showing `langIC35 a b ∈ IC (SLT 2)` and `langIC35 a b ∈ IC SLTAll`, via the strictly locally
  2-testable selection language `{b a^r b | r ≥ 1} = sltLanguage 2 {[b,a]} {[a,a]} {[a,b]} ∅`.

An independent 7-block witness for `IC ORD \ IC SLTAll` is proved in `InternalOrdWitness.lean`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## Shared Helpers for Ordered `b`-Count Selection Languages and Block Insertions -/

/-- Words over `{a, b}` containing exactly `m` occurrences of `b` form an ordered language
over `{a, b}` (via an `(m + 2)`-state linearly ordered monotone DFA). -/
theorem exactCountB_mem_ord [DecidableEq α] {a b : α} (m : ℕ) :
    {w : List α | w ∈ alphabetStar ({a, b} : Finset α) ∧ w.count b = m} ∈ ORD := by
  let U : Finset α := {a, b}
  let L : Language α := {w : List α | w ∈ alphabetStar U ∧ w.count b = m}
  have hOver : OverAlphabet U L := overAlphabet_iff.mpr (fun _ hw ↦ hw.1)
  let step : Fin (m + 2) → ↑U → Fin (m + 2) := fun s x ↦
    if x.1 = b then
      if h : s.1 + 1 < m + 2 then ⟨s.1 + 1, h⟩ else ⟨m + 1, Nat.lt_succ_self _⟩
    else s
  let M : DFA (↑U) (Fin (m + 2)) :=
    { step := step
      start := ⟨0, Nat.zero_lt_succ _⟩
      accept := {⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩} }
  have hMono : ∀ x : ↑U, Monotone (fun s : Fin (m + 2) ↦ M.step s x) := by
    intro x s t hst
    have hst' : s.1 ≤ t.1 := hst
    have hs := s.2
    have ht := t.2
    change (step s x).1 ≤ (step t x).1
    dsimp only [step]
    split_ifs with hx h1 h2
    · exact Nat.add_le_add_right hst' 1
    · dsimp only; omega
    · dsimp only; omega
    · exact le_refl _
    · exact hst'
  have hEval : ∀ (s : Fin (m + 2)) (xs : List ↑U),
      (M.evalFrom s xs).1 = min (s.1 + (xs.map Subtype.val).count b) (m + 1) := by
    intro s xs
    induction xs generalizing s with
    | nil =>
      have hs := s.2
      change s.1 = min (s.1 + 0) (m + 1)
      omega
    | cons x xs ih =>
      have hs := s.2
      change (M.evalFrom (step s x) xs).1 = _
      rw [ih]
      simp only [List.map_cons, List.count_cons, beq_iff_eq]
      dsimp only [step]
      by_cases hx : x.1 = b
      · simp only [hx, ↓reduceIte]
        split_ifs <;> dsimp only <;> omega
      · simp only [hx, ↓reduceIte]
        omega
  refine mem_ord_iff.mpr ⟨U, isOrderedOn_iff.mpr ⟨hOver, Fin (m + 2), inferInstance, inferInstance,
    M, hMono, ?_⟩⟩
  ext w
  constructor
  · rintro ⟨hwU, hcb⟩
    have hxs : ∀ u : List α, u ∈ alphabetStar U → ∃ xs : List ↑U, xs.map Subtype.val = u := by
      intro u hu
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons c cs ih =>
        have hcU : c ∈ U := mem_alphabetStar.mp hu c List.mem_cons_self
        have hcsU : cs ∈ alphabetStar U := mem_alphabetStar.mpr (fun z hz ↦
          mem_alphabetStar.mp hu z (List.mem_cons_of_mem c hz))
        obtain ⟨xs, rfl⟩ := ih hcsU
        exact ⟨⟨c, hcU⟩ :: xs, rfl⟩
    obtain ⟨xs, rfl⟩ := hxs w hwU
    refine ⟨xs, ?_, rfl⟩
    change M.evalFrom M.start xs ∈ M.accept
    change M.evalFrom M.start xs = ⟨m, _⟩
    apply Fin.ext
    rw [hEval]
    change min (0 + (xs.map Subtype.val).count b) (m + 1) = m
    omega
  · rintro ⟨xs, hacc, rfl⟩
    refine ⟨mem_alphabetStar.mpr (fun z hz ↦ ?_), ?_⟩
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      exact y.2
    · have hval : (M.evalFrom M.start xs).1 = m := congrArg Fin.val hacc
      rw [hEval] at hval
      change min (0 + (xs.map Subtype.val).count b) (m + 1) = m at hval
      omega

/-- Inserting `[a]` at split `x1 ++ x2 = L ++ a^p ++ R` with `L.length ≤ x1.length ≤ L.length + p`
yields `L ++ a^{p + 1} ++ R`. -/
theorem insert_a_in_block {a : α} {L R : List α} {p : ℕ}
    {x1 x2 : List α} (hEq : L ++ wordPow [a] p ++ R = x1 ++ x2)
    (hlo : L.length ≤ x1.length) (hhi : x1.length ≤ L.length + p) :
    x1 ++ [a] ++ x2 = L ++ wordPow [a] (p + 1) ++ R := by
  have hx1 : x1 = L ++ wordPow [a] (x1.length - L.length) := by
    have h1 := congrArg (List.take x1.length) hEq
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
    conv_lhs => rw [← h1]
    rw [List.append_assoc L, List.take_append, List.take_of_length_le hlo,
      List.take_append_of_le_length (by
        simp only [wordPow_singleton, List.length_replicate]; omega),
      wordPow_singleton, wordPow_singleton, List.take_replicate, min_eq_left (by omega)]
  have hx2 : x2 = wordPow [a] (p - (x1.length - L.length)) ++ R := by
    have h1 := congrArg (List.drop x1.length) hEq
    rw [List.drop_left] at h1
    conv_lhs => rw [← h1]
    rw [List.append_assoc L, List.drop_append, List.drop_eq_nil_of_le hlo, List.nil_append,
      List.drop_append,
      show x1.length - L.length - (wordPow [a] p).length = 0 by
        simp only [wordPow_singleton, List.length_replicate]; omega,
      List.drop_zero, wordPow_singleton, wordPow_singleton, List.drop_replicate]
  have hsum : wordPow [a] (x1.length - L.length) ++ [a] ++
      wordPow [a] (p - (x1.length - L.length)) = wordPow [a] (p + 1) := by
    rw [wordPow_singleton, wordPow_singleton, wordPow_singleton, ← List.replicate_one,
      ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  calc x1 ++ [a] ++ x2
      = (L ++ wordPow [a] (x1.length - L.length)) ++ [a] ++
          (wordPow [a] (p - (x1.length - L.length)) ++ R) := by
        nth_rw 1 [hx1]; rw [hx2]
    _ = L ++ (wordPow [a] (x1.length - L.length) ++ [a] ++
          wordPow [a] (p - (x1.length - L.length))) ++ R := by simp [List.append_assoc]
    _ = L ++ wordPow [a] (p + 1) ++ R := by rw [hsum]

/-- Splitting a 5-block word `a^{p1} b a^{p2} b a^{p3} b a^{p4} b a^{p5}` around a subword `x2`
with `x2.count b = 2` yields one of 3 interval positions. -/
private theorem split_four_b [DecidableEq α] {a b : α} (hab : a ≠ b) {x1 x2 x3 : List α}
    {p1 p2 p3 p4 p5 : ℕ}
    (hEq : wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
      wordPow [a] p4 ++ [b] ++ wordPow [a] p5 = x1 ++ x2 ++ x3)
    (hcb2 : x2.count b = 2) :
    (x1.length ≤ p1 ∧ p1 + 1 + p2 + 1 ≤ (x1 ++ x2).length ∧
      (x1 ++ x2).length ≤ p1 + 1 + p2 + 1 + p3) ∨
    (p1 + 1 ≤ x1.length ∧ x1.length ≤ p1 + 1 + p2 ∧
      p1 + 1 + p2 + 1 + p3 + 1 ≤ (x1 ++ x2).length ∧
      (x1 ++ x2).length ≤ p1 + 1 + p2 + 1 + p3 + 1 + p4) ∨
    (p1 + 1 + p2 + 1 ≤ x1.length ∧ x1.length ≤ p1 + 1 + p2 + 1 + p3 ∧
      p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 ≤ (x1 ++ x2).length) := by
  let w0 := wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
    wordPow [a] p4 ++ [b] ++ wordPow [a] p5
  have htake_b : ∀ k : ℕ,
      (w0.take k).count b =
        (if p1 + 1 ≤ k then 1 else 0) +
        (if p1 + 1 + p2 + 1 ≤ k then 1 else 0) +
        (if p1 + 1 + p2 + 1 + p3 + 1 ≤ k then 1 else 0) +
        (if p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 ≤ k then 1 else 0) := by
    intro k
    have htake_app : ∀ (u v : List α) (n : ℕ),
        ((u ++ v).take n).count b = (u.take n).count b + (v.take (n - u.length)).count b := by
      intro u v n; rw [List.take_append, List.count_append]
    have hca : ∀ (r n : ℕ), ((wordPow [a] r).take n).count b = 0 := by
      intro r n; rw [wordPow_singleton, List.take_replicate, List.count_replicate]; simp [hab]
    have hcb1 : ∀ n : ℕ, (([b] : List α).take n).count b = if 1 ≤ n then 1 else 0 := by
      intro n; cases n with | zero => simp | succ _ => simp
    simp only [w0]
    repeat rw [htake_app]
    simp only [hca, hcb1]
    simp only [List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
    split_ifs <;> omega
  have hc1 : x1.count b = (w0.take x1.length).count b := by
    have h1 := congrArg (List.take x1.length) hEq
    rw [List.append_assoc x1, List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact congrArg (List.count b) h1.symm
  have hc12 : (x1 ++ x2).count b = (w0.take (x1 ++ x2).length).count b := by
    have h1 := congrArg (List.take (x1 ++ x2).length) hEq
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact congrArg (List.count b) h1.symm
  rw [htake_b] at hc1 hc12
  rw [List.count_append, hcb2] at hc12
  split_ifs at hc1 hc12 <;> omega

/-! ## Lemma 4.4 (`l-ic-35`, `main.tex:973-999`): Definition, `∈ IC ORD`, and Public Disproof -/

/-- The 5-block language from Lemma 4.4 (`l-ic-35`, `main.tex:974`):
`L = {a^{p_1} b a^{p_2} b a^{p_3 + p_1} b a^{p_2} b a^{p_3} | p_1, p_2, p_3 ≥ 1}`. -/
def langIC35 (a b : α) : Language α :=
  {w : List α | ∃ p1 p2 p3 : ℕ, 1 ≤ p1 ∧ 1 ≤ p2 ∧ 1 ≤ p3 ∧
    w = wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] (p3 + p1) ++ [b] ++
      wordPow [a] p2 ++ [b] ++ wordPow [a] p3}

theorem mem_langIC35_iff {a b : α} {w : List α} :
    w ∈ langIC35 a b ↔ ∃ p1 p2 p3 : ℕ, 1 ≤ p1 ∧ 1 ≤ p2 ∧ 1 ≤ p3 ∧
      w = wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] (p3 + p1) ++ [b] ++
        wordPow [a] p2 ++ [b] ++ wordPow [a] p3 :=
  Iff.rfl

private theorem wrap_aa_langIC35 [DecidableEq α] {a b : α} (hab : a ≠ b) {x x1 x2 x3 : List α}
    (hx : x ∈ langIC35 a b) (hxEq : x = x1 ++ x2 ++ x3) (hcb2 : x2.count b = 2) :
    x1 ++ [a] ++ x2 ++ [a] ++ x3 ∈ langIC35 a b := by
  rcases hx with ⟨p1, p2, p3, hp1, hp2, hp3, rfl⟩
  rcases split_four_b hab hxEq hcb2 with
      ⟨h1, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a⟩
  · have hstep1 : x1 ++ [a] ++ (x2 ++ x3) =
        wordPow [a] (p1 + 1) ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] (p3 + p1) ++ [b] ++
          wordPow [a] p2 ++ [b] ++ wordPow [a] p3 := by
      have := insert_a_in_block (L := []) (R := [b] ++ wordPow [a] p2 ++ [b] ++
        wordPow [a] (p3 + p1) ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3) (p := p1)
        (by simpa [List.append_assoc] using hxEq) (Nat.zero_le _) (by simpa using h1)
      simpa [List.append_assoc] using this
    have hstep2 := insert_a_in_block
      (L := wordPow [a] (p1 + 1) ++ [b] ++ wordPow [a] p2 ++ [b])
      (R := [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3) (p := p3 + p1)
      (x1 := x1 ++ [a] ++ x2) (x2 := x3)
      (by simpa [List.append_assoc] using hstep1.symm)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at h2a ⊢; omega)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at h2b ⊢; omega)
    refine ⟨p1 + 1, p2, p3, by omega, hp2, hp3, ?_⟩
    simpa [Nat.add_assoc, List.append_assoc] using hstep2
  · have hstep1 : x1 ++ [a] ++ (x2 ++ x3) =
        wordPow [a] p1 ++ [b] ++ wordPow [a] (p2 + 1) ++ [b] ++ wordPow [a] (p3 + p1) ++ [b] ++
          wordPow [a] p2 ++ [b] ++ wordPow [a] p3 := by
      have := insert_a_in_block (L := wordPow [a] p1 ++ [b])
        (R := [b] ++ wordPow [a] (p3 + p1) ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3)
        (p := p2) (x1 := x1) (x2 := x2 ++ x3)
        (by simpa [List.append_assoc] using hxEq)
        (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate]; omega)
        (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate]; omega)
      simpa [List.append_assoc] using this
    have hstep2 := insert_a_in_block
      (L := wordPow [a] p1 ++ [b] ++ wordPow [a] (p2 + 1) ++ [b] ++ wordPow [a] (p3 + p1) ++ [b])
      (R := [b] ++ wordPow [a] p3) (p := p2)
      (x1 := x1 ++ [a] ++ x2) (x2 := x3)
      (by simpa [List.append_assoc] using hstep1.symm)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at h2a ⊢; omega)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at h2b ⊢; omega)
    refine ⟨p1, p2 + 1, p3, hp1, by omega, hp3, ?_⟩
    simpa [List.append_assoc] using hstep2
  · have hstep1 : x1 ++ [a] ++ (x2 ++ x3) =
        wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] (p3 + p1 + 1) ++ [b] ++
          wordPow [a] p2 ++ [b] ++ wordPow [a] p3 := by
      have := insert_a_in_block (L := wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b])
        (R := [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3)
        (p := p3 + p1) (x1 := x1) (x2 := x2 ++ x3)
        (by simpa [List.append_assoc] using hxEq)
        (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate]; omega)
        (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate]; omega)
      simpa [List.append_assoc] using this
    have hlenAll := congrArg List.length hxEq
    simp only [List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate] at hlenAll
    have hstep2 := insert_a_in_block
      (L := wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] (p3 + p1 + 1) ++ [b] ++
        wordPow [a] p2 ++ [b])
      (R := []) (p := p3) (x1 := x1 ++ [a] ++ x2) (x2 := x3)
      (by simpa [List.append_assoc] using hstep1.symm)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at h2a ⊢; omega)
      (by simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at hlenAll ⊢; omega)
    refine ⟨p1, p2, p3 + 1, hp1, hp2, by omega, ?_⟩
    rw [show p3 + 1 + p1 = p3 + p1 + 1 by omega]
    simpa [List.append_assoc] using hstep2

private theorem langIC35_subset_intLanguage {a b : α} {G : ContextualGrammar α}
    {p : SelectionPair α} (hp : p ∈ G.rules) (hctx : ([a], [a]) ∈ p.contexts)
    (hax : [a, b, a, b, a, a, b, a, b, a] ∈ G.axioms)
    (hsel : ∀ r : ℕ, 1 ≤ r → [b] ++ wordPow [a] r ++ [b] ∈ p.selection) :
    ∀ w, w ∈ langIC35 a b → w ∈ intLanguage G := by
  rintro w ⟨p1, p2, p3, hp1, hp2, hp3, rfl⟩
  obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le hp1
  obtain ⟨d2, rfl⟩ := Nat.exists_eq_add_of_le hp2
  obtain ⟨d3, rfl⟩ := Nat.exists_eq_add_of_le hp3
  clear hp1 hp2 hp3
  induction d1 with
  | zero =>
    induction d2 with
    | zero =>
      induction d3 with
      | zero => exact axiom_mem_intLanguage (by simpa [wordPow_one] using hax)
      | succ d3 ih =>
        have hEq : wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++
            wordPow [a] (1 + (d3 + 1) + 1) ++ [b] ++ wordPow [a] 1 ++ [b] ++
            wordPow [a] (1 + (d3 + 1)) =
            (wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d3 + 1)) ++ [a] ++
              ([b] ++ wordPow [a] 1 ++ [b]) ++ [a] ++ wordPow [a] (1 + d3) := by
          have h1 : wordPow [a] (1 + (d3 + 1) + 1) = wordPow [a] (1 + d3 + 1) ++ [a] := by
            rw [show 1 + (d3 + 1) + 1 = (1 + d3 + 1) + 1 by omega, wordPow_succ_right]
          have h2 : wordPow [a] (1 + (d3 + 1)) = [a] ++ wordPow [a] (1 + d3) := by
            rw [show 1 + (d3 + 1) = (1 + d3) + 1 by omega, wordPow_succ]
          rw [h1, h2]; simp [List.append_assoc]
        rw [hEq]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
          wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d3 + 1),
          [b] ++ wordPow [a] 1 ++ [b], wordPow [a] (1 + d3),
          by simp [List.append_assoc], p, hp, hsel 1 (le_refl 1), ([a], [a]), hctx, rfl⟩)
    | succ d2 ih =>
      have hEq : wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + (d2 + 1)) ++ [b] ++
          wordPow [a] (1 + d3 + 1) ++ [b] ++ wordPow [a] (1 + (d2 + 1)) ++ [b] ++
          wordPow [a] (1 + d3) =
          (wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d2)) ++ [a] ++
            ([b] ++ wordPow [a] (1 + d3 + 1) ++ [b]) ++ [a] ++
            (wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3)) := by
        have h1 : wordPow [a] (1 + (d2 + 1)) = wordPow [a] (1 + d2) ++ [a] := by
          rw [show 1 + (d2 + 1) = (1 + d2) + 1 by omega, wordPow_succ_right]
        have h2 : wordPow [a] (1 + (d2 + 1)) = [a] ++ wordPow [a] (1 + d2) := by
          rw [show 1 + (d2 + 1) = (1 + d2) + 1 by omega, wordPow_succ]
        conv_lhs =>
          arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2
          rw [h1]
        rw [h2]; simp [List.append_assoc]
      rw [hEq]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
        wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d2),
        [b] ++ wordPow [a] (1 + d3 + 1) ++ [b],
        wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3),
        by simp [List.append_assoc], p, hp, hsel (1 + d3 + 1) (by omega),
        ([a], [a]), hctx, rfl⟩)
  | succ d1 ih =>
    have hEq : wordPow [a] (1 + (d1 + 1)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
        wordPow [a] (1 + d3 + (1 + (d1 + 1))) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
        wordPow [a] (1 + d3) =
        wordPow [a] (1 + d1) ++ [a] ++ ([b] ++ wordPow [a] (1 + d2) ++ [b]) ++ [a] ++
          (wordPow [a] (1 + d3 + (1 + d1)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
            wordPow [a] (1 + d3)) := by
      rw [show 1 + (d1 + 1) = (1 + d1) + 1 by omega, wordPow_succ_right,
        show 1 + d3 + (1 + d1 + 1) = (1 + d3 + (1 + d1)) + 1 by omega, wordPow_succ]
      simp [List.append_assoc]
    rw [hEq]
    exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
      wordPow [a] (1 + d1), [b] ++ wordPow [a] (1 + d2) ++ [b],
      wordPow [a] (1 + d3 + (1 + d1)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
        wordPow [a] (1 + d3),
      by simp [List.append_assoc], p, hp, hsel (1 + d2) (by omega),
      ([a], [a]), hctx, rfl⟩)

/-- The positive half of Lemma 4.4 (`l-ic-35`, `main.tex:978-988`): `langIC35 a b ∈ IC ORD`. -/
theorem lemma_ic_35_mem_ord {a b : α} (hab : a ≠ b) :
    langIC35 a b ∈ IC ORD := by
  classical
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  let S : Language α := {w : List α | w ∈ alphabetStar V ∧ w.count b = 2}
  let p : SelectionPair α := ⟨S, [([a], [a])]⟩
  let G : ContextualGrammar α := ⟨V, [p], [[a, b, a, b, a, a, b, a, b, a]]⟩
  have hValid : ValidGrammar ORD G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_singleton] at hw; subst hw
      exact mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact haV | exact hbV)
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), exactCountB_mem_ord 2,
        fun ctx hctx ↦ ?_⟩
      simp only [p, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ haV),
        mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ haV)⟩
  refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
  ext w
  constructor
  · apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_singleton] at hx; subst hx
      exact ⟨1, 1, 1, le_refl 1, le_refl 1, le_refl 1, by simp [wordPow_succ]⟩
    · intro x y _ hxL hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      simp only [p, List.mem_singleton] at hctx; subst hctx
      exact wrap_aa_langIC35 hab hxL hxEq hx2S.2
  · exact fun hw ↦ langIC35_subset_intLanguage (G := G) (p := p) (by simp [G]) (by simp [p])
      (by simp [G]) (fun r hr ↦ ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ haV)⟩,
        mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩,
        by simp [wordPow_singleton, List.count_replicate, hab]⟩) w hw

/-- **Public Disproof of Lemma 4.4 (`l-ic-35`, `main.tex:973-999`)**:
Contrary to Lemma 4.4 (`main.tex:975`), the paper's 5-block language `langIC35 a b` IS generated
by an internal contextual grammar with a strictly locally 2-testable selection language
`S = sltLanguage 2 {[b, a]} {[a, a]} {[a, b]} ∅ = {b a^r b | r ≥ 1}`. Hence
`langIC35 a b ∈ IC (SLT 2)` and `langIC35 a b ∈ IC SLTAll`. -/
theorem lemma_ic_35_disproof {a b : α} (hab : a ≠ b) :
    langIC35 a b ∈ IC (SLT 2) ∧ langIC35 a b ∈ IC SLTAll := by
  classical
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  let S : Language α :=
    sltLanguage 2 ({[b, a]} : Finset (List α)) ({[a, a]} : Finset (List α))
      ({[a, b]} : Finset (List α)) (∅ : Finset (List α))
  have hS_char : ∀ w : List α, w ∈ S ↔ ∃ r : ℕ, 1 ≤ r ∧ w = [b] ++ wordPow [a] r ++ [b] := by
    intro w
    constructor
    · intro hw
      by_cases hlen : w.length < 2
      · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
      · have hge : 2 ≤ w.length := Nat.le_of_not_lt hlen
        rw [mem_sltLanguage_of_ge hge] at hw
        have hB : w.take 2 = [b, a] := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.1)
        have hE : w.drop (w.length - 2) = [a, b] :=
          Finset.mem_singleton.mp (Finset.mem_coe.mp hw.2.2)
        have hw0 : w[0]'(by omega) = b := by
          have h0 := congrArg (fun l ↦ l[0]?) hB
          simp only [List.getElem?_take_of_lt (by omega : 0 < 2),
            List.getElem?_eq_getElem (by omega : 0 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hw1 : w[1]'(by omega) = a := by
          have h0 := congrArg (fun l ↦ l[1]?) hB
          simp only [List.getElem?_take_of_lt (by omega : 1 < 2),
            List.getElem?_eq_getElem (by omega : 1 < w.length),
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hwLast : w[w.length - 1]'(by omega) = b := by
          have h0 := congrArg (fun l ↦ l[1]?) hE
          simp only [List.getElem?_drop, show w.length - 2 + 1 = w.length - 1 by omega,
            List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hwPrev : w[w.length - 2]'(by omega) = a := by
          have h0 := congrArg (fun l ↦ l[0]?) hE
          simp only [List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega : w.length - 2 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hge3 : 3 ≤ w.length := by
          by_contra hlt3
          have h2 : w.length = 2 := by omega
          have hEq1 : w[1]'(by omega) = w[w.length - 1]'(by omega) := by congr 1; omega
          exact hab (hw1.symm.trans (hEq1.trans hwLast))
        refine ⟨w.length - 2, by omega, ?_⟩
        apply List.ext_getElem
        · simp [wordPow_singleton]; omega
        · intro i hi _
          by_cases hi0 : i = 0
          · subst hi0; simpa using hw0
          · by_cases hiL : i = w.length - 1
            · rw [show w[i]'hi = w[w.length - 1]'(by omega) by congr 1, hwLast]
              simp only [wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            · have hwa : w[i]'hi = a := by
                by_cases hi1 : i = 1
                · subst hi1; exact hw1
                · by_cases hiP : i = w.length - 2
                  · rw [show w[i]'hi = w[w.length - 2]'(by omega) by congr 1, hwPrev]
                  · have hI : (w.drop i).take 2 = [a, a] :=
                      Finset.mem_singleton.mp (Finset.mem_coe.mp (hw.2.1 i (by omega) (by omega)))
                    have h0 := congrArg (fun l ↦ l[0]?) hI
                    simp only [List.getElem?_take_of_lt (by omega : 0 < 2), List.getElem?_drop,
                      Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
                      Option.some.injEq] at h0
                    exact h0
              rw [hwa]
              simp only [wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
    · rintro ⟨r, hr, rfl⟩
      rw [mem_sltLanguage_of_ge (by
        simp only [List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega)]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [Nat.add_comm 1 r', wordPow_succ]; simp
      · have hlen : ([b] ++ wordPow [a] r ++ [b]).length = r + 2 := by
          simp [wordPow_singleton]
        apply List.ext_getElem
        · simp; omega
        · intro i hi _
          have hi2 : i < 2 := by simp at hi; omega
          simp only [List.getElem_take, List.getElem_drop, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          interval_cases i <;> simp
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
        have hidx : ([b] ++ wordPow [a] (1 + r') ++ [b]).length - 2 =
            ([b] ++ wordPow [a] r').length := by
          simp [wordPow_singleton]; omega
        have hsplit : [b] ++ wordPow [a] (1 + r') ++ [b] =
            ([b] ++ wordPow [a] r') ++ [a, b] := by
          rw [Nat.add_comm 1 r', wordPow_succ_right]; simp [List.append_assoc]
        rw [hidx, hsplit, List.drop_left]
  have hSOver : OverAlphabet V S := overAlphabet_iff.mpr (fun w hw ↦ by
    obtain ⟨r, _, rfl⟩ := (hS_char w).mp hw
    exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
      ⟨mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ haV)⟩,
      mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩)
  have hS_slt2 : S ∈ SLT 2 := by
    refine mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨by omega, hSOver, {[b, a]}, {[a, a]}, {[a, b]}, ∅,
      ?_, ?_, ?_, by simp, rfl⟩⟩
    · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> first | exact haV | exact hbV), rfl⟩
    · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact haV), rfl⟩
    · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> first | exact haV | exact hbV), rfl⟩
  let p : SelectionPair α := ⟨S, [([a], [a])]⟩
  let G : ContextualGrammar α := ⟨V, [p], [[a, b, a, b, a, a, b, a, b, a]]⟩
  have hMem2 : langIC35 a b ∈ IC (SLT 2) := by
    refine mem_ic_iff.mpr ⟨G, validGrammar_iff.mpr ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hw; subst hw
      exact mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact haV | exact hbV)
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨hSOver, hS_slt2, fun ctx hctx ↦ ?_⟩
      simp only [p, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ haV),
        mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ haV)⟩
    · ext w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_singleton] at hx; subst hx
          exact ⟨1, 1, 1, le_refl 1, le_refl 1, le_refl 1, by simp [wordPow_succ]⟩
        · intro x y _ hxL hstep
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hq; subst hq
          simp only [p, List.mem_singleton] at hctx; subst hctx
          obtain ⟨r, _, rfl⟩ := (hS_char x2).mp hx2S
          exact wrap_aa_langIC35 hab hxL hxEq
            (by simp [wordPow_singleton, List.count_replicate, hab])
      · exact fun hw ↦ langIC35_subset_intLanguage (G := G) (p := p) (by simp [G]) (by simp [p])
          (by simp [G]) (fun r hr ↦ (hS_char _).mpr ⟨r, hr, rfl⟩) w hw
  exact ⟨hMem2, ic_mono (fun _ hL ↦ by
    obtain ⟨U, hOn⟩ := mem_slt_iff.mp hL
    exact mem_sltAll_iff.mpr ⟨U, isSLTAllOn_iff.mpr ⟨2, by omega, hOn⟩⟩) hMem2⟩

end Papers.arxiv_2208_14725
