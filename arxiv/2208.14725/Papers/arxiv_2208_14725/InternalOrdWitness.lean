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

import Mathlib.Data.List.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.InternalLemma44

/-!
# Independent Corrected Witness for `IC ORD \ IC SLT ≠ ∅`

Since the 5-block language of Lemma 4.4 (`l-ic-35`, `main.tex:973-999`) belongs to `IC (SLT 2)`
(`lemma_ic_35_disproof` in `InternalLemma44.lean`), this module provides an independent 7-block
witness establishing `IC ORD \ IC SLTAll ≠ ∅` unconditionally:

- `langICOrdNotSLT`: 7-block language
  `{a^{r_1} b a^{r_2} b a^{r_3} b a^{r_1+r_4} b a^{r_2} b a^{r_3} b a^{r_4} | r_i ≥ 1}`.
- `ic_ord_not_slt_witness`: proves `langICOrdNotSLT a b ∈ IC ORD` (via the 5-state ordered DFA
  accepting words with exactly three `b`'s) and `langICOrdNotSLT a b ∉ IC SLTAll` (by pumping any
  strictly locally `k`-testable 3-`b` selection word to a 4-`b` word).
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-- Corrected 7-block witness language for `IC ORD \ IC SLTAll`:
`L_fix = {a^{r_1} b a^{r_2} b a^{r_3} b a^{r_1 + r_4} b a^{r_2} b a^{r_3} b a^{r_4} | r_i ≥ 1}`. -/
def langICOrdNotSLT (a b : α) : Language α :=
  {w : List α | ∃ r1 r2 r3 r4 : ℕ, 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ r4 ∧
    w = wordPow [a] r1 ++ [b] ++ wordPow [a] r2 ++ [b] ++ wordPow [a] r3 ++ [b] ++
      wordPow [a] (r1 + r4) ++ [b] ++ wordPow [a] r2 ++ [b] ++ wordPow [a] r3 ++ [b] ++
      wordPow [a] r4}

theorem mem_langICOrdNotSLT_iff {a b : α} {w : List α} :
    w ∈ langICOrdNotSLT a b ↔ ∃ r1 r2 r3 r4 : ℕ, 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ r4 ∧
      w = wordPow [a] r1 ++ [b] ++ wordPow [a] r2 ++ [b] ++ wordPow [a] r3 ++ [b] ++
        wordPow [a] (r1 + r4) ++ [b] ++ wordPow [a] r2 ++ [b] ++ wordPow [a] r3 ++ [b] ++
        wordPow [a] r4 :=
  Iff.rfl

/-- Uniqueness of the 7-block decomposition of a word in `{a, b}^*` with 6 occurrences of `b`. -/
private theorem seven_block_eq {a b : α} (hab : a ≠ b)
    {p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 : ℕ}
    (hEq : wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
      wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6 ++ [b] ++ wordPow [a] p7 =
      wordPow [a] q1 ++ [b] ++ wordPow [a] q2 ++ [b] ++ wordPow [a] q3 ++ [b] ++
      wordPow [a] q4 ++ [b] ++ wordPow [a] q5 ++ [b] ++ wordPow [a] q6 ++ [b] ++ wordPow [a] q7) :
    p1 = q1 ∧ p2 = q2 ∧ p3 = q3 ∧ p4 = q4 ∧ p5 = q5 ∧ p6 = q6 ∧ p7 = q7 := by
  have hpeel : ∀ {m n : ℕ} {s t : List α},
      wordPow [a] m ++ ([b] ++ s) = wordPow [a] n ++ ([b] ++ t) → m = n ∧ s = t := by
    intro m n s t h
    have hmn : m = n := by
      by_contra hne
      rcases Nat.lt_or_gt.mp hne with hlt | hgt
      · have hg := congrArg (fun l ↦ l[m]?) h
        rw [wordPow_singleton, wordPow_singleton,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero,
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hg
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hg
        exact hab hg.symm
      · have hg := congrArg (fun l ↦ l[n]?) h
        rw [wordPow_singleton, wordPow_singleton,
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hg
        simp only [hgt, ↓reduceIte, Option.some.injEq] at hg
        exact hab hg
    subst hmn
    have hst := List.append_cancel_left h
    exact ⟨rfl, (List.cons.inj hst).2⟩
  have h1 := hpeel (by simpa [List.append_assoc] using hEq)
  have h2 := hpeel h1.2
  have h3 := hpeel h2.2
  have h4 := hpeel h3.2
  have h5 := hpeel h4.2
  have h6 := hpeel h5.2
  have h7 : p7 = q7 := by
    have := congrArg List.length h6.2
    simpa [wordPow_singleton] using this
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7⟩

/-- Prefix `b`-count formula for a 7-block word over `{a, b}`. -/
private theorem take_count_b_seven [DecidableEq α] {a b : α} (hab : a ≠ b)
    (p1 p2 p3 p4 p5 p6 p7 k : ℕ) :
    ((wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
      wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6 ++ [b] ++
      wordPow [a] p7).take k).count b =
      (if p1 + 1 ≤ k then 1 else 0) +
      (if p1 + 1 + p2 + 1 ≤ k then 1 else 0) +
      (if p1 + 1 + p2 + 1 + p3 + 1 ≤ k then 1 else 0) +
      (if p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 ≤ k then 1 else 0) +
      (if p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 ≤ k then 1 else 0) +
      (if p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 + p6 + 1 ≤ k then 1 else 0) := by
  have htake_app : ∀ (u v : List α) (n : ℕ),
      ((u ++ v).take n).count b = (u.take n).count b + (v.take (n - u.length)).count b := by
    intro u v n; rw [List.take_append, List.count_append]
  have hca : ∀ (r n : ℕ), ((wordPow [a] r).take n).count b = 0 := by
    intro r n; rw [wordPow_singleton, List.take_replicate, List.count_replicate]; simp [hab]
  have hcb1 : ∀ n : ℕ, (([b] : List α).take n).count b = if 1 ≤ n then 1 else 0 := by
    intro n; cases n with | zero => simp | succ _ => simp
  repeat rw [htake_app]
  simp only [hca, hcb1]
  simp only [List.length_append, List.length_singleton, wordPow_singleton, List.length_replicate]
  have h1 : (1 ≤ k - p1) ↔ (p1 + 1 ≤ k) := by omega
  have h2 : (1 ≤ k - (p1 + 1 + p2)) ↔ (p1 + 1 + p2 + 1 ≤ k) := by omega
  have h3 : (1 ≤ k - (p1 + 1 + p2 + 1 + p3)) ↔ (p1 + 1 + p2 + 1 + p3 + 1 ≤ k) := by omega
  have h4 : (1 ≤ k - (p1 + 1 + p2 + 1 + p3 + 1 + p4)) ↔
      (p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 ≤ k) := by omega
  have h5 : (1 ≤ k - (p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5)) ↔
      (p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 ≤ k) := by omega
  have h6 : (1 ≤ k - (p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 + p6)) ↔
      (p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 + p6 + 1 ≤ k) := by omega
  simp only [h1, h2, h3, h4, h5, h6, Nat.add_zero, Nat.zero_add]

/-- Splitting a 7-block word around a subword `x2` with `x2.count b = 3` gives 4 cases. -/
private theorem split_six_b [DecidableEq α] {a b : α} (hab : a ≠ b) {x1 x2 x3 : List α}
    {p1 p2 p3 p4 p5 p6 p7 : ℕ}
    (hEq : wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
      wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6 ++ [b] ++
      wordPow [a] p7 = x1 ++ x2 ++ x3)
    (hcb2 : x2.count b = 3) :
    (x1.length ≤ p1 ∧ p1 + 1 + p2 + 1 + p3 + 1 ≤ (x1 ++ x2).length ∧
      (x1 ++ x2).length ≤ p1 + 1 + p2 + 1 + p3 + 1 + p4) ∨
    (p1 + 1 ≤ x1.length ∧ x1.length ≤ p1 + 1 + p2 ∧
      p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 ≤ (x1 ++ x2).length ∧
      (x1 ++ x2).length ≤ p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5) ∨
    (p1 + 1 + p2 + 1 ≤ x1.length ∧ x1.length ≤ p1 + 1 + p2 + 1 + p3 ∧
      p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 ≤ (x1 ++ x2).length ∧
      (x1 ++ x2).length ≤ p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 + p6) ∨
    (p1 + 1 + p2 + 1 + p3 + 1 ≤ x1.length ∧ x1.length ≤ p1 + 1 + p2 + 1 + p3 + 1 + p4 ∧
      p1 + 1 + p2 + 1 + p3 + 1 + p4 + 1 + p5 + 1 + p6 + 1 ≤ (x1 ++ x2).length) := by
  let w0 := wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++
    wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6 ++ [b] ++ wordPow [a] p7
  let c1 := p1 + 1
  let c2 := c1 + p2 + 1
  let c3 := c2 + p3 + 1
  let c4 := c3 + p4 + 1
  let c5 := c4 + p5 + 1
  let c6 := c5 + p6 + 1
  have hcut : ∀ (k r : ℕ),
      (if c1 ≤ k then 1 else 0) + (if c2 ≤ k then 1 else 0) + (if c3 ≤ k then 1 else 0) +
      (if c4 ≤ k then 1 else 0) + (if c5 ≤ k then 1 else 0) + (if c6 ≤ k then 1 else 0) = r →
      (r = 0 → k < c1) ∧ (r = 1 → c1 ≤ k ∧ k < c2) ∧ (r = 2 → c2 ≤ k ∧ k < c3) ∧
      (r = 3 → c3 ≤ k ∧ k < c4) ∧ (r = 4 → c4 ≤ k ∧ k < c5) ∧
      (r = 5 → c5 ≤ k ∧ k < c6) ∧ (r = 6 → c6 ≤ k) := by
    intro k r hr
    have h12 : c1 < c2 := by simp only [c1, c2]; omega
    have h23 : c2 < c3 := by simp only [c2, c3]; omega
    have h34 : c3 < c4 := by simp only [c3, c4]; omega
    have h45 : c4 < c5 := by simp only [c4, c5]; omega
    have h56 : c5 < c6 := by simp only [c5, c6]; omega
    by_cases a1 : c1 ≤ k
    · by_cases a2 : c2 ≤ k
      · by_cases a3 : c3 ≤ k
        · by_cases a4 : c4 ≤ k
          · by_cases a5 : c5 ≤ k
            · by_cases a6 : c6 ≤ k
              · simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
              · simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
            · have a6 : ¬ c6 ≤ k := by omega
              simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
          · have a5 : ¬ c5 ≤ k := by omega
            have a6 : ¬ c6 ≤ k := by omega
            simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
        · have a4 : ¬ c4 ≤ k := by omega
          have a5 : ¬ c5 ≤ k := by omega
          have a6 : ¬ c6 ≤ k := by omega
          simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
      · have a3 : ¬ c3 ≤ k := by omega
        have a4 : ¬ c4 ≤ k := by omega
        have a5 : ¬ c5 ≤ k := by omega
        have a6 : ¬ c6 ≤ k := by omega
        simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
    · have a2 : ¬ c2 ≤ k := by omega
      have a3 : ¬ c3 ≤ k := by omega
      have a4 : ¬ c4 ≤ k := by omega
      have a5 : ¬ c5 ≤ k := by omega
      have a6 : ¬ c6 ≤ k := by omega
      simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte] at hr; omega
  have hc1 : x1.count b = (w0.take x1.length).count b := by
    have h1 := congrArg (List.take x1.length) hEq
    rw [List.append_assoc x1, List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact congrArg (List.count b) h1.symm
  have hc12 : (x1 ++ x2).count b = (w0.take (x1 ++ x2).length).count b := by
    have h1 := congrArg (List.take (x1 ++ x2).length) hEq
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact congrArg (List.count b) h1.symm
  rw [take_count_b_seven hab] at hc1 hc12
  rw [List.count_append, hcb2] at hc12
  have hle3 : x1.count b ≤ 3 := by
    have h1 := congrArg (List.count b) hEq
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, wordPow_singleton,
      List.count_replicate, beq_iff_eq, hab, ↓reduceIte, hcb2] at h1
    omega
  have hc1' := hcut x1.length (x1.count b) hc1.symm
  have hc12' := hcut (x1 ++ x2).length (x1.count b + 3) hc12.symm
  simp only [c1, c2, c3, c4, c5, c6] at hc1' hc12'
  interval_cases h0 : x1.count b
  · left; have := hc1'.1 rfl; have := hc12'.2.2.2.1 (by omega); omega
  · right; left; have := hc1'.2.1 rfl; have := hc12'.2.2.2.2.1 (by omega); omega
  · right; right; left; have := hc1'.2.2.1 rfl; have := hc12'.2.2.2.2.2.1 (by omega); omega
  · right; right; right; have := hc1'.2.2.2.1 rfl; have := hc12'.2.2.2.2.2.2 (by omega); omega

/-- Inserting `wordPow [a] c` at split `u ++ v` inside a 7-block word adds `c` to block
`u.count b`. -/
private theorem insert_apow_in_seven [DecidableEq α] {a b : α} (hab : a ≠ b)
    {p0 p1 p2 p3 p4 p5 p6 c : ℕ} {u v : List α}
    (hEq : wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++
      wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++
      wordPow [a] p6 = u ++ v) :
    u ++ wordPow [a] c ++ v =
      wordPow [a] (p0 + if u.count b = 0 then c else 0) ++ [b] ++
      wordPow [a] (p1 + if u.count b = 1 then c else 0) ++ [b] ++
      wordPow [a] (p2 + if u.count b = 2 then c else 0) ++ [b] ++
      wordPow [a] (p3 + if u.count b = 3 then c else 0) ++ [b] ++
      wordPow [a] (p4 + if u.count b = 4 then c else 0) ++ [b] ++
      wordPow [a] (p5 + if u.count b = 5 then c else 0) ++ [b] ++
      wordPow [a] (p6 + if u.count b = 6 then c else 0) := by
  have hins : ∀ {L R x1 x2 : List α} {p : ℕ}, L ++ wordPow [a] p ++ R = x1 ++ x2 →
      L.length ≤ x1.length → x1.length ≤ L.length + p →
      x1 ++ wordPow [a] c ++ x2 = L ++ wordPow [a] (p + c) ++ R := by
    intro L R x1 x2 p h hlo hhi
    induction c with
    | zero => simpa [wordPow_zero] using h.symm
    | succ c ih =>
      have h1 := insert_a_in_block (L := L) (R := R) (p := p + c) (x1 := x1 ++ wordPow [a] c)
        (x2 := x2) ih.symm
        (by simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega)
        (by simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega)
      rw [wordPow_succ_right]
      simpa [Nat.add_assoc, List.append_assoc] using h1
  have hu_cb : u.count b =
      ((wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++
        wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++
        wordPow [a] p6).take u.length).count b := by
    have h1 := congrArg (List.take u.length) hEq
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact congrArg (List.count b) h1.symm
  rw [take_count_b_seven hab] at hu_cb
  have hlenAll := congrArg List.length hEq
  simp only [List.length_append, List.length_singleton, wordPow_singleton,
    List.length_replicate] at hlenAll
  split_ifs at hu_cb
  all_goals
    first
    | omega
    | (have hk : u.count b = 0 := by omega
       simp only [hk, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
         show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide,
         show (0 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins (L := []) (R := [b] ++ wordPow [a] p1 ++ [b] ++
         wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++
         wordPow [a] p5 ++ [b] ++ wordPow [a] p6) (p := p0) (by simpa [List.append_assoc] using hEq)
         (Nat.zero_le _) (by omega))
    | (have hk : u.count b = 1 := by omega
       simp only [hk, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
         show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 5 by decide,
         show (1 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins (L := wordPow [a] p0 ++ [b])
         (R := [b] ++ wordPow [a] p2 ++ [b] ++ wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++
           wordPow [a] p5 ++ [b] ++ wordPow [a] p6) (p := p1)
         (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))
    | (have hk : u.count b = 2 := by omega
       simp only [hk, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
         show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide,
         show (2 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins (L := wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b])
         (R := [b] ++ wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++
           wordPow [a] p6) (p := p2) (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))
    | (have hk : u.count b = 3 := by omega
       simp only [hk, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
         show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
         show (3 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins
         (L := wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b])
         (R := [b] ++ wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6)
         (p := p3) (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))
    | (have hk : u.count b = 4 := by omega
       simp only [hk, ↓reduceIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
         show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 5 by decide,
         show (4 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins
         (L := wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++
           wordPow [a] p3 ++ [b])
         (R := [b] ++ wordPow [a] p5 ++ [b] ++ wordPow [a] p6)
         (p := p4) (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))
    | (have hk : u.count b = 5 := by omega
       simp only [hk, ↓reduceIte, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
         show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
         show (5 : ℕ) ≠ 6 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins
         (L := wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++
           wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b])
         (R := [b] ++ wordPow [a] p6)
         (p := p5) (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))
    | (have hk : u.count b = 6 := by omega
       simp only [hk, ↓reduceIte, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
         show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide,
         show (6 : ℕ) ≠ 5 by decide, Nat.add_zero]
       simpa [List.append_assoc] using hins
         (L := wordPow [a] p0 ++ [b] ++ wordPow [a] p1 ++ [b] ++ wordPow [a] p2 ++ [b] ++
           wordPow [a] p3 ++ [b] ++ wordPow [a] p4 ++ [b] ++ wordPow [a] p5 ++ [b])
         (R := []) (p := p6) (by simpa [List.append_assoc] using hEq)
         (by simp [wordPow_singleton]; omega) (by simp [wordPow_singleton]; omega))

/-- Indexing helper for a `b`-separated list of `a`-blocks. -/
private theorem getElem_three_b {a b : α} (p0 s1 s2 q0 i : ℕ)
    (hi : i < (wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
      wordPow [a] q0).length) :
    (wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
      wordPow [a] q0)[i]'hi =
      if i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2 then b else a := by
  simp only [wordPow_singleton]
  by_cases h1 : i < p0
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [show ¬ (i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2) by omega]
  · by_cases h2 : i = p0
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [h2]
    · by_cases h3 : i < p0 + 1 + s1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [show ¬ (i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2) by omega]
      · by_cases h4 : i = p0 + 1 + s1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h4]
        · by_cases h5 : i < p0 + 1 + s1 + 1 + s2
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [show ¬ (i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2) by omega]
          · by_cases h6 : i = p0 + 1 + s1 + 1 + s2
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp [h6]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show ¬ (i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2) by omega]

/-- Pumping lemma inside `SLT k` for 3-`b` subwords of the 7-block witness. -/
private theorem slt_pump_three_b_to_four_b {a b : α} {k p0 s1 s2 q0 : ℕ}
    {B I E F : Set (List α)} (hk : 1 ≤ k) (hs1 : k ≤ s1) (hs2 : k ≤ s2)
    (hmem : wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
      wordPow [a] q0 ∈ sltLanguage k B I E F) :
    wordPow [a] (min k p0) ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
      wordPow [a] s2 ++ [b] ++ wordPow [a] (min k q0) ∈ sltLanguage k B I E F := by
  let x2 := wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
    wordPow [a] q0
  let p0' := min k p0
  let q0' := min k q0
  let y2 := wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
    wordPow [a] s2 ++ [b] ++ wordPow [a] q0'
  have hx2_len : x2.length = p0 + 1 + s1 + 1 + s2 + 1 + q0 := by
    simp only [x2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hy2_len : y2.length = p0' + 1 + s1 + 1 + s2 + 1 + s2 + 1 + q0' := by
    simp only [y2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hy2_get : ∀ i (hi : i < y2.length),
      y2[i]'hi = if i = p0' ∨ i = p0' + 1 + s1 ∨ i = p0' + 1 + s1 + 1 + s2 ∨
          i = p0' + 1 + s1 + 1 + s2 + 1 + s2 then b else a := by
    intro i hi
    by_cases hpre : i < p0' + 1 + s1 + 1 + s2 + 1 + s2
    · have hy_split : y2 = (wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++
          wordPow [a] s2 ++ [b] ++ wordPow [a] s2) ++ ([b] ++ wordPow [a] q0') := by
        simp [y2, List.append_assoc]
      have hlenP : (wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
          wordPow [a] s2).length = p0' + 1 + s1 + 1 + s2 + 1 + s2 := by
        simp [wordPow_singleton]; omega
      have hg := congrArg (fun l ↦ l[i]?) hy_split
      rw [List.getElem?_eq_getElem hi, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg
      rw [hg, getElem_three_b]
      have hiff : (i = p0' ∨ i = p0' + 1 + s1 ∨ i = p0' + 1 + s1 + 1 + s2) ↔
          (i = p0' ∨ i = p0' + 1 + s1 ∨ i = p0' + 1 + s1 + 1 + s2 ∨
          i = p0' + 1 + s1 + 1 + s2 + 1 + s2) := by omega
      simp [hiff]
    · simp only [y2, wordPow_singleton]
      by_cases h8 : i = p0' + 1 + s1 + 1 + s2 + 1 + s2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [h8]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (i = p0' ∨ i = p0' + 1 + s1 ∨ i = p0' + 1 + s1 + 1 + s2 ∨
          i = p0' + 1 + s1 + 1 + s2 + 1 + s2) by omega]
  rw [mem_sltLanguage_of_ge (by omega : k ≤ x2.length)] at hmem
  rw [mem_sltLanguage_of_ge (by omega : k ≤ y2.length)]
  refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
  · have hEq : y2.take k = x2.take k := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 _
        have hik : i < k := by simp [hy2_len] at hi1; omega
        rw [List.getElem_take, List.getElem_take, hy2_get, getElem_three_b]
        have hp' : p0' = min k p0 := rfl
        have hiff : (i = p0' ∨ i = p0' + 1 + s1 ∨ i = p0' + 1 + s1 + 1 + s2 ∨
            i = p0' + 1 + s1 + 1 + s2 + 1 + s2) ↔
            (i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2) := by omega
        simp [hiff]
    rw [hEq]; exact hmem.1
  · by_cases hleft : j + k ≤ p0' + 1 + s1 + 1 + s2
    · let j' := j + (p0 - p0')
      have hEq : (y2.drop j).take k = (x2.drop j').take k := by
        apply List.ext_getElem
        · simp [hx2_len, hy2_len]; omega
        · intro i hi1 _
          have hik : i < k := by simp [hy2_len] at hi1; omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
            hy2_get, getElem_three_b]
          have hp' : p0' ≤ p0 := Nat.min_le_right k p0
          have hiff : (j + i = p0' ∨ j + i = p0' + 1 + s1 ∨ j + i = p0' + 1 + s1 + 1 + s2 ∨
              j + i = p0' + 1 + s1 + 1 + s2 + 1 + s2) ↔
              (j' + i = p0 ∨ j' + i = p0 + 1 + s1 ∨ j' + i = p0 + 1 + s1 + 1 + s2) := by
            simp only [j']; omega
          simp [hiff]
      rw [hEq]; exact hmem.2.1 j' (by simp only [j']; omega) (by simp only [j', p0']; omega)
    · let j' := j + p0 - p0' - (s2 + 1)
      have hEq : (y2.drop j).take k = (x2.drop j').take k := by
        apply List.ext_getElem
        · simp [hx2_len, hy2_len]; omega
        · intro i hi1 _
          have hik : i < k := by simp [hy2_len] at hi1; omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
            hy2_get, getElem_three_b]
          have hp' : p0' ≤ p0 := Nat.min_le_right k p0
          have hiff : (j + i = p0' ∨ j + i = p0' + 1 + s1 ∨ j + i = p0' + 1 + s1 + 1 + s2 ∨
              j + i = p0' + 1 + s1 + 1 + s2 + 1 + s2) ↔
              (j' + i = p0 ∨ j' + i = p0 + 1 + s1 ∨ j' + i = p0 + 1 + s1 + 1 + s2) := by
            simp only [j']; omega
          simp [hiff]
      rw [hEq]
      exact hmem.2.1 j' (by simp only [j', p0']; omega) (by simp only [j']; omega)
  · have hEq : y2.drop (y2.length - k) = x2.drop (x2.length - k) := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 _
        have hik : i < k := by simp [hy2_len] at hi1; omega
        rw [List.getElem_drop, List.getElem_drop, hy2_get, getElem_three_b]
        have hq' : q0' = min k q0 := rfl
        have hiff : (y2.length - k + i = p0' ∨ y2.length - k + i = p0' + 1 + s1 ∨
            y2.length - k + i = p0' + 1 + s1 + 1 + s2 ∨
            y2.length - k + i = p0' + 1 + s1 + 1 + s2 + 1 + s2) ↔
            (x2.length - k + i = p0 ∨ x2.length - k + i = p0 + 1 + s1 ∨
            x2.length - k + i = p0 + 1 + s1 + 1 + s2) := by omega
        simp [hiff]
    rw [hEq]; exact hmem.2.2

/-- Pure arithmetic helper: if adding `c1` to block `i` and `c2` to block `j` (`i ≤ j ≤ 6`,
`c1 + c2 ≥ 1`) transforms `(r1, r2, r3, r1 + r4, r2, r3, r4)` into `(M, M, M, 2M, M, M, M)`,
then `(i, j) ∈ {(0, 3), (1, 4), (2, 5), (3, 6)}` and `c1 ≥ 1, c2 ≥ 1`. -/
private theorem seven_block_delta_cases {i j c1 c2 r1 r2 r3 r4 M : ℕ}
    (hij : i ≤ j) (hj6 : j ≤ 6) (hpos : 1 ≤ c1 + c2)
    (h0 : M = (r1 + if i = 0 then c1 else 0) + if j = 0 then c2 else 0)
    (h1 : M = (r2 + if i = 1 then c1 else 0) + if j = 1 then c2 else 0)
    (h2 : M = (r3 + if i = 2 then c1 else 0) + if j = 2 then c2 else 0)
    (h3 : 2 * M = (r1 + r4 + if i = 3 then c1 else 0) + if j = 3 then c2 else 0)
    (h4 : M = (r2 + if i = 4 then c1 else 0) + if j = 4 then c2 else 0)
    (h5 : M = (r3 + if i = 5 then c1 else 0) + if j = 5 then c2 else 0)
    (h6 : M = (r4 + if i = 6 then c1 else 0) + if j = 6 then c2 else 0) :
    ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 6)) ∧
      1 ≤ c1 ∧ 1 ≤ c2 := by
  have hi6 : i ≤ 6 := le_trans hij hj6
  interval_cases i <;> interval_cases j <;> simp at h0 h1 h2 h3 h4 h5 h6 ⊢ <;> omega

private theorem getElem_seven_b_symm {a b : α} (M t : ℕ)
    (ht : t < (wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] M).length) :
    (wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] M)[t]'ht =
      if t = M ∨ t = 2 * M + 1 ∨ t = 3 * M + 2 ∨ t = 5 * M + 3 ∨
          t = 6 * M + 4 ∨ t = 7 * M + 5 then b else a := by
  let w := wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
    wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M
  let wL := wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
    wordPow [a] (2 * M)
  let wR := wordPow [a] 0 ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
    wordPow [a] M
  have hwLR : w = wL ++ wR := by
    have h2 : M + M = 2 * M := by omega
    simp [w, wL, wR, h2, wordPow_zero, List.append_assoc]
  have hlenL : wL.length = 5 * M + 3 := by simp [wL, wordPow_singleton]; omega
  have hlenR : wR.length = 3 * M + 3 := by simp [wR, wordPow_singleton]; omega
  have hg := congrArg (fun l ↦ l[t]?) hwLR
  rw [List.getElem?_eq_getElem ht] at hg
  by_cases hltL : t < 5 * M + 3
  · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hg
    rw [hg, getElem_three_b]
    have hiff : (t = M ∨ t = M + 1 + M ∨ t = M + 1 + M + 1 + M) ↔
        (t = M ∨ t = 2 * M + 1 ∨ t = 3 * M + 2 ∨ t = 5 * M + 3 ∨
        t = 6 * M + 4 ∨ t = 7 * M + 5) := by omega
    simp [hiff]
  · have htr : t - wL.length < wR.length := by
      have ht' : t < w.length := ht
      have hlen : w.length = wL.length + wR.length := by rw [hwLR, List.length_append]
      omega
    rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem htr,
      Option.some.injEq] at hg
    rw [hg, getElem_three_b]
    have hiff : (t - wL.length = 0 ∨ t - wL.length = 0 + 1 + M ∨
        t - wL.length = 0 + 1 + M + 1 + M) ↔
        (t = M ∨ t = 2 * M + 1 ∨ t = 3 * M + 2 ∨ t = 5 * M + 3 ∨
        t = 6 * M + 4 ∨ t = 7 * M + 5) := by omega
    simp [hiff]

private theorem langICOrdNotSLT_mem_ic_ord {a b : α} (hab : a ≠ b) :
    langICOrdNotSLT a b ∈ IC ORD := by
    classical
    -- Part 1: `langICOrdNotSLT a b ∈ IC ORD`
    let V : Finset α := {a, b}
    have haV : a ∈ V := by simp [V]
    have hbV : b ∈ V := by simp [V]
    let S : Language α := {w : List α | w ∈ alphabetStar V ∧ w.count b = 3}
    let p : SelectionPair α := ⟨S, [([a], [a])]⟩
    let ax : List α := [a, b, a, b, a, b, a, a, b, a, b, a, b, a]
    let G : ContextualGrammar α := ⟨V, [p], [ax]⟩
    have hValid : ValidGrammar ORD G := by
      rw [validGrammar_iff]
      refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
      · simp only [G, List.mem_singleton] at hw; subst hw
        exact mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> first | exact haV | exact hbV)
      · simp only [G, List.mem_singleton] at hq; subst hq
        refine ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), exactCountB_mem_ord 3,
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
        exact ⟨1, 1, 1, 1, le_refl 1, le_refl 1, le_refl 1, le_refl 1, by
          simp [ax, wordPow_succ]⟩
      · intro x y _ hxL hstep
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        simp only [G, List.mem_singleton] at hq; subst hq
        simp only [p, List.mem_singleton] at hctx; subst hctx
        rcases hxL with ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, rfl⟩
        have hstep1 := insert_apow_in_seven hab (c := 1) (u := x1) (v := x2 ++ x3)
          (by simpa [List.append_assoc] using hxEq)
        have hstep2 := insert_apow_in_seven hab (c := 1) (u := x1 ++ [a] ++ x2) (v := x3)
          (by simpa [wordPow_one, List.append_assoc] using hstep1.symm)
        have hcb12 : (x1 ++ [a] ++ x2).count b = x1.count b + 3 := by
          simp only [List.count_append, List.count_singleton, beq_iff_eq, hab, ↓reduceIte, hx2S.2,
            Nat.add_zero]
        have hcb1_le : x1.count b ≤ 3 := by
          have h1 := congrArg (List.count b) hxEq
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, wordPow_singleton,
            List.count_replicate, beq_iff_eq, hab, ↓reduceIte, hx2S.2] at h1
          omega
        rw [wordPow_one] at hstep2
        rw [hcb12] at hstep2
        interval_cases h0 : x1.count b
        · refine ⟨r1 + 1, r2, r3, r4, by omega, hr2, hr3, hr4, ?_⟩
          rw [show r1 + 1 + r4 = r1 + r4 + 1 by omega]
          simpa [List.append_assoc] using hstep2
        · refine ⟨r1, r2 + 1, r3, r4, hr1, by omega, hr3, hr4, ?_⟩
          simpa [List.append_assoc] using hstep2
        · refine ⟨r1, r2, r3 + 1, r4, hr1, hr2, by omega, hr4, ?_⟩
          simpa [List.append_assoc] using hstep2
        · refine ⟨r1, r2, r3, r4 + 1, hr1, hr2, hr3, by omega, ?_⟩
          rw [show r1 + (r4 + 1) = r1 + r4 + 1 by omega]
          simpa [List.append_assoc] using hstep2
    · rintro ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, rfl⟩
      obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le hr1
      obtain ⟨d2, rfl⟩ := Nat.exists_eq_add_of_le hr2
      obtain ⟨d3, rfl⟩ := Nat.exists_eq_add_of_le hr3
      obtain ⟨d4, rfl⟩ := Nat.exists_eq_add_of_le hr4
      clear hr1 hr2 hr3 hr4
      have hsel3 : ∀ s1 s2 : ℕ, [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ∈ S := by
        intro s1 s2
        refine ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_append, List.mem_singleton, wordPow_singleton,
              List.mem_replicate] at hz
            rcases hz with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl <;>
              first | exact haV | exact hbV),
          by simp [wordPow_singleton, List.count_replicate, hab]⟩
      induction d1 with
      | zero =>
        induction d2 with
        | zero =>
          induction d3 with
          | zero =>
            induction d4 with
            | zero =>
              exact axiom_mem_intLanguage (by simp [G, ax, wordPow_succ])
            | succ d4 ih =>
              have hEq : wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++
                  wordPow [a] (1 + (1 + (d4 + 1))) ++ [b] ++ wordPow [a] 1 ++ [b] ++
                  wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + (d4 + 1)) =
                  (wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++
                    wordPow [a] (1 + (1 + d4))) ++ [a] ++
                    ([b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b]) ++ [a] ++
                    wordPow [a] (1 + d4) := by
                have h1 : wordPow [a] (1 + (1 + (d4 + 1))) = wordPow [a] (1 + (1 + d4)) ++ [a] := by
                  rw [show 1 + (1 + (d4 + 1)) = (1 + (1 + d4)) + 1 by omega, wordPow_succ_right]
                have h2 : wordPow [a] (1 + (d4 + 1)) = [a] ++ wordPow [a] (1 + d4) := by
                  rw [show 1 + (d4 + 1) = (1 + d4) + 1 by omega, wordPow_succ]
                rw [h1, h2]; simp [List.append_assoc]
              rw [hEq]
              exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
                wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++
                  wordPow [a] (1 + (1 + d4)),
                [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b],
                wordPow [a] (1 + d4),
                by simp [List.append_assoc], p, by simp [G], hsel3 1 1, ([a], [a]), by simp [p],
                rfl⟩)
          | succ d3 ih =>
            have hEq : wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++
                wordPow [a] (1 + (d3 + 1)) ++ [b] ++ wordPow [a] (1 + (1 + d4)) ++ [b] ++
                wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + (d3 + 1)) ++ [b] ++
                wordPow [a] (1 + d4) =
                (wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d3)) ++ [a] ++
                  ([b] ++ wordPow [a] (1 + (1 + d4)) ++ [b] ++ wordPow [a] 1 ++ [b]) ++ [a] ++
                  (wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + d4)) := by
              have h1 : wordPow [a] (1 + (d3 + 1)) = wordPow [a] (1 + d3) ++ [a] := by
                rw [show 1 + (d3 + 1) = (1 + d3) + 1 by omega, wordPow_succ_right]
              have h2 : wordPow [a] (1 + (d3 + 1)) = [a] ++ wordPow [a] (1 + d3) := by
                rw [show 1 + (d3 + 1) = (1 + d3) + 1 by omega, wordPow_succ]
              conv_lhs =>
                arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2
                rw [h1]
              rw [h2]; simp [List.append_assoc]
            rw [hEq]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
              wordPow [a] 1 ++ [b] ++ wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d3),
              [b] ++ wordPow [a] (1 + (1 + d4)) ++ [b] ++ wordPow [a] 1 ++ [b],
              wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + d4),
              by simp [List.append_assoc], p, by simp [G], hsel3 (1 + (1 + d4)) 1,
              ([a], [a]), by simp [p], rfl⟩)
        | succ d2 ih =>
          have hEq : wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + (d2 + 1)) ++ [b] ++
              wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + (1 + d4)) ++ [b] ++
              wordPow [a] (1 + (d2 + 1)) ++ [b] ++ wordPow [a] (1 + d3) ++ [b] ++
              wordPow [a] (1 + d4) =
              (wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d2)) ++ [a] ++
                ([b] ++ wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + (1 + d4)) ++ [b]) ++
                [a] ++ (wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3) ++ [b] ++
                  wordPow [a] (1 + d4)) := by
            have h1 : wordPow [a] (1 + (d2 + 1)) = wordPow [a] (1 + d2) ++ [a] := by
              rw [show 1 + (d2 + 1) = (1 + d2) + 1 by omega, wordPow_succ_right]
            have h2 : wordPow [a] (1 + (d2 + 1)) = [a] ++ wordPow [a] (1 + d2) := by
              rw [show 1 + (d2 + 1) = (1 + d2) + 1 by omega, wordPow_succ]
            conv_lhs =>
              arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2
              rw [h1]
            rw [h2]; simp [List.append_assoc]
          rw [hEq]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
            wordPow [a] 1 ++ [b] ++ wordPow [a] (1 + d2),
            [b] ++ wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + (1 + d4)) ++ [b],
            wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + d4),
            by simp [List.append_assoc], p, by simp [G], hsel3 (1 + d3) (1 + (1 + d4)),
            ([a], [a]), by simp [p], rfl⟩)
      | succ d1 ih =>
        have hEq : wordPow [a] (1 + (d1 + 1)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
            wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + (d1 + 1) + (1 + d4)) ++ [b] ++
            wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3) ++ [b] ++
            wordPow [a] (1 + d4) =
            wordPow [a] (1 + d1) ++ [a] ++
              ([b] ++ wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3) ++ [b]) ++ [a] ++
              (wordPow [a] (1 + d1 + (1 + d4)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
                wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + d4)) := by
          rw [show 1 + (d1 + 1) = (1 + d1) + 1 by omega, wordPow_succ_right,
            show 1 + d1 + 1 + (1 + d4) = (1 + d1 + (1 + d4)) + 1 by omega, wordPow_succ]
          simp [List.append_assoc]
        rw [hEq]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨
          wordPow [a] (1 + d1),
          [b] ++ wordPow [a] (1 + d2) ++ [b] ++ wordPow [a] (1 + d3) ++ [b],
          wordPow [a] (1 + d1 + (1 + d4)) ++ [b] ++ wordPow [a] (1 + d2) ++ [b] ++
            wordPow [a] (1 + d3) ++ [b] ++ wordPow [a] (1 + d4),
          by simp [List.append_assoc], p, by simp [G], hsel3 (1 + d2) (1 + d3),
          ([a], [a]), by simp [p], rfl⟩)

private theorem extract_three_b_from_seven [DecidableEq α] {a b : α} (hab : a ≠ b)
    {M : ℕ} {u x2 v : List α}
    (hEq : wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] M = u ++ x2 ++ v)
    (hcb2 : x2.count b = 3) :
    ∃ p0 s1 s2 q0 : ℕ, M ≤ s1 ∧ M ≤ s2 ∧
      x2 = wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
        wordPow [a] q0 := by
  let w := wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
    wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M
  have hlenW : w.length = 8 * M + 6 := by
    simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]; omega
  have hlenEq : 8 * M + 6 = u.length + x2.length + v.length := by
    have h := congrArg List.length hEq
    change w.length = _ at h
    rw [hlenW] at h
    simp only [List.length_append] at h; omega
  have hx2_from_w : ∀ (p0 s1 s2 q0 : ℕ),
      x2.length = p0 + 1 + s1 + 1 + s2 + 1 + q0 →
      (∀ i (hi : i < x2.length),
        w[u.length + i]'(by rw [hlenW]; omega) =
          if i = p0 ∨ i = p0 + 1 + s1 ∨ i = p0 + 1 + s1 + 1 + s2 then b else a) →
      x2 = wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
        wordPow [a] q0 := by
    intro p0 s1 s2 q0 hlen2 hgetw
    apply List.ext_getElem
    · simp [wordPow_singleton, hlen2]; omega
    · intro i hi1 _
      have hltw : u.length + i < w.length := by rw [hlenW]; omega
      have hg := congrArg (fun l ↦ l[u.length + i]?) (show w = u ++ (x2 ++ v) by
        simpa [w, List.append_assoc] using hEq)
      rw [List.getElem?_eq_getElem hltw,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
      rw [← hg, hgetw i hi1, getElem_three_b]
  have hsp := split_six_b hab hEq hcb2
  rcases hsp with ⟨hlo, hhi1, hhi2⟩ | ⟨hlo1, hlo2, hhi1, hhi2⟩ |
    ⟨hlo1, hlo2, hhi1, hhi2⟩ | ⟨hlo1, hlo2, hhi1⟩
  · refine ⟨M - u.length, M, M, (u ++ x2).length - (3 * M + 3), le_refl M, le_refl M,
      hx2_from_w _ _ _ _ (by simp only [List.length_append] at hlo hhi1 hhi2 ⊢; omega)
        (fun i hi ↦ by
          rw [getElem_seven_b_symm]
          have hiff : (u.length + i = M ∨ u.length + i = 2 * M + 1 ∨ u.length + i = 3 * M + 2 ∨
              u.length + i = 5 * M + 3 ∨ u.length + i = 6 * M + 4 ∨ u.length + i = 7 * M + 5) ↔
              (i = M - u.length ∨ i = M - u.length + 1 + M ∨
              i = M - u.length + 1 + M + 1 + M) := by
            simp only [List.length_append] at hlo hhi1 hhi2 ⊢; omega
          simp [hiff])⟩
  · refine ⟨2 * M + 1 - u.length, M, 2 * M, (u ++ x2).length - (5 * M + 4), le_refl M, by omega,
      hx2_from_w _ _ _ _ (by simp only [List.length_append] at hlo1 hlo2 hhi1 hhi2 ⊢; omega)
        (fun i hi ↦ by
          rw [getElem_seven_b_symm]
          have hiff : (u.length + i = M ∨ u.length + i = 2 * M + 1 ∨ u.length + i = 3 * M + 2 ∨
              u.length + i = 5 * M + 3 ∨ u.length + i = 6 * M + 4 ∨ u.length + i = 7 * M + 5) ↔
              (i = 2 * M + 1 - u.length ∨ i = 2 * M + 1 - u.length + 1 + M ∨
              i = 2 * M + 1 - u.length + 1 + M + 1 + 2 * M) := by
            simp only [List.length_append] at hlo1 hlo2 hhi1 hhi2 ⊢; omega
          simp [hiff])⟩
  · refine ⟨3 * M + 2 - u.length, 2 * M, M, (u ++ x2).length - (6 * M + 5), by omega, le_refl M,
      hx2_from_w _ _ _ _ (by simp only [List.length_append] at hlo1 hlo2 hhi1 hhi2 ⊢; omega)
        (fun i hi ↦ by
          rw [getElem_seven_b_symm]
          have hiff : (u.length + i = M ∨ u.length + i = 2 * M + 1 ∨ u.length + i = 3 * M + 2 ∨
              u.length + i = 5 * M + 3 ∨ u.length + i = 6 * M + 4 ∨ u.length + i = 7 * M + 5) ↔
              (i = 3 * M + 2 - u.length ∨ i = 3 * M + 2 - u.length + 1 + 2 * M ∨
              i = 3 * M + 2 - u.length + 1 + 2 * M + 1 + M) := by
            simp only [List.length_append] at hlo1 hlo2 hhi1 hhi2 ⊢; omega
          simp [hiff])⟩
  · refine ⟨5 * M + 3 - u.length, M, M, (u ++ x2).length - (7 * M + 6), le_refl M, le_refl M,
      hx2_from_w _ _ _ _ (by simp only [List.length_append] at hlo1 hlo2 hhi1 ⊢; omega)
        (fun i hi ↦ by
          rw [getElem_seven_b_symm]
          have hiff : (u.length + i = M ∨ u.length + i = 2 * M + 1 ∨ u.length + i = 3 * M + 2 ∨
              u.length + i = 5 * M + 3 ∨ u.length + i = 6 * M + 4 ∨ u.length + i = 7 * M + 5) ↔
              (i = 5 * M + 3 - u.length ∨ i = 5 * M + 3 - u.length + 1 + M ∨
              i = 5 * M + 3 - u.length + 1 + M + 1 + M) := by
            simp only [List.length_append] at hlo1 hlo2 hhi1 ⊢; omega
          simp [hiff])⟩

private theorem langICOrdNotSLT_not_mem_ic_sltAll {a b : α} (hab : a ≠ b) :
    langICOrdNotSLT a b ∉ IC SLTAll := by
    classical
    -- Part 2: `langICOrdNotSLT a b ∉ IC SLTAll`
    intro hSLT
    rw [mem_ic_iff] at hSLT
    rcases hSLT with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G'.rules → 1 ≤ k ∧ ∃ B I E F : Set (List α),
          p.selection = sltLanguage k B I E F := by
      intro p
      by_cases hp : p ∈ G'.rules
      · have hAll := (hValid.2 p hp).2.1
        rw [mem_sltAll_iff] at hAll
        rcases hAll with ⟨U, hOn⟩
        rcases isSLTAllOn_iff.mp hOn with ⟨k, hk, hSLTOn⟩
        rcases isSLTOn_iff.mp hSLTOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
        exact ⟨k, fun _ ↦ ⟨hk, ↑B, ↑I, ↑E, ↑F, hSEq⟩⟩
      · exact ⟨1, fun h ↦ False.elim (hp h)⟩
    choose kFn hkFn using hK
    let K : ℕ := G'.rules.foldr (fun p m ↦ max (kFn p) m) 1
    have hleK : ∀ p ∈ G'.rules, kFn p ≤ K := by
      intro p hp
      have haux : ∀ l : List (SelectionPair α), p ∈ l →
          kFn p ≤ l.foldr (fun q m ↦ max (kFn q) m) 1 := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons q qs ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hl with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ih hmem) (le_max_right _ _)
      exact haux G'.rules hp
    let G0 : ℕ := grammarMaxSize G'
    let M : ℕ := G0 + K + 3
    let w : List α :=
      wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++
      wordPow [a] (M + M) ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [b] ++ wordPow [a] M
    have hwG : w ∈ intLanguage G' := by
      rw [hEq]
      exact ⟨M, M, M, M, by omega, by omega, by omega, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 8 * M + 6 := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hxL : x ∈ langICOrdNotSLT a b := hEq ▸ hxG
    rcases hxL with ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hxForm⟩
    have hcb_w : w.count b = 6 := by
      simp [w, wordPow_singleton, List.count_replicate, hab]
    have hcb_x : x.count b = 6 := by
      rw [hxForm]; simp [wordPow_singleton, List.count_replicate, hab]
    have hcb_split : w.count b = x.count b + ctx.1.count b + ctx.2.count b := by
      have h1 := congrArg (List.count b) hwx
      have h2 := congrArg (List.count b) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hb1 : b ∉ ctx.1 := List.count_eq_zero.mp (by omega)
    have hb2 : b ∉ ctx.2 := List.count_eq_zero.mp (by omega)
    have hw_ab : ∀ z ∈ w, z = a ∨ z = b := by
      intro z hz
      simp only [w, List.mem_append, List.mem_singleton, wordPow_singleton,
        List.mem_replicate] at hz
      rcases hz with ((((((((((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) |
        ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    have hctx1_eq : ctx.1 = wordPow [a] ctx.1.length := by
      rw [wordPow_singleton]
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun z hz ↦ ?_⟩
      have hzw : z ∈ w := by rw [hwx]; simp [hz]
      rcases hw_ab z hzw with rfl | rfl
      · rfl
      · exact False.elim (hb1 hz)
    have hctx2_eq : ctx.2 = wordPow [a] ctx.2.length := by
      rw [wordPow_singleton]
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun z hz ↦ ?_⟩
      have hzw : z ∈ w := by rw [hwx]; simp [hz]
      rcases hw_ab z hzw with rfl | rfl
      · rfl
      · exact False.elim (hb2 hz)
    have hc_pos : 1 ≤ ctx.1.length + ctx.2.length := by
      have h1 := congrArg List.length hwx
      have h2 := congrArg List.length hxEq
      simp only [List.length_append] at h1 h2; omega
    -- Compute the two block increments via two calls to `insert_apow_in_seven`!
    have hs1 := insert_apow_in_seven hab (c := ctx.1.length) (u := x1) (v := x2 ++ x3)
      (by simpa [List.append_assoc] using hxForm.symm.trans hxEq)
    have hs2 := insert_apow_in_seven hab (c := ctx.2.length) (u := x1 ++ ctx.1 ++ x2) (v := x3)
      (by rw [hctx1_eq]; simpa [List.append_assoc] using hs1.symm)
    have hcb12 : (x1 ++ ctx.1 ++ x2).count b = (x1 ++ x2).count b := by
      simp [List.count_append, List.count_eq_zero.mpr hb1]
    rw [hcb12] at hs2
    rw [← hctx2_eq] at hs2
    have hw_eq2 := hwx.trans hs2
    dsimp only [w] at hw_eq2
    have hblk := seven_block_eq hab hw_eq2
    have hcb_x : x.count b = 6 := by
      rw [hxForm]; simp [wordPow_singleton, List.count_replicate, hab]
    have hbx1_le : x1.count b ≤ 6 := by
      have h1 := congrArg (List.count b) hxEq
      rw [hcb_x] at h1; simp only [List.count_append] at h1; omega
    have hbx12_le : (x1 ++ x2).count b ≤ 6 := by
      have h1 := congrArg (List.count b) hxEq
      rw [hcb_x] at h1; simp only [List.count_append] at h1 ⊢; omega
    have hbx_le : x1.count b ≤ (x1 ++ x2).count b := by rw [List.count_append]; omega
    have hij : (x1.count b = 0 ∧ (x1 ++ x2).count b = 3 ∨
        x1.count b = 1 ∧ (x1 ++ x2).count b = 4 ∨
        x1.count b = 2 ∧ (x1 ++ x2).count b = 5 ∨
        x1.count b = 3 ∧ (x1 ++ x2).count b = 6) ∧
        1 ≤ ctx.1.length ∧ 1 ≤ ctx.2.length :=
      seven_block_delta_cases hbx_le hbx12_le hc_pos
        hblk.1 hblk.2.1 hblk.2.2.1 (by rw [Nat.two_mul]; exact hblk.2.2.2.1)
        hblk.2.2.2.2.1 hblk.2.2.2.2.2.1 hblk.2.2.2.2.2.2
    rcases hij with ⟨hcases_ij, hc1pos, hc2pos⟩
    -- Helper to finish once `x2` has the exact 3-`b` form `a^{p0} b a^{s1} b a^{s2} b a^{q0}`
    have hkill3 : ∀ (p0 s1 s2 q0 : ℕ), M ≤ s1 → M ≤ s2 →
        x2 = wordPow [a] p0 ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
          wordPow [a] q0 → False := by
      intro p0 s1 s2 q0 hs1M hs2M hx2Form
      obtain ⟨hk, B, I, E, F, hSEq⟩ := hkFn p hp
      have hkK : kFn p ≤ K := hleK p hp
      rw [hSEq, hx2Form] at hx2S
      let p0' := min (kFn p) p0
      let q0' := min (kFn p) q0
      let y2 := wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
        wordPow [a] s2 ++ [b] ++ wordPow [a] q0'
      have hy2S : y2 ∈ p.selection := by
        rw [hSEq]; exact slt_pump_three_b_to_four_b hk (by omega) (by omega) hx2S
      let u4 : ℕ := q0' + 1
      let u1 : ℕ := s1 - u4
      have hu1_pos : 1 ≤ u1 := by simp only [u1, u4, q0']; omega
      have hu14 : u1 + u4 = s1 := by simp only [u1, u4, q0']; omega
      have hp0'_le : p0' ≤ s2 := by simp only [p0']; omega
      have hq0'_le : q0' ≤ u4 := by simp only [u4]; omega
      let y : List α :=
        wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
        wordPow [a] (u1 + u4) ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
        wordPow [a] u4
      have hyG : y ∈ intLanguage G' := by
        rw [hEq]; exact ⟨u1, s2, s2, u4, hu1_pos, by omega, by omega, by omega, rfl⟩
      let y1 : List α :=
        wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] (s2 - p0')
      let y3 : List α := wordPow [a] (u4 - q0')
      have hySplit : y = y1 ++ y2 ++ y3 := by
        have hL : wordPow [a] (s2 - p0') ++ wordPow [a] p0' = wordPow [a] s2 := by
          rw [← wordPow_add]; congr 1; omega
        have hR : wordPow [a] q0' ++ wordPow [a] (u4 - q0') = wordPow [a] u4 := by
          rw [← wordPow_add]; congr 1; omega
        simp only [y, y1, y2, y3, hu14]
        calc wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
              wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
              wordPow [a] u4
            = wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                (wordPow [a] (s2 - p0') ++ wordPow [a] p0') ++ [b] ++ wordPow [a] s1 ++ [b] ++
                wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                (wordPow [a] q0' ++ wordPow [a] (u4 - q0')) := by rw [hL, hR]
          _ = (wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] (s2 - p0')) ++
                (wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                  wordPow [a] s2 ++ [b] ++ wordPow [a] q0') ++
                wordPow [a] (u4 - q0') := by simp [List.append_assoc]
      have hbadL : y1 ++ ctx.1 ++ y2 ++ ctx.2 ++ y3 ∈ langICOrdNotSLT a b := by
        rw [← hEq]
        exact intStep_mem_intLanguage hyG (intStep_iff.mpr ⟨y1, y2, y3, hySplit, p, hp, hy2S,
          ctx, hctx, rfl⟩)
      have hbadForm : y1 ++ ctx.1 ++ y2 ++ ctx.2 ++ y3 =
          wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] (s2 + ctx.1.length) ++
          [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
          wordPow [a] (u4 + ctx.2.length) := by
        conv_lhs => rw [hctx1_eq, hctx2_eq]
        have hL : wordPow [a] (s2 - p0') ++ wordPow [a] ctx.1.length ++ wordPow [a] p0' =
            wordPow [a] (s2 + ctx.1.length) := by
          rw [← wordPow_add, ← wordPow_add]; congr 1; omega
        have hR : wordPow [a] q0' ++ wordPow [a] ctx.2.length ++ wordPow [a] (u4 - q0') =
            wordPow [a] (u4 + ctx.2.length) := by
          rw [← wordPow_add, ← wordPow_add]; congr 1; omega
        simp only [y1, y2, y3]
        calc (wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] (s2 - p0')) ++
              wordPow [a] ctx.1.length ++
              (wordPow [a] p0' ++ [b] ++ wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                wordPow [a] s2 ++ [b] ++ wordPow [a] q0') ++
              wordPow [a] ctx.2.length ++ wordPow [a] (u4 - q0')
            = wordPow [a] u1 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                (wordPow [a] (s2 - p0') ++ wordPow [a] ctx.1.length ++ wordPow [a] p0') ++ [b] ++
                wordPow [a] s1 ++ [b] ++ wordPow [a] s2 ++ [b] ++ wordPow [a] s2 ++ [b] ++
                (wordPow [a] q0' ++ wordPow [a] ctx.2.length ++ wordPow [a] (u4 - q0')) := by
              simp [List.append_assoc]
          _ = _ := by rw [hL, hR]
      rcases hbadL with ⟨v1, v2, v3, v4, _, _, _, _, hbadV⟩
      have h7 := seven_block_eq hab (hbadForm.symm.trans hbadV)
      omega
    have hcb2 : x2.count b = 3 := by
      rw [List.count_append] at hcases_ij
      rcases hcases_ij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    obtain ⟨p0, s1, s2, q0, hs1M, hs2M, hx2Form⟩ :=
      extract_three_b_from_seven hab (M := M) (u := x1 ++ ctx.1) (v := ctx.2 ++ x3)
        (by simpa [w, List.append_assoc] using hwx) hcb2
    exact hkill3 p0 s1 s2 q0 hs1M hs2M hx2Form

/-- **Independent Corrected Witness for `IC ORD \ IC SLT ≠ ∅`**:
The 7-block language `langICOrdNotSLT a b` belongs to `IC ORD` and does not belong to `IC SLTAll`.
This replaces the refuted witness of Lemma 4.4 (`l-ic-35`, `main.tex:973-999`) so that the
downstream separations `IC (SLT 1) ⊂ IC ORD` and `IC SLTAll ⊂ IC NC` hold unconditionally. -/
theorem ic_ord_not_slt_witness {a b : α} (hab : a ≠ b) :
    langICOrdNotSLT a b ∈ IC ORD ∧ langICOrdNotSLT a b ∉ IC SLTAll :=
  ⟨langICOrdNotSLT_mem_ic_ord hab, langICOrdNotSLT_not_mem_ic_sltAll hab⟩

end Papers.arxiv_2208_14725
