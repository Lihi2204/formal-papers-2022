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
import Mathlib.Tactic.Linarith

/-!
# Internal Contextual Grammars: Power-Separating vs. Non-Counting (Figure 3, Part F)

This module proves the upper-hierarchy separation `IC PS \ IC NC ≠ ∅` needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1165-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `ic_ps_not_nc`: `∃ L, L ∈ IC PS ∧ L ∉ IC NC`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-- Helper: `{x^{2k} | k ≥ 0} = ({[x, x]}∗)`. -/
private theorem kstar_double_eq (x : α) :
    (({[x, x]} : Language α)∗) = {w : List α | ∃ k : ℕ, w = wordPow [x] (2 * k)} := by
  ext w
  simp only [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => exact ⟨0, by simp [wordPow_zero]⟩
    | cons u us ih =>
      have hu : u = [x, x] := hL u (List.mem_cons_self)
      obtain ⟨k, hk⟩ := ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))
      refine ⟨k + 1, ?_⟩
      rw [List.flatten_cons, hu, hk, show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
        wordPow_add, wordPow_add, wordPow_one]
      simp
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [x, x], ?_, fun u hu ↦ (List.mem_replicate.mp hu).2⟩
    induction k with
    | zero => simp [wordPow_zero]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
        wordPow_add, wordPow_add, wordPow_one]
      simp

/-- Helper: `{x y^{2m + r0} z | m ≥ 1}` is regular and power-separating (since `count x = 1`). -/
private theorem double_parity_mem_ps {V : Finset α} {x y z : α} (r0 : ℕ)
    (hxV : x ∈ V) (hyV : y ∈ V) (hzV : z ∈ V) (hxy : x ≠ y) (hxz : x ≠ z) :
    IsPowerSeparatingOn V
      ({w : List α | ∃ m : ℕ, 1 ≤ m ∧ w = [x] ++ wordPow [y] (2 * m + r0) ++ [z]} :
        Language α) := by
  classical
  let S : Language α :=
    {w : List α | ∃ m : ℕ, 1 ≤ m ∧ w = [x] ++ wordPow [y] (2 * m + r0) ++ [z]}
  have hO : OverAlphabet V S := overAlphabet_iff.mpr (fun w hw ↦ by
    rcases hw with ⟨m, _, rfl⟩
    exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
      ⟨mem_alphabetStar.mpr (fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hxV),
       wordPow_singleton_mem_alphabetStar hyV (2 * m + r0)⟩,
      mem_alphabetStar.mpr (fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hzV)⟩)
  have hEq : S = ({[x]} : Language α) * ({wordPow [y] (2 + r0)} : Language α) *
      (({[y, y]} : Language α)∗) * ({[z]} : Language α) := by
    ext w
    simp only [Language.mem_mul, kstar_double_eq]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨[x] ++ wordPow [y] (2 * m + r0), ⟨[x] ++ wordPow [y] (2 + r0),
        ⟨[x], rfl, wordPow [y] (2 + r0), rfl, rfl⟩,
        wordPow [y] (2 * (m - 1)), ⟨m - 1, rfl⟩, ?_⟩, [z], rfl, rfl⟩
      have h2m : wordPow [y] (2 * m + r0) =
          wordPow [y] (2 + r0) ++ wordPow [y] (2 * (m - 1)) := by
        rw [← wordPow_add]; congr 1; omega
      rw [h2m]; simp
    · rintro ⟨_, ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨k, rfl⟩, rfl⟩, _, rfl, rfl⟩
      refine ⟨k + 1, by omega, ?_⟩
      have h2m : wordPow [y] (2 + r0) ++ wordPow [y] (2 * k) =
          wordPow [y] (2 * (k + 1) + r0) := by
        rw [← wordPow_add]; congr 1; omega
      rw [← h2m]; simp [List.append_assoc]
  have hReg : S.IsRegular := by
    rw [hEq]
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char x)
          (isRegular_singleton (wordPow [y] (2 + r0))))
        (Cslib.Language.IsRegular.kstar (isRegular_singleton [y, y])))
      (Cslib.Language.IsRegular.char z)
  refine isPowerSeparatingOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hO, hReg⟩, 2, by omega, fun u ↦ ?_⟩
  left
  intro n hn ⟨m, _, hEq'⟩
  have hcnt : ∀ (k : ℕ) (l : List α), (wordPow l k).count x = k * l.count x := fun k l ↦ by
    induction k with
    | zero => simp [wordPow_zero]
    | succ k ih => rw [wordPow_succ, List.count_append, ih]; ring
  have h1 := congrArg (List.count x) hEq'
  rw [hcnt n u] at h1
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
    wordPow_singleton, List.count_replicate, hxy.symm, hxz.symm, ↓reduceIte] at h1
  have hcx0 : u.count x = 0 ∨ 1 ≤ u.count x := by omega
  rcases hcx0 with h0 | h1'
  · rw [h0] at h1; simp at h1
  · have : 2 ≤ n * u.count x := by nlinarith
    omega

/-! ## `IC PS \ IC NC ≠ ∅` -/

/-- Element lookup in `a^p b^q c^s d^t`. -/
private theorem getElem_four_wordPow {a b c d : α} {p q s t i : ℕ}
    (hi : i < (wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t).length) :
    (wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t)[i]'hi =
      if i < p then a else if i < p + q then b else if i < p + q + s then c else d := by
  by_cases h1 : i < p
  · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
      List.getElem_append_left (by simp [wordPow_singleton]; omega),
      List.getElem_append_left (by simp [wordPow_singleton]; omega)]
    simp [wordPow_singleton, h1]
  · by_cases h2 : i < p + q
    · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_right (by simp [wordPow_singleton]; omega)]
      simp [wordPow_singleton, h1, h2]
    · by_cases h3 : i < p + q + s
      · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
          List.getElem_append_right (by simp [wordPow_singleton]; omega)]
        simp [wordPow_singleton, h1, h2, h3]
      · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
        simp [wordPow_singleton, h1, h2, h3]

/-- Helper: matching `[a] ++ b^r ++ [c]` inside `a^p b^q c^s d^t` (`p, q, s, t ≥ 1`). -/
private theorem match_abc_block {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    {p q s t r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (_ht : 1 ≤ t)
    {x1 x3 : List α}
    (hxEq : wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t =
      x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3) :
    r = q ∧ x1 = wordPow [a] (p - 1) ∧ x3 = wordPow [c] (s - 1) ++ wordPow [d] t := by
  let lhs := wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t
  have hax1 : x1.length = p - 1 := by
    have hltA : x1.length < lhs.length := by dsimp only [lhs]; rw [hxEq]; simp
    have hA : lhs[x1.length]'hltA = a := by
      have hg := congrArg (fun l ↦ l[x1.length]?) (show lhs =
          x1 ++ (a :: (wordPow [b] r ++ [c] ++ x3)) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    have hlt_p : x1.length < p := by
      rw [getElem_four_wordPow] at hA; split_ifs at hA
      · omega
      · exact False.elim (hab hA.symm)
      · exact False.elim (hac hA.symm)
      · exact False.elim (had hA.symm)
    have hltN : x1.length + 1 < lhs.length := by dsimp only [lhs]; rw [hxEq]; simp
    have hnext : lhs[x1.length + 1]'hltN ≠ a := by
      have hg := congrArg (fun l ↦ l[x1.length + 1]?) (show lhs =
          x1 ++ (a :: (wordPow [b] r ++ [c] ++ x3)) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltN, List.getElem?_append_right (Nat.le_succ _),
        show x1.length + 1 - x1.length = 1 by omega, List.getElem?_cons_succ] at hg
      cases r with
      | zero =>
        simp only [wordPow_zero, List.nil_append, List.cons_append,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg ▸ hac.symm
      | succ r =>
        simp only [wordPow_succ, List.append_assoc, List.cons_append,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg ▸ hab.symm
    by_contra hne
    rw [getElem_four_wordPow] at hnext
    simp only [show x1.length + 1 < p by omega, ↓reduceIte] at hnext
    exact hnext rfl
  have hrEq : r = q := by
    have hltC : x1.length + 1 + r < lhs.length := by
      dsimp only [lhs]; rw [hxEq]; simp [wordPow_singleton]; omega
    have hC : lhs[x1.length + 1 + r]'hltC = c := by
      have hg := congrArg (fun l ↦ l[x1.length + 1 + r]?) (show lhs =
          (x1 ++ [a] ++ wordPow [b] r) ++ (c :: x3) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltC,
        List.getElem?_append_right (by simp [wordPow_singleton]; omega),
        show x1.length + 1 + r - (x1 ++ [a] ++ wordPow [b] r).length = 0 by
          simp [wordPow_singleton]; omega,
        List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    by_contra hne
    rcases Nat.lt_or_gt.mp hne with hlt | hgt
    · rw [getElem_four_wordPow] at hC
      simp only [show ¬ x1.length + 1 + r < p by omega,
        show x1.length + 1 + r < p + q by omega, ↓reduceIte] at hC
      exact hbc hC
    · have hltB : x1.length + 1 + q < lhs.length := by
        dsimp only [lhs]; rw [hxEq]; simp [wordPow_singleton]; omega
      have hB1 : lhs[x1.length + 1 + q]'hltB = b := by
        have hg := congrArg (fun l ↦ l[x1.length + 1 + q]?) (show lhs =
            (x1 ++ [a]) ++ (wordPow [b] r ++ ([c] ++ x3)) by
          simpa [lhs, List.append_assoc] using hxEq)
        rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (by simp),
          show x1.length + 1 + q - (x1 ++ [a]).length = q by simp,
          List.getElem?_append_left (by simp [wordPow_singleton]; omega),
          wordPow_singleton, List.getElem?_replicate] at hg
        simp only [hgt, ↓reduceIte, Option.some.injEq] at hg
        exact hg
      rw [getElem_four_wordPow] at hB1
      simp only [show ¬ x1.length + 1 + q < p by omega,
        show ¬ x1.length + 1 + q < p + q by omega,
        show x1.length + 1 + q < p + q + s by omega, ↓reduceIte] at hB1
      exact hbc hB1.symm
  rw [hrEq] at hxEq ⊢
  have hx1_eq : x1 = wordPow [a] (p - 1) := by
    have h1 := congrArg (List.take (p - 1)) hxEq
    rw [List.append_assoc (wordPow [a] p), List.append_assoc (wordPow [a] p),
      List.take_append_of_le_length (by simp [wordPow_singleton]),
      wordPow_singleton, List.take_replicate, min_eq_left (by omega),
      List.append_assoc x1, List.take_append_of_le_length (by omega),
      show x1.take (p - 1) = x1 by rw [← hax1, List.take_length]] at h1
    rw [wordPow_singleton]; exact h1.symm
  have hx3_eq : x3 = wordPow [c] (s - 1) ++ wordPow [d] t := by
    have ha : wordPow [a] p = wordPow [a] (p - 1) ++ [a] := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, wordPow_succ_right]
    have hc : wordPow [c] s = [c] ++ wordPow [c] (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, wordPow_succ]
    have h1 : (wordPow [a] (p - 1) ++ [a] ++ wordPow [b] q ++ [c]) ++
          (wordPow [c] (s - 1) ++ wordPow [d] t) =
        (wordPow [a] (p - 1) ++ [a] ++ wordPow [b] q ++ [c]) ++ x3 := by
      rw [ha, hc] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
    exact (List.append_cancel_left h1).symm
  exact ⟨rfl, hx1_eq, hx3_eq⟩

/-- Helper: matching `[b] ++ c^r ++ [d]` inside `a^p b^q c^s d^t` (`p, q, s, t ≥ 1`). -/
private theorem match_bcd_block {a b c d : α} (hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {p q s t r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {x1 x3 : List α}
    (hxEq : wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t =
      x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3) :
    r = s ∧ x1 = wordPow [a] p ++ wordPow [b] (q - 1) ∧ x3 = wordPow [d] (t - 1) := by
  let lhs := wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++ wordPow [d] t
  have hbx1 : x1.length = p + q - 1 := by
    have hltB : x1.length < lhs.length := by dsimp only [lhs]; rw [hxEq]; simp
    have hB : lhs[x1.length]'hltB = b := by
      have hg := congrArg (fun l ↦ l[x1.length]?) (show lhs =
          x1 ++ (b :: (wordPow [c] r ++ [d] ++ x3)) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    have hB_rng : p ≤ x1.length ∧ x1.length < p + q := by
      rw [getElem_four_wordPow] at hB; split_ifs at hB
      · exact False.elim (hab hB)
      · omega
      · exact False.elim (hbc hB.symm)
      · exact False.elim (hbd hB.symm)
    have hltN : x1.length + 1 < lhs.length := by dsimp only [lhs]; rw [hxEq]; simp
    have hnext : lhs[x1.length + 1]'hltN ≠ b := by
      have hg := congrArg (fun l ↦ l[x1.length + 1]?) (show lhs =
          x1 ++ (b :: (wordPow [c] r ++ [d] ++ x3)) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltN, List.getElem?_append_right (Nat.le_succ _),
        show x1.length + 1 - x1.length = 1 by omega, List.getElem?_cons_succ] at hg
      cases r with
      | zero =>
        simp only [wordPow_zero, List.nil_append, List.cons_append,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg ▸ hbd.symm
      | succ r =>
        simp only [wordPow_succ, List.append_assoc, List.cons_append,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg ▸ hbc.symm
    by_contra hne
    rw [getElem_four_wordPow] at hnext
    simp only [show ¬ x1.length + 1 < p by omega,
      show x1.length + 1 < p + q by omega, ↓reduceIte] at hnext
    exact hnext rfl
  have hrEq : r = s := by
    have hltD : x1.length + 1 + r < lhs.length := by
      dsimp only [lhs]; rw [hxEq]; simp [wordPow_singleton]; omega
    have hD : lhs[x1.length + 1 + r]'hltD = d := by
      have hg := congrArg (fun l ↦ l[x1.length + 1 + r]?) (show lhs =
          (x1 ++ [b] ++ wordPow [c] r) ++ (d :: x3) by simpa [lhs, List.append_assoc] using hxEq)
      rw [List.getElem?_eq_getElem hltD,
        List.getElem?_append_right (by simp [wordPow_singleton]; omega),
        show x1.length + 1 + r - (x1 ++ [b] ++ wordPow [c] r).length = 0 by
          simp [wordPow_singleton]; omega,
        List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    by_contra hne
    rcases Nat.lt_or_gt.mp hne with hlt | hgt
    · rw [getElem_four_wordPow] at hD
      simp only [show ¬ x1.length + 1 + r < p by omega,
        show ¬ x1.length + 1 + r < p + q by omega,
        show x1.length + 1 + r < p + q + s by omega, ↓reduceIte] at hD
      exact hcd hD
    · have hltC : x1.length + 1 + s < lhs.length := by
        dsimp only [lhs]; rw [hxEq]; simp [wordPow_singleton]; omega
      have hC1 : lhs[x1.length + 1 + s]'hltC = c := by
        have hg := congrArg (fun l ↦ l[x1.length + 1 + s]?) (show lhs =
            (x1 ++ [b]) ++ (wordPow [c] r ++ ([d] ++ x3)) by
          simpa [lhs, List.append_assoc] using hxEq)
        rw [List.getElem?_eq_getElem hltC, List.getElem?_append_right (by simp),
          show x1.length + 1 + s - (x1 ++ [b]).length = s by simp,
          List.getElem?_append_left (by simp [wordPow_singleton]; omega),
          wordPow_singleton, List.getElem?_replicate] at hg
        simp only [hgt, ↓reduceIte, Option.some.injEq] at hg
        exact hg
      rw [getElem_four_wordPow] at hC1
      simp only [show ¬ x1.length + 1 + s < p by omega,
        show ¬ x1.length + 1 + s < p + q by omega,
        show ¬ x1.length + 1 + s < p + q + s by omega, ↓reduceIte] at hC1
      exact hcd hC1.symm
  rw [hrEq] at hxEq ⊢
  have hx1_eq : x1 = wordPow [a] p ++ wordPow [b] (q - 1) := by
    have hb : wordPow [b] q = wordPow [b] (q - 1) ++ [b] := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, wordPow_succ_right]
    have h1 := congrArg (List.take (p + q - 1)) hxEq
    rw [hb] at h1
    have hL : (wordPow [a] p ++ (wordPow [b] (q - 1) ++ [b]) ++ wordPow [c] s ++
          wordPow [d] t).take (p + q - 1) =
        wordPow [a] p ++ wordPow [b] (q - 1) := by
      rw [show wordPow [a] p ++ (wordPow [b] (q - 1) ++ [b]) ++ wordPow [c] s ++ wordPow [d] t =
          (wordPow [a] p ++ wordPow [b] (q - 1)) ++ ([b] ++ wordPow [c] s ++ wordPow [d] t) by
            simp [List.append_assoc],
        show p + q - 1 = (wordPow [a] p ++ wordPow [b] (q - 1)).length by
          simp [wordPow_singleton]; omega,
        List.take_left]
    rw [hL, List.append_assoc x1, List.take_append_of_le_length (by omega),
      show x1.take (p + q - 1) = x1 by rw [← hbx1, List.take_length]] at h1
    exact h1.symm
  have hx3_eq : x3 = wordPow [d] (t - 1) := by
    have hb : wordPow [b] q = wordPow [b] (q - 1) ++ [b] := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, wordPow_succ_right]
    have hd : wordPow [d] t = [d] ++ wordPow [d] (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, wordPow_succ]
    have h1 : (wordPow [a] p ++ wordPow [b] (q - 1) ++ [b] ++ wordPow [c] s ++ [d]) ++
          wordPow [d] (t - 1) =
        (wordPow [a] p ++ wordPow [b] (q - 1) ++ [b] ++ wordPow [c] s ++ [d]) ++ x3 := by
      rw [hb, hd] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
    exact (List.append_cancel_left h1).symm
  exact ⟨rfl, hx1_eq, hx3_eq⟩

/-- There exists a language in `IC PS \ IC NC` (Figure 3, `main.tex:1165-1168`). -/
theorem ic_ps_not_nc {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ L : Language α, L ∈ IC PS ∧ L ∉ IC NC := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  let L : Language α :=
    {w : List α |
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        w = wordPow [a] (2 * n) ++ wordPow [b] (2 * m) ++ wordPow [c] (2 * n) ++
          wordPow [d] (2 * m)) ∨
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        w = wordPow [a] n ++ wordPow [b] (2 * m + 1) ++ wordPow [c] (2 * n) ++
          wordPow [d] (2 * m + 1)) ∨
      (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        w = wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * m) ++ wordPow [c] (2 * n + 1) ++
          wordPow [d] (4 * m))}
  let S1 : Language α := {w : List α | ∃ m : ℕ, 1 ≤ m ∧ w = [a] ++ wordPow [b] (2 * m) ++ [c]}
  let S2 : Language α := {w : List α | ∃ n : ℕ, 1 ≤ n ∧ w = [b] ++ wordPow [c] (2 * n) ++ [d]}
  let S3 : Language α :=
    {w : List α | ∃ m : ℕ, 1 ≤ m ∧ w = [a] ++ wordPow [b] (2 * m + 1) ++ [c]}
  let S4 : Language α :=
    {w : List α | ∃ n : ℕ, 1 ≤ n ∧ w = [b] ++ wordPow [c] (2 * n + 1) ++ [d]}
  let p1 : SelectionPair α := ⟨S1, [([a, a], [c, c])]⟩
  let p2 : SelectionPair α := ⟨S2, [([b, b], [d, d])]⟩
  let p3 : SelectionPair α := ⟨S3, [([a], [c, c])]⟩
  let p4 : SelectionPair α := ⟨S4, [([b, b], [d, d, d, d])]⟩
  let ax1 : List α := [a, a, b, b, c, c, d, d]
  let ax2 : List α := [a, b, b, b, c, c, d, d, d]
  let ax3 : List α := [a, a, a, b, b, c, c, c, d, d, d, d]
  let G : ContextualGrammar α := ⟨V, [p1, p2, p3, p4], [ax1, ax2, ax3]⟩
  have hS1 : IsPowerSeparatingOn V S1 := by
    simpa only [Nat.add_zero] using double_parity_mem_ps 0 haV hbV hcV hab hac
  have hS2 : IsPowerSeparatingOn V S2 := by
    simpa only [Nat.add_zero] using double_parity_mem_ps 0 hbV hcV hdV hbc hbd
  have hS3 : IsPowerSeparatingOn V S3 := double_parity_mem_ps 1 haV hbV hcV hab hac
  have hS4 : IsPowerSeparatingOn V S4 := double_parity_mem_ps 1 hbV hcV hdV hbc hbd
  have hValid : ValidGrammar PS G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [ax1, ax2, ax3, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact haV | exact hbV | exact hcV | exact hdV)
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine ⟨(isRegularOn_iff.mp (isPowerSeparatingOn_iff.mp hS1).1).1,
          mem_ps_iff.mpr ⟨V, hS1⟩, fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact haV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hcV)⟩
      · refine ⟨(isRegularOn_iff.mp (isPowerSeparatingOn_iff.mp hS2).1).1,
          mem_ps_iff.mpr ⟨V, hS2⟩, fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hbV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hdV)⟩
      · refine ⟨(isRegularOn_iff.mp (isPowerSeparatingOn_iff.mp hS3).1).1,
          mem_ps_iff.mpr ⟨V, hS3⟩, fun ctx hctx ↦ ?_⟩
        simp only [p3, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ haV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hcV)⟩
      · refine ⟨(isRegularOn_iff.mp (isPowerSeparatingOn_iff.mp hS4).1).1,
          mem_ps_iff.mpr ⟨V, hS4⟩, fun ctx hctx ↦ ?_⟩
        simp only [p4, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hbV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> exact hdV)⟩
  -- Helper for combining `wordPow` on `p1..p4`
  have hL_eq : intLanguage G = L := by
    ext w
    constructor
    · apply intLanguage_induction
      · intro x hx
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl ⟨1, 1, le_refl 1, le_refl 1, by simp [ax1]⟩
        · exact Or.inr (Or.inl ⟨1, 1, le_refl 1, le_refl 1, by simp [ax2]⟩)
        · exact Or.inr (Or.inr ⟨1, 1, le_refl 1, le_refl 1, by simp [ax3]⟩)
      · intro x y _ hxL hstep
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        have hwpL : ∀ (u : α) (k1 k2 : ℕ), 1 ≤ k1 →
            wordPow [u] (k1 + k2) = wordPow [u] (k1 - 1) ++ wordPow [u] k2 ++ [u] := by
          intro u k1 k2 hk
          rw [show k1 + k2 = (k1 - 1) + k2 + 1 by omega, wordPow_add, wordPow_add, wordPow_one]
        have hwpR : ∀ (u : α) (k1 k2 : ℕ), 1 ≤ k1 →
            wordPow [u] (k1 + k2) = [u] ++ wordPow [u] k2 ++ wordPow [u] (k1 - 1) := by
          intro u k1 k2 hk
          rw [show k1 + k2 = 1 + k2 + (k1 - 1) by omega, wordPow_add, wordPow_add, wordPow_one]
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          rcases hx2S with ⟨r, hr, rfl⟩
          rcases hxL with ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩
          · obtain ⟨hrq, rfl, rfl⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inl ⟨n + 1, m, by omega, hm, ?_⟩
            rw [show 2 * (n + 1) = 2 * n + 2 by omega, hwpL a (2 * n) 2 (by omega),
              hwpR c (2 * n) 2 (by omega), ← hrq]; simp [wordPow_singleton, List.append_assoc]
          · obtain ⟨hrq, _, _⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
          · obtain ⟨hrq, rfl, rfl⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inr (Or.inr ⟨n + 1, m, by omega, hm, ?_⟩)
            rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, hwpL a (2 * n + 1) 2 (by omega),
              hwpR c (2 * n + 1) 2 (by omega), ← hrq]; simp [wordPow_singleton, List.append_assoc]
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          rcases hx2S with ⟨r, hr, rfl⟩
          rcases hxL with ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩
          · obtain ⟨hrs, rfl, rfl⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inl ⟨n, m + 1, hn, by omega, ?_⟩
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, hwpL b (2 * m) 2 (by omega),
              hwpR d (2 * m) 2 (by omega), ← hrs]; simp [wordPow_singleton, List.append_assoc]
          · obtain ⟨hrs, rfl, rfl⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inr (Or.inl ⟨n, m + 1, hn, by omega, ?_⟩)
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, hwpL b (2 * m + 1) 2 (by omega),
              hwpR d (2 * m + 1) 2 (by omega), ← hrs]; simp [wordPow_singleton, List.append_assoc]
          · obtain ⟨hrs, _, _⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
        · simp only [p3, List.mem_singleton] at hctx; subst hctx
          rcases hx2S with ⟨r, hr, rfl⟩
          rcases hxL with ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩
          · obtain ⟨hrq, _, _⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
          · obtain ⟨hrq, rfl, rfl⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inr (Or.inl ⟨n + 1, m, by omega, hm, ?_⟩)
            rw [hwpL a n 1 (by omega), show 2 * (n + 1) = 2 * n + 2 by omega,
              hwpR c (2 * n) 2 (by omega), ← hrq]; simp [wordPow_singleton, List.append_assoc]
          · obtain ⟨hrq, _, _⟩ := match_abc_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
        · simp only [p4, List.mem_singleton] at hctx; subst hctx
          rcases hx2S with ⟨r, hr, rfl⟩
          rcases hxL with ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩
          · obtain ⟨hrs, _, _⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
          · obtain ⟨hrs, _, _⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq; omega
          · obtain ⟨hrs, rfl, rfl⟩ := match_bcd_block hab hac had hbc hbd hcd
              (by omega) (by omega) (by omega) (by omega) hxEq
            refine Or.inr (Or.inr ⟨n, m + 1, hn, by omega, ?_⟩)
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, hwpL b (2 * m) 2 (by omega),
              show 4 * (m + 1) = 4 * m + 4 by omega, hwpR d (4 * m) 4 (by omega), ← hrs]
            simp [wordPow_singleton, List.append_assoc]
    · rintro (⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩ | ⟨n, m, hn, hm, rfl⟩)
      · have hstep1 : ∀ n' : ℕ, 1 ≤ n' →
            wordPow [a] (2 * n') ++ wordPow [b] 2 ++ wordPow [c] (2 * n') ++ wordPow [d] 2 ∈
              intLanguage G := by
          intro n' hn'
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'; clear hn'
          induction r with
          | zero => exact axiom_mem_intLanguage (by simp [G, ax1])
          | succ r ih =>
            have hsp : wordPow [a] (2 * (1 + r)) ++ wordPow [b] 2 ++ wordPow [c] (2 * (1 + r)) ++
                  wordPow [d] 2 =
                wordPow [a] (2 * (1 + r) - 1) ++ ([a] ++ wordPow [b] (2 * 1) ++ [c]) ++
                  (wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 2) := by
              rw [show 2 * (1 + r) = (2 * (1 + r) - 1) + 1 by omega, wordPow_succ_right [a],
                wordPow_succ [c]]; simp [List.append_assoc]
            have hrew : wordPow [a] (2 * (1 + (r + 1))) ++ wordPow [b] 2 ++
                  wordPow [c] (2 * (1 + (r + 1))) ++ wordPow [d] 2 =
                wordPow [a] (2 * (1 + r) - 1) ++ [a, a] ++ ([a] ++ wordPow [b] (2 * 1) ++ [c]) ++
                  [c, c] ++ (wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 2) := by
              rw [show 2 * (1 + (r + 1)) = (2 * (1 + r) - 1) + 2 + 1 by omega,
                wordPow_add [a], wordPow_add [a], wordPow_one [a],
                show (2 * (1 + r) - 1) + 2 + 1 = 1 + 2 + (2 * (1 + r) - 1) by omega,
                wordPow_add [c], wordPow_add [c], wordPow_one [c]]
              simp [wordPow_singleton, List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] (2 * (1 + r) - 1),
              [a] ++ wordPow [b] (2 * 1) ++ [c],
              wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 2, hsp, p1, by simp [G],
              ⟨1, le_refl 1, rfl⟩, ([a, a], [c, c]), by simp [p1], rfl⟩)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
        induction r with
        | zero => simpa using hstep1 n hn
        | succ r ih =>
          have hsp : wordPow [a] (2 * n) ++ wordPow [b] (2 * (1 + r)) ++ wordPow [c] (2 * n) ++
                wordPow [d] (2 * (1 + r)) =
              (wordPow [a] (2 * n) ++ wordPow [b] (2 * (1 + r) - 1)) ++
                ([b] ++ wordPow [c] (2 * n) ++ [d]) ++ wordPow [d] (2 * (1 + r) - 1) := by
            rw [show 2 * (1 + r) = (2 * (1 + r) - 1) + 1 by omega, wordPow_succ_right [b],
              wordPow_succ [d]]; simp [List.append_assoc]
          have hrew : wordPow [a] (2 * n) ++ wordPow [b] (2 * (1 + (r + 1))) ++
                wordPow [c] (2 * n) ++ wordPow [d] (2 * (1 + (r + 1))) =
              (wordPow [a] (2 * n) ++ wordPow [b] (2 * (1 + r) - 1)) ++ [b, b] ++
                ([b] ++ wordPow [c] (2 * n) ++ [d]) ++ [d, d] ++ wordPow [d] (2 * (1 + r) - 1) := by
            rw [show 2 * (1 + (r + 1)) = (2 * (1 + r) - 1) + 2 + 1 by omega,
              wordPow_add [b], wordPow_add [b], wordPow_one [b],
              show (2 * (1 + r) - 1) + 2 + 1 = 1 + 2 + (2 * (1 + r) - 1) by omega,
              wordPow_add [d], wordPow_add [d], wordPow_one [d]]
            simp [wordPow_singleton, List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr
            ⟨wordPow [a] (2 * n) ++ wordPow [b] (2 * (1 + r) - 1),
              [b] ++ wordPow [c] (2 * n) ++ [d], wordPow [d] (2 * (1 + r) - 1),
              hsp, p2, by simp [G], ⟨n, hn, rfl⟩, ([b, b], [d, d]), by simp [p2], rfl⟩)
      · have hstep1 : ∀ n' : ℕ, 1 ≤ n' →
            wordPow [a] n' ++ wordPow [b] 3 ++ wordPow [c] (2 * n') ++ wordPow [d] 3 ∈
              intLanguage G := by
          intro n' hn'
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'; clear hn'
          induction r with
          | zero => exact axiom_mem_intLanguage (by simp [G, ax2])
          | succ r ih =>
            have hsp : wordPow [a] (1 + r) ++ wordPow [b] 3 ++ wordPow [c] (2 * (1 + r)) ++
                  wordPow [d] 3 =
                wordPow [a] r ++ ([a] ++ wordPow [b] (2 * 1 + 1) ++ [c]) ++
                  (wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 3) := by
              rw [Nat.add_comm 1 r, wordPow_succ_right [a],
                show 2 * (r + 1) = (2 * (r + 1) - 1) + 1 by omega, wordPow_succ [c]]
              simp [List.append_assoc]
            have hrew : wordPow [a] (1 + (r + 1)) ++ wordPow [b] 3 ++
                  wordPow [c] (2 * (1 + (r + 1))) ++ wordPow [d] 3 =
                wordPow [a] r ++ [a] ++ ([a] ++ wordPow [b] (2 * 1 + 1) ++ [c]) ++ [c, c] ++
                  (wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 3) := by
              rw [show 1 + (r + 1) = r + 1 + 1 by omega, wordPow_succ_right [a],
                wordPow_succ_right [a],
                show 2 * (r + 1 + 1) = 1 + 2 + (2 * (1 + r) - 1) by omega,
                wordPow_add [c], wordPow_add [c], wordPow_one [c]]
              simp [wordPow_singleton, List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] r,
              [a] ++ wordPow [b] (2 * 1 + 1) ++ [c],
              wordPow [c] (2 * (1 + r) - 1) ++ wordPow [d] 3, hsp, p3, by simp [G],
              ⟨1, le_refl 1, rfl⟩, ([a], [c, c]), by simp [p3], rfl⟩)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
        induction r with
        | zero => simpa using hstep1 n hn
        | succ r ih =>
          have hsp : wordPow [a] n ++ wordPow [b] (2 * (1 + r) + 1) ++ wordPow [c] (2 * n) ++
                wordPow [d] (2 * (1 + r) + 1) =
              (wordPow [a] n ++ wordPow [b] (2 * (1 + r))) ++
                ([b] ++ wordPow [c] (2 * n) ++ [d]) ++ wordPow [d] (2 * (1 + r)) := by
            rw [wordPow_succ_right [b], wordPow_succ [d]]; simp [List.append_assoc]
          have hrew : wordPow [a] n ++ wordPow [b] (2 * (1 + (r + 1)) + 1) ++
                wordPow [c] (2 * n) ++ wordPow [d] (2 * (1 + (r + 1)) + 1) =
              (wordPow [a] n ++ wordPow [b] (2 * (1 + r))) ++ [b, b] ++
                ([b] ++ wordPow [c] (2 * n) ++ [d]) ++ [d, d] ++ wordPow [d] (2 * (1 + r)) := by
            rw [show 2 * (1 + (r + 1)) + 1 = 2 * (1 + r) + 2 + 1 by omega,
              wordPow_add [b], wordPow_add [b], wordPow_one [b],
              show 2 * (1 + r) + 2 + 1 = 1 + 2 + 2 * (1 + r) by omega,
              wordPow_add [d], wordPow_add [d], wordPow_one [d]]
            simp [wordPow_singleton, List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr
            ⟨wordPow [a] n ++ wordPow [b] (2 * (1 + r)),
              [b] ++ wordPow [c] (2 * n) ++ [d], wordPow [d] (2 * (1 + r)),
              hsp, p2, by simp [G], ⟨n, hn, rfl⟩, ([b, b], [d, d]), by simp [p2], rfl⟩)
      · have hstep1 : ∀ n' : ℕ, 1 ≤ n' →
            wordPow [a] (2 * n' + 1) ++ wordPow [b] 2 ++ wordPow [c] (2 * n' + 1) ++
              wordPow [d] 4 ∈ intLanguage G := by
          intro n' hn'
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'; clear hn'
          induction r with
          | zero => exact axiom_mem_intLanguage (by simp [G, ax3])
          | succ r ih =>
            have hsp : wordPow [a] (2 * (1 + r) + 1) ++ wordPow [b] 2 ++
                  wordPow [c] (2 * (1 + r) + 1) ++ wordPow [d] 4 =
                wordPow [a] (2 * (1 + r)) ++ ([a] ++ wordPow [b] (2 * 1) ++ [c]) ++
                  (wordPow [c] (2 * (1 + r)) ++ wordPow [d] 4) := by
              rw [wordPow_succ_right [a], wordPow_succ [c]]; simp [List.append_assoc]
            have hrew : wordPow [a] (2 * (1 + (r + 1)) + 1) ++ wordPow [b] 2 ++
                  wordPow [c] (2 * (1 + (r + 1)) + 1) ++ wordPow [d] 4 =
                wordPow [a] (2 * (1 + r)) ++ [a, a] ++ ([a] ++ wordPow [b] (2 * 1) ++ [c]) ++
                  [c, c] ++ (wordPow [c] (2 * (1 + r)) ++ wordPow [d] 4) := by
              rw [show 2 * (1 + (r + 1)) + 1 = 2 * (1 + r) + 2 + 1 by omega,
                wordPow_add [a], wordPow_add [a], wordPow_one [a],
                show 2 * (1 + r) + 2 + 1 = 1 + 2 + 2 * (1 + r) by omega,
                wordPow_add [c], wordPow_add [c], wordPow_one [c]]
              simp [wordPow_singleton, List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] (2 * (1 + r)),
              [a] ++ wordPow [b] (2 * 1) ++ [c],
              wordPow [c] (2 * (1 + r)) ++ wordPow [d] 4, hsp, p1, by simp [G],
              ⟨1, le_refl 1, rfl⟩, ([a, a], [c, c]), by simp [p1], rfl⟩)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
        induction r with
        | zero => simpa using hstep1 n hn
        | succ r ih =>
          have hsp : wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * (1 + r)) ++
                wordPow [c] (2 * n + 1) ++ wordPow [d] (4 * (1 + r)) =
              (wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * (1 + r) - 1)) ++
                ([b] ++ wordPow [c] (2 * n + 1) ++ [d]) ++ wordPow [d] (4 * (1 + r) - 1) := by
            rw [show 2 * (1 + r) = (2 * (1 + r) - 1) + 1 by omega, wordPow_succ_right [b],
              show 4 * (1 + r) = (4 * (1 + r) - 1) + 1 by omega, wordPow_succ [d]]
            simp [List.append_assoc]
          have hrew : wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * (1 + (r + 1))) ++
                wordPow [c] (2 * n + 1) ++ wordPow [d] (4 * (1 + (r + 1))) =
              (wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * (1 + r) - 1)) ++ [b, b] ++
                ([b] ++ wordPow [c] (2 * n + 1) ++ [d]) ++ [d, d, d, d] ++
                wordPow [d] (4 * (1 + r) - 1) := by
            rw [show 2 * (1 + (r + 1)) = (2 * (1 + r) - 1) + 2 + 1 by omega,
              wordPow_add [b], wordPow_add [b], wordPow_one [b],
              show 4 * (1 + (r + 1)) = 1 + 4 + (4 * (1 + r) - 1) by omega,
              wordPow_add [d], wordPow_add [d], wordPow_one [d]]
            simp [wordPow_singleton, List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr
            ⟨wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * (1 + r) - 1),
              [b] ++ wordPow [c] (2 * n + 1) ++ [d], wordPow [d] (4 * (1 + r) - 1),
              hsp, p4, by simp [G], ⟨n, hn, rfl⟩, ([b, b], [d, d, d, d]), by simp [p4], rfl⟩)
  refine ⟨L, mem_ic_iff.mpr ⟨G, hValid, hL_eq⟩, ?_⟩
  -- `L ∉ IC NC`
  intro hNC
  rw [mem_ic_iff] at hNC
  rcases hNC with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  have hNCK : ∀ p : SelectionPair α, ∃ k : ℕ,
      p ∈ G'.rules → 1 ≤ k ∧ ∀ u v t : List α,
        u ++ wordPow v k ++ t ∈ p.selection ↔ u ++ wordPow v (k + 1) ++ t ∈ p.selection := by
    intro p
    by_cases hp : p ∈ G'.rules
    · obtain ⟨_, hOn⟩ := mem_nc_iff.mp (hValid'.2 p hp).2.1
      obtain ⟨_, k, hk, hnc⟩ := isNonCountingOn_iff.mp hOn
      exact ⟨k, fun _ ↦ ⟨hk, hnc⟩⟩
    · exact ⟨1, fun h ↦ False.elim (hp h)⟩
  choose kFn hkFn using hNCK
  let K : ℕ := G'.rules.foldr (fun p m ↦ max (kFn p) m) 1
  have hleK : ∀ p ∈ G'.rules, kFn p ≤ K := fun p hp ↦ by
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
  let M : ℕ := grammarMaxSize G' + K + 10
  let w : List α :=
    wordPow [a] (2 * M) ++ wordPow [b] (2 * M) ++ wordPow [c] (2 * M) ++ wordPow [d] (2 * M)
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ Or.inl ⟨M, M, by omega, by omega, rfl⟩
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 8 * M := by
      simp only [w, List.length_append, wordPow_singleton, List.length_replicate]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hctxLen := context_length_le_grammarMaxSize hp hctx
  have hxL : x ∈ L := hEq' ▸ hxG'
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
  have hcb_w : w.count b = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
  have hcc_w : w.count c = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
  have hcd_w : w.count d = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have hctx_le : ∀ z : α, ctx.1.count z + ctx.2.count z ≤ grammarMaxSize G' := fun z ↦ by
    have h1 := List.count_le_length (a := z) (l := ctx.1)
    have h2 := List.count_le_length (a := z) (l := ctx.2)
    omega
  -- `x` must be in `L_{00}` (since `|ctx.1| + |ctx.2| < M`, `L_{10}` and `L_{01}` have gap `≥ M`).
  have hx00 : x.count a = x.count c ∧ x.count b = x.count d := by
    rcases hxL with ⟨n, m, _, _, rfl⟩ | ⟨n, m, _, _, rfl⟩ | ⟨n, m, _, _, rfl⟩
    · exact ⟨by simp [wordPow_singleton, List.count_replicate, hac, hbc,
          hab.symm, hac.symm, had.symm, hcd.symm],
        by simp [wordPow_singleton, List.count_replicate, hab, had, hbd, hcd,
          hbc.symm, hbd.symm]⟩
    · exfalso
      have ha : (wordPow [a] n ++ wordPow [b] (2 * m + 1) ++ wordPow [c] (2 * n) ++
          wordPow [d] (2 * m + 1)).count a = n := by
        simp [wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
      have hc : (wordPow [a] n ++ wordPow [b] (2 * m + 1) ++ wordPow [c] (2 * n) ++
          wordPow [d] (2 * m + 1)).count c = 2 * n := by
        simp [wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
      have := hcnt a; have := hcnt c; have := hctx_le a; have := hctx_le c
      simp only [M] at hca_w hcc_w; omega
    · exfalso
      have hb : (wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * m) ++ wordPow [c] (2 * n + 1) ++
          wordPow [d] (4 * m)).count b = 2 * m := by
        simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
      have hd : (wordPow [a] (2 * n + 1) ++ wordPow [b] (2 * m) ++ wordPow [c] (2 * n + 1) ++
          wordPow [d] (4 * m)).count d = 4 * m := by
        simp [wordPow_singleton, List.count_replicate, had, hbd, hcd]
      have := hcnt b; have := hcnt d; have := hctx_le b; have := hctx_le d
      simp only [M] at hcb_w hcd_w; omega
  have hda_dc : ctx.1.count a + ctx.2.count a = ctx.1.count c + ctx.2.count c := by
    have := hcnt a; have := hcnt c; omega
  have hdb_dd : ctx.1.count b + ctx.2.count b = ctx.1.count d + ctx.2.count d := by
    have := hcnt b; have := hcnt d; omega
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hpos_ab : 1 ≤ ctx.1.count a + ctx.2.count a ∨ 1 ≤ ctx.1.count b + ctx.2.count b := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
    have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
    simp only [w, List.mem_append, wordPow_singleton, List.mem_replicate] at hzw
    rcases hzw with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · left; have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
    · right; have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
    · left; have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
    · right; have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < 2 * M then a else if i < 4 * M then b else
        if i < 6 * M then c else d := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < 2 * M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i < 4 * M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; simp [h1, h2]
      · by_cases h3 : i < 6 * M
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
  have hloc_a : ∀ i (hi : i < w.length), w[i]'hi = a → i < 2 * M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · omega
    · exact False.elim (hab hwi.symm)
    · exact False.elim (hac hwi.symm)
    · exact False.elim (had hwi.symm)
  have hloc_b : ∀ i (hi : i < w.length), w[i]'hi = b → 2 * M ≤ i ∧ i < 4 * M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hab hwi)
    · omega
    · exact False.elim (hbc hwi.symm)
    · exact False.elim (hbd hwi.symm)
  have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → 4 * M ≤ i ∧ i < 6 * M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hac hwi)
    · exact False.elim (hbc hwi)
    · omega
    · exact False.elim (hcd hwi.symm)
  have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → 6 * M ≤ i := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (had hwi)
    · exact False.elim (hbd hwi)
    · exact False.elim (hcd hwi)
    · omega
  have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
  have hget1 : ∀ i (hi : i < ctx.1.length),
      w[x1.length + i]'(by rw [hwx]; simp only [List.length_append]; omega) = ctx.1[i]'hi := by
    intro i hi
    have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hg := congrArg (fun l ↦ l[x1.length + i]?) hwx1
    rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hg
    exact hg
  have hget2 : ∀ i (hi : i < ctx.2.length),
      w[(x1 ++ ctx.1 ++ x2).length + i]'(by rw [hwx]; simp only [List.length_append]; omega) =
        ctx.2[i]'hi := by
    intro i hi
    have hltw : (x1 ++ ctx.1 ++ x2).length + i < w.length := by
      rw [hwx]; simp only [List.length_append]; omega
    have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + i]?) hwx2
    rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hg
    exact hg
  -- Note: because `|ctx.1|, |ctx.2| ≤ grammarMaxSize G' < 2 * M`,
  -- neither `ctx.1` nor `ctx.2` can contain both `a` and `c`, nor both `b` and `d`!
  -- Now split into 3 cases: (0) BOTH `a` and `b` in `ctx.1 ++ ctx.2`, (1) `a` only (`b, d = 0`),
  -- (2) `b` only (`a, c = 0`).
  by_cases hboth : 1 ≤ ctx.1.count a + ctx.2.count a ∧ 1 ≤ ctx.1.count b + ctx.2.count b
  · -- Case 0 (straddling): `a, c, b, d` all appear in `ctx.1 ++ ctx.2`!
    -- Since `|ctx.1|, |ctx.2| < 2 * M`, `a, b ∈ ctx.1` and `c, d ∈ ctx.2`, so
    -- `x2 = b^{q0} ++ c^{s0}` with `q0 ≤ 2 * M` and `s0 < 2 * M`.
    -- Embed `x2` into `z = a^{2M+2} b^{2M+2} c^{2M+2} d^{2M+2} ∈ L` with `c` right of `x2`.
    -- Inserting `ctx.2` (which contains `d`) puts a `d` strictly before a `c` ⇒ `∉ L`!
    have ha1 : a ∈ ctx.1 := by
      have haIn : a ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
      rcases List.mem_append.mp haIn with h | h
      · exact h
      · exfalso
        have hdIn : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp h
        have hltA := hloc_a _ _ ((hget2 ia hia).trans hiaEq)
        rcases List.mem_append.mp hdIn with hd1 | hd2
        · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd1
          have hgeD := hloc_d _ _ ((hget1 id' hid').trans hid'Eq)
          simp only [List.length_append] at hltA; omega
        · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
          have hgeD := hloc_d _ _ ((hget2 id' hid').trans hid'Eq)
          simp only [M] at hltA hgeD; omega
    have hd2 : d ∈ ctx.2 := by
      have hdIn : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
      rcases List.mem_append.mp hdIn with h | h
      · exfalso
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
        obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp h
        have hltA := hloc_a _ _ ((hget1 ia hia).trans hiaEq)
        have hgeD := hloc_d _ _ ((hget1 id' hid').trans hid'Eq)
        simp only [M] at hltA hgeD; omega
      · exact h
    have hb1 : b ∈ ctx.1 := by
      have hbIn : b ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
      rcases List.mem_append.mp hbIn with h | h
      · exact h
      · exfalso
        obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp h
        obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
        have hltB := (hloc_b _ _ ((hget2 ib hib).trans hibEq)).2
        have hgeD := hloc_d _ _ ((hget2 id' hid').trans hid'Eq)
        simp only [M] at hltB hgeD; omega
    have hc2 : c ∈ ctx.2 := by
      have hcIn : c ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
      rcases List.mem_append.mp hcIn with h | h
      · exfalso
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp h
        have hltA := hloc_a _ _ ((hget1 ia hia).trans hiaEq)
        have hgeC := (hloc_c _ _ ((hget1 ic hic).trans hicEq)).1
        simp only [M] at hltA hgeC; omega
      · exact h
    -- Hence `2 * M < (x1 ++ ctx.1).length < 4 * M` and `4 * M < (x1 ++ ctx.1 ++ x2).length`.
    obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
    obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
    have hB_rng := hloc_b _ _ ((hget1 ib hib).trans hibEq)
    have hC_rng := hloc_c _ _ ((hget2 ic hic).trans hicEq)
    have h1_ge : 2 * M ≤ (x1 ++ ctx.1).length := by simp only [List.length_append]; omega
    have h1_le : (x1 ++ ctx.1).length ≤ 4 * M := by
      obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
      have hA := hloc_a _ _ ((hget1 ia hia).trans hiaEq)
      simp only [M, List.length_append] at hA hctxLen ⊢; omega
    have h2_ge : 4 * M ≤ (x1 ++ ctx.1 ++ x2).length := by
      obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
      have hD := hloc_d _ _ ((hget2 id' hid').trans hid'Eq)
      simp only [M, List.length_append] at hD hctxLen ⊢; omega
    have h2_le : (x1 ++ ctx.1 ++ x2).length ≤ 6 * M := by omega
    let q0 := 4 * M - (x1 ++ ctx.1).length
    let s0 := (x1 ++ ctx.1 ++ x2).length - 4 * M
    have hx2_eq : x2 = wordPow [b] q0 ++ wordPow [c] s0 := by
      have hlen2 : x2.length = q0 + s0 := by
        simp only [q0, s0, List.length_append] at h1_le h2_ge ⊢; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]
      · intro i hi _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
          (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        rw [← hg, hw_get]
        by_cases h1 : i < q0
        · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega)]
          simp only [wordPow_singleton, List.getElem_replicate, q0] at h1 ⊢
          simp only [show ¬ (x1 ++ ctx.1).length + i < 2 * M by omega,
            show (x1 ++ ctx.1).length + i < 4 * M by omega, ↓reduceIte]
        · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
          simp only [wordPow_singleton, List.getElem_replicate, q0] at h1 ⊢
          simp only [show ¬ (x1 ++ ctx.1).length + i < 2 * M by omega,
            show ¬ (x1 ++ ctx.1).length + i < 4 * M by omega,
            show (x1 ++ ctx.1).length + i < 6 * M by
              simp only [List.length_append] at h2_le ⊢; omega, ↓reduceIte]
    -- Embed `x2 = b^{q0} c^{s0}` into `z = a^{2(M+1)} b^{2(M+1)} c^{2(M+1)} d^{2(M+1)} ∈ L`!
    let z1 := wordPow [a] (2 * (M + 1)) ++ wordPow [b] (2 * (M + 1) - q0)
    let z3 := wordPow [c] (2 * (M + 1) - s0) ++ wordPow [d] (2 * (M + 1))
    have hzG' : z1 ++ x2 ++ z3 ∈ intLanguage G' := by
      rw [hEq', hx2_eq]
      refine Or.inl ⟨M + 1, M + 1, by omega, by omega, ?_⟩
      have hB : wordPow [b] (2 * (M + 1) - q0) ++ wordPow [b] q0 = wordPow [b] (2 * (M + 1)) := by
        rw [← wordPow_add]; congr 1; simp only [q0]; omega
      have hC : wordPow [c] s0 ++ wordPow [c] (2 * (M + 1) - s0) = wordPow [c] (2 * (M + 1)) := by
        rw [← wordPow_add]; congr 1; simp only [s0]; omega
      simp only [z1, z3]
      calc wordPow [a] (2 * (M + 1)) ++ wordPow [b] (2 * (M + 1) - q0) ++
              (wordPow [b] q0 ++ wordPow [c] s0) ++
              (wordPow [c] (2 * (M + 1) - s0) ++ wordPow [d] (2 * (M + 1)))
          = wordPow [a] (2 * (M + 1)) ++
              (wordPow [b] (2 * (M + 1) - q0) ++ wordPow [b] q0) ++
              (wordPow [c] s0 ++ wordPow [c] (2 * (M + 1) - s0)) ++
              wordPow [d] (2 * (M + 1)) := by simp [List.append_assoc]
        _ = wordPow [a] (2 * (M + 1)) ++ wordPow [b] (2 * (M + 1)) ++ wordPow [c] (2 * (M + 1)) ++
              wordPow [d] (2 * (M + 1)) := by rw [hB, hC]
    let bad := z1 ++ ctx.1 ++ x2 ++ ctx.2 ++ z3
    have hbadL : bad ∈ L := by
      rw [← hEq']
      exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, x2, z3, rfl, p, hp, hx2S,
        ctx, hctx, rfl⟩)
    -- In `bad`, `d ∈ ctx.2` strictly precedes the first `c` of `z3` (since `2*(M+1) - s0 ≥ 2`)!
    obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
    let posD := (z1 ++ ctx.1 ++ x2).length + id'
    let posC := (z1 ++ ctx.1 ++ x2 ++ ctx.2).length
    have hltD : posD < bad.length := by simp only [posD, bad, List.length_append]; omega
    have hltC : posC < bad.length := by
      simp only [posC, bad, z3, List.length_append, wordPow_singleton, List.length_replicate, s0]
      omega
    have hgetD : bad[posD]'hltD = d := by
      have hg := congrArg (fun l ↦ l[posD]?)
        (show bad = (z1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ z3) by simp [bad, List.append_assoc])
      rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
        Option.some.injEq] at hg
      exact hg.trans hid'Eq
    have hgetC : bad[posC]'hltC = c := by
      have hcz3 : wordPow [c] (2 * (M + 1) - s0) = [c] ++ wordPow [c] (2 * (M + 1) - s0 - 1) := by
        conv_lhs => rw [show 2 * (M + 1) - s0 = (2 * (M + 1) - s0 - 1) + 1 by simp only [s0]; omega,
          wordPow_succ]
      have hg := congrArg (fun l ↦ l[posC]?)
        (show bad = (z1 ++ ctx.1 ++ x2 ++ ctx.2) ++
            (c :: (wordPow [c] (2 * (M + 1) - s0 - 1) ++ wordPow [d] (2 * (M + 1)))) by
          simp only [bad, z3]; rw [hcz3]; simp [List.append_assoc])
      rw [List.getElem?_eq_getElem hltC, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    -- In EVERY word `a^p b^q c^s d^t`, every `c` precedes every `d`!
    have hnoDC : ∀ p q s t : ℕ, bad = wordPow [a] p ++ wordPow [b] q ++ wordPow [c] s ++
        wordPow [d] t → False := by
      intro p' q' s' t' hEq
      have hD_ge : p' + q' + s' ≤ posD := by
        by_contra hlt'
        let w4 := wordPow [a] p' ++ wordPow [b] q' ++ wordPow [c] s' ++ wordPow [d] t'
        have hD' : w4[posD]'(by dsimp only [w4]; rw [← hEq]; exact hltD) = d := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem]
          change (wordPow [a] p' ++ wordPow [b] q' ++ wordPow [c] s' ++ wordPow [d] t')[posD]? = _
          rw [← hEq, List.getElem?_eq_getElem hltD, hgetD]
        rw [getElem_four_wordPow] at hD'; split_ifs at hD'
        · exact had hD'
        · exact hbd hD'
        · exact hcd hD'
        · omega
      have hC_lt : posC < p' + q' + s' := by
        by_contra hge'
        let w4 := wordPow [a] p' ++ wordPow [b] q' ++ wordPow [c] s' ++ wordPow [d] t'
        have hC' : w4[posC]'(by dsimp only [w4]; rw [← hEq]; exact hltC) = c := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem]
          change (wordPow [a] p' ++ wordPow [b] q' ++ wordPow [c] s' ++ wordPow [d] t')[posC]? = _
          rw [← hEq, List.getElem?_eq_getElem hltC, hgetC]
        rw [getElem_four_wordPow] at hC'
        simp only [show ¬ posC < p' by omega, show ¬ posC < p' + q' by omega,
          show ¬ posC < p' + q' + s' by omega, ↓reduceIte] at hC'
        exact hcd hC'.symm
      simp only [posD, posC, List.length_append] at hD_ge hC_lt; omega
    rcases hbadL with ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩
    · exact hnoDC _ _ _ _ hE
    · exact hnoDC _ _ _ _ hE
    · exact hnoDC _ _ _ _ hE
  · -- Not both `a` and `b` appear in `ctx.1 ++ ctx.2`!
    rcases hpos_ab with ha_pos | hb_pos
    · -- Case 1: `a, c` appear (`r ≥ 1`), and `b, d` do NOT appear in `ctx.1 ++ ctx.2`!
      have hb0 : ctx.1.count b + ctx.2.count b = 0 := by omega
      have hd0 : ctx.1.count d + ctx.2.count d = 0 := by omega
      have hb_not : b ∉ ctx.1 ∧ b ∉ ctx.2 :=
        ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
      have hd_not : d ∉ ctx.1 ∧ d ∉ ctx.2 :=
        ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
      -- So `ctx.1 = a^r` inside `[0, 2M)` and `ctx.2 = c^r` inside `[4M, 6M)`!
      have ha1 : a ∈ ctx.1 := by
        have haIn : a ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
        rcases List.mem_append.mp haIn with h | h
        · exact h
        · exfalso
          have hcIn : c ∈ ctx.1 ++ ctx.2 :=
            List.count_pos_iff.mp (by rw [List.count_append]; omega)
          obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp h
          have hltA := hloc_a _ _ ((hget2 ia hia).trans hiaEq)
          rcases List.mem_append.mp hcIn with hc1 | hc2
          · obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
            have hgeC := (hloc_c _ _ ((hget1 ic hic).trans hicEq)).1
            simp only [List.length_append] at hltA; omega
          · obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
            have hgeC := (hloc_c _ _ ((hget2 ic hic).trans hicEq)).1
            simp only [M] at hltA hgeC; omega
      have hc2 : c ∈ ctx.2 := by
        have hcIn : c ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
        rcases List.mem_append.mp hcIn with h | h
        · exfalso
          obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
          obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp h
          have hltA := hloc_a _ _ ((hget1 ia hia).trans hiaEq)
          have hgeC := (hloc_c _ _ ((hget1 ic hic).trans hicEq)).1
          simp only [M] at hltA hgeC; omega
        · exact h
      have h1le : (x1 ++ ctx.1).length ≤ 2 * M := by
        by_contra hgt'
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
        have hA := hloc_a _ _ ((hget1 ia hia).trans hiaEq)
        have hidx : 2 * M - x1.length < ctx.1.length := by
          simp only [List.length_append] at hgt'; omega
        have hwb := hget1 (2 * M - x1.length) hidx
        rw [hw_get] at hwb
        simp only [show ¬ x1.length + (2 * M - x1.length) < 2 * M by omega,
          show x1.length + (2 * M - x1.length) < 4 * M by omega, ↓reduceIte] at hwb
        exact hb_not.1 (hwb ▸ List.getElem_mem hidx)
      have h2ge : 4 * M ≤ (x1 ++ ctx.1 ++ x2).length := by
        by_contra hlt'
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
        have hC := (hloc_c _ _ ((hget2 ic hic).trans hicEq)).1
        have hidx : 4 * M - 1 - (x1 ++ ctx.1 ++ x2).length < ctx.2.length := by omega
        have hwb := hget2 (4 * M - 1 - (x1 ++ ctx.1 ++ x2).length) hidx
        rw [hw_get] at hwb
        simp only [show ¬ (x1 ++ ctx.1 ++ x2).length +
              (4 * M - 1 - (x1 ++ ctx.1 ++ x2).length) < 2 * M by simp only [M]; omega,
          show (x1 ++ ctx.1 ++ x2).length +
              (4 * M - 1 - (x1 ++ ctx.1 ++ x2).length) < 4 * M by simp only [M]; omega,
          ↓reduceIte] at hwb
        exact hb_not.2 (hwb ▸ List.getElem_mem hidx)
      have h2le : (x1 ++ ctx.1 ++ x2).length ≤ 6 * M := by
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
        have hC := (hloc_c _ _ ((hget2 ic hic).trans hicEq)).2
        omega
      let p0 := 2 * M - (x1 ++ ctx.1).length
      let q0 := (x1 ++ ctx.1 ++ x2).length - 4 * M
      have hx2_eq : x2 = wordPow [a] p0 ++ wordPow [b] (2 * M) ++ wordPow [c] q0 := by
        have hlen2 : x2.length = p0 + 2 * M + q0 := by
          simp only [p0, q0, List.length_append] at h1le h2ge ⊢; omega
        apply List.ext_getElem
        · simp [wordPow_singleton, hlen2]; omega
        · intro i hi _
          have hltw : (x1 ++ ctx.1).length + i < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
            (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
              simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.some.injEq] at hg
          rw [← hg, hw_get]
          simp only [p0] at hlen2 ⊢
          by_cases h1 : i < 2 * M - (x1 ++ ctx.1).length
          · rw [List.getElem_append_left (by
                simp only [List.length_append, wordPow_singleton, List.length_replicate]
                  at h1 ⊢; omega),
              List.getElem_append_left (by
                simp only [wordPow_singleton, List.length_replicate]; omega)]
            simp only [wordPow_singleton, List.getElem_replicate,
              show (x1 ++ ctx.1).length + i < 2 * M by omega, ↓reduceIte]
          · by_cases h2 : i < 2 * M - (x1 ++ ctx.1).length + 2 * M
            · rw [List.getElem_append_left (by
                  simp only [List.length_append, wordPow_singleton, List.length_replicate]
                    at h2 ⊢; omega),
                List.getElem_append_right (by
                  simp only [wordPow_singleton, List.length_replicate]; omega)]
              simp only [wordPow_singleton, List.getElem_replicate,
                show ¬ (x1 ++ ctx.1).length + i < 2 * M by omega,
                show (x1 ++ ctx.1).length + i < 4 * M by omega, ↓reduceIte]
            · rw [List.getElem_append_right (by
                  simp only [List.length_append, wordPow_singleton, List.length_replicate]
                    at h2 ⊢; omega)]
              simp only [wordPow_singleton, List.getElem_replicate,
                show ¬ (x1 ++ ctx.1).length + i < 2 * M by omega,
                show ¬ (x1 ++ ctx.1).length + i < 4 * M by omega,
                show (x1 ++ ctx.1).length + i < 6 * M by
                  simp only [List.length_append] at h2le ⊢; omega, ↓reduceIte]
      -- By `NC` (with `kFn p ≤ K ≤ 2 * M`), `y2 = a^{p0} b^{2M+1} c^{q0} ∈ p.selection`!
      have hy2S : wordPow [a] p0 ++ wordPow [b] (2 * M + 1) ++ wordPow [c] q0 ∈ p.selection := by
        obtain ⟨_, hnc⟩ := hkFn p hp
        have hkp := hleK p hp
        have hsplit1 : x2 = (wordPow [a] p0 ++ wordPow [b] (2 * M - kFn p)) ++
            wordPow [b] (kFn p) ++ wordPow [c] q0 := by
          rw [hx2_eq]; have hB : wordPow [b] (2 * M - kFn p) ++ wordPow [b] (kFn p) =
              wordPow [b] (2 * M) := by rw [← wordPow_add]; congr 1; simp only [M]; omega
          simp only [List.append_assoc] at hB ⊢; rw [← List.append_assoc (wordPow [b] _), hB]
        have hsplit2 : wordPow [a] p0 ++ wordPow [b] (2 * M + 1) ++ wordPow [c] q0 =
            (wordPow [a] p0 ++ wordPow [b] (2 * M - kFn p)) ++
              wordPow [b] (kFn p + 1) ++ wordPow [c] q0 := by
          have hB : wordPow [b] (2 * M - kFn p) ++ wordPow [b] (kFn p + 1) =
              wordPow [b] (2 * M + 1) := by rw [← wordPow_add]; congr 1; simp only [M]; omega
          simp only [List.append_assoc] at hB ⊢; rw [← List.append_assoc (wordPow [b] _), hB]
        rw [hsplit2]
        exact (hnc _ [b] _).mp (hsplit1 ▸ hx2S)
      -- Also `ctx.1 = a^r` and `ctx.2 = c^r` (`r ≥ 1`):
      have hc1_a : ctx.1 = wordPow [a] ctx.1.length := by
        rw [wordPow_singleton]
        refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hwi := hget1 i hi
        rw [hw_get] at hwi
        have : x1.length + i < 2 * M := by simp only [List.length_append] at h1le; omega
        simp [this] at hwi; exact hwi.symm
      have hc2_c : ctx.2 = wordPow [c] ctx.2.length := by
        rw [wordPow_singleton]
        refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hwi := hget2 i hi
        rw [hw_get] at hwi
        have hlo : 4 * M ≤ (x1 ++ ctx.1 ++ x2).length + i := by omega
        have hhi : (x1 ++ ctx.1 ++ x2).length + i < 6 * M := by
          by_contra hge'
          have hD : w[(x1 ++ ctx.1 ++ x2).length + i]'(by
              rw [hwx]; simp only [List.length_append]; omega) = d := by
            rw [hw_get]
            simp only [show ¬ (x1 ++ ctx.1 ++ x2).length + i < 2 * M by omega,
              show ¬ (x1 ++ ctx.1 ++ x2).length + i < 4 * M by omega,
              show ¬ (x1 ++ ctx.1 ++ x2).length + i < 6 * M by omega, ↓reduceIte]
          exact hd_not.2 ((hget2 i hi ▸ hD) ▸ List.getElem_mem hi)
        simp only [show ¬ (x1 ++ ctx.1 ++ x2).length + i < 2 * M by omega,
          show ¬ (x1 ++ ctx.1 ++ x2).length + i < 4 * M by omega, hhi, ↓reduceIte] at hwi
        exact hwi.symm
      have hr_eq : ctx.1.length = ctx.2.length := by
        rw [hc1_a, hc2_c] at hda_dc
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hac, hac.symm, ↓reduceIte] at hda_dc
        omega
      have hr_pos : 1 ≤ ctx.1.length := by
        rw [hc1_a, hc2_c] at ha_pos
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hac.symm, ↓reduceIte] at ha_pos
        omega
      -- Embed `y2` into `z = a^{N0} b^{2M+1} c^{2N0} d^{2M+1} ∈ L_{10}` (`N0 = p0 + q0 + 1`)!
      let N0 := p0 + q0 + 1
      let y2 := wordPow [a] p0 ++ wordPow [b] (2 * M + 1) ++ wordPow [c] q0
      let z1 := wordPow [a] (N0 - p0)
      let z3 := wordPow [c] (2 * N0 - q0) ++ wordPow [d] (2 * M + 1)
      have hzG' : z1 ++ y2 ++ z3 ∈ intLanguage G' := by
        rw [hEq']
        refine Or.inr (Or.inl ⟨N0, M, by simp only [N0]; omega, by simp only [M]; omega, ?_⟩)
        have hA : wordPow [a] (N0 - p0) ++ wordPow [a] p0 = wordPow [a] N0 := by
          rw [← wordPow_add]; congr 1; simp only [N0]; omega
        have hC : wordPow [c] q0 ++ wordPow [c] (2 * N0 - q0) = wordPow [c] (2 * N0) := by
          rw [← wordPow_add]; congr 1; simp only [N0]; omega
        simp only [z1, y2, z3]
        calc wordPow [a] (N0 - p0) ++ (wordPow [a] p0 ++ wordPow [b] (2 * M + 1) ++
                wordPow [c] q0) ++ (wordPow [c] (2 * N0 - q0) ++ wordPow [d] (2 * M + 1))
            = (wordPow [a] (N0 - p0) ++ wordPow [a] p0) ++ wordPow [b] (2 * M + 1) ++
                (wordPow [c] q0 ++ wordPow [c] (2 * N0 - q0)) ++ wordPow [d] (2 * M + 1) := by
              simp [List.append_assoc]
          _ = wordPow [a] N0 ++ wordPow [b] (2 * M + 1) ++ wordPow [c] (2 * N0) ++
                wordPow [d] (2 * M + 1) := by rw [hA, hC]
      let bad := z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ z3
      have hbadL : bad ∈ L := by
        rw [← hEq']
        exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, y2, z3, rfl, p, hp, hy2S,
          ctx, hctx, rfl⟩)
      have hcb_bad : bad.count b = 2 * M + 1 := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_a, hc2_c]
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hab, hbc.symm, hbd.symm, ↓reduceIte]
        omega
      have hca_bad : bad.count a = N0 + ctx.1.length := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_a, hc2_c]
        simp only [wordPow_singleton, List.count_replicate, List.length_replicate,
          beq_self_eq_true, beq_iff_eq, hab.symm, hac.symm, had.symm, ↓reduceIte]
        simp only [N0]; omega
      have hcc_bad : bad.count c = 2 * N0 + ctx.2.length := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_a, hc2_c]
        simp only [wordPow_singleton, List.count_replicate, List.length_replicate,
          beq_self_eq_true, beq_iff_eq, hac, hbc, hcd.symm, ↓reduceIte]
        simp only [N0]; omega
      rcases hbadL with ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩
      · have hB := congrArg (List.count b) hE
        rw [hcb_bad] at hB
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hab, hbc.symm, hbd.symm, ↓reduceIte] at hB; omega
      · have hA := congrArg (List.count a) hE
        have hC := congrArg (List.count c) hE
        rw [hca_bad] at hA; rw [hcc_bad] at hC
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hab.symm, hac.symm, had.symm, hac, hbc, hcd.symm, ↓reduceIte] at hA hC
        omega
      · have hB := congrArg (List.count b) hE
        rw [hcb_bad] at hB
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hab, hbc.symm, hbd.symm, ↓reduceIte] at hB; omega
    · -- Case 2 (symmetric): `b, d` appear (`r ≥ 1`), and `a, c` do NOT appear in `ctx.1 ++ ctx.2`!
      have ha0 : ctx.1.count a + ctx.2.count a = 0 := by omega
      have hc0 : ctx.1.count c + ctx.2.count c = 0 := by omega
      have ha_not : a ∉ ctx.1 ∧ a ∉ ctx.2 :=
        ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
      have hc_not : c ∉ ctx.1 ∧ c ∉ ctx.2 :=
        ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
      have hb1 : b ∈ ctx.1 := by
        have hbIn : b ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
        rcases List.mem_append.mp hbIn with h | h
        · exact h
        · exfalso
          have hdIn : d ∈ ctx.1 ++ ctx.2 :=
            List.count_pos_iff.mp (by rw [List.count_append]; omega)
          obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp h
          have hltB := (hloc_b _ _ ((hget2 ib hib).trans hibEq)).2
          rcases List.mem_append.mp hdIn with hd1 | hd2
          · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd1
            have hgeD := hloc_d _ _ ((hget1 id' hid').trans hid'Eq)
            simp only [List.length_append] at hltB; omega
          · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
            have hgeD := hloc_d _ _ ((hget2 id' hid').trans hid'Eq)
            simp only [M] at hltB hgeD; omega
      have hd2 : d ∈ ctx.2 := by
        have hdIn : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by rw [List.count_append]; omega)
        rcases List.mem_append.mp hdIn with h | h
        · exfalso
          obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
          obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp h
          have hltB := (hloc_b _ _ ((hget1 ib hib).trans hibEq)).2
          have hgeD := hloc_d _ _ ((hget1 id' hid').trans hid'Eq)
          simp only [M] at hltB hgeD; omega
        · exact h
      have h1ge : 2 * M ≤ x1.length := by
        by_contra hlt'
        obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
        have hB := (hloc_b _ _ ((hget1 ib hib).trans hibEq)).1
        have hidx : 2 * M - 1 - x1.length < ctx.1.length := by omega
        have hwa := hget1 (2 * M - 1 - x1.length) hidx
        rw [hw_get] at hwa
        simp only [show x1.length + (2 * M - 1 - x1.length) < 2 * M by simp only [M]; omega,
          ↓reduceIte] at hwa
        exact ha_not.1 (hwa ▸ List.getElem_mem hidx)
      have h1le : (x1 ++ ctx.1).length ≤ 4 * M := by
        by_contra hgt'
        obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
        have hB := (hloc_b _ _ ((hget1 ib hib).trans hibEq)).2
        have hidx : 4 * M - x1.length < ctx.1.length := by
          simp only [List.length_append] at hgt'; omega
        have hwc := hget1 (4 * M - x1.length) hidx
        rw [hw_get] at hwc
        simp only [show ¬ x1.length + (4 * M - x1.length) < 2 * M by omega,
          show ¬ x1.length + (4 * M - x1.length) < 4 * M by omega,
          show x1.length + (4 * M - x1.length) < 6 * M by simp only [M]; omega,
          ↓reduceIte] at hwc
        exact hc_not.1 (hwc ▸ List.getElem_mem hidx)
      have h2ge : 6 * M ≤ (x1 ++ ctx.1 ++ x2).length := by
        by_contra hlt'
        obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
        have hD := hloc_d _ _ ((hget2 id' hid').trans hid'Eq)
        have hidx : 6 * M - 1 - (x1 ++ ctx.1 ++ x2).length < ctx.2.length := by omega
        have hwc := hget2 (6 * M - 1 - (x1 ++ ctx.1 ++ x2).length) hidx
        rw [hw_get] at hwc
        simp only [show ¬ (x1 ++ ctx.1 ++ x2).length +
              (6 * M - 1 - (x1 ++ ctx.1 ++ x2).length) < 2 * M by simp only [M]; omega,
          show ¬ (x1 ++ ctx.1 ++ x2).length +
              (6 * M - 1 - (x1 ++ ctx.1 ++ x2).length) < 4 * M by simp only [M]; omega,
          show (x1 ++ ctx.1 ++ x2).length +
              (6 * M - 1 - (x1 ++ ctx.1 ++ x2).length) < 6 * M by simp only [M]; omega,
          ↓reduceIte] at hwc
        exact hc_not.2 (hwc ▸ List.getElem_mem hidx)
      let p0 := 4 * M - (x1 ++ ctx.1).length
      let q0 := (x1 ++ ctx.1 ++ x2).length - 6 * M
      have hx2_eq : x2 = wordPow [b] p0 ++ wordPow [c] (2 * M) ++ wordPow [d] q0 := by
        have hlen2 : x2.length = p0 + 2 * M + q0 := by
          simp only [p0, q0, List.length_append] at h1le h2ge ⊢; omega
        apply List.ext_getElem
        · simp [wordPow_singleton, hlen2]; omega
        · intro i hi _
          have hltw : (x1 ++ ctx.1).length + i < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
            (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
              simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.some.injEq] at hg
          rw [← hg, hw_get]
          simp only [p0] at hlen2 ⊢
          by_cases h1 : i < 4 * M - (x1 ++ ctx.1).length
          · rw [List.getElem_append_left (by
                simp only [List.length_append, wordPow_singleton, List.length_replicate]
                  at h1 ⊢; omega),
              List.getElem_append_left (by
                simp only [wordPow_singleton, List.length_replicate]; omega)]
            simp only [wordPow_singleton, List.getElem_replicate,
              show ¬ (x1 ++ ctx.1).length + i < 2 * M by
                simp only [List.length_append]; omega,
              show (x1 ++ ctx.1).length + i < 4 * M by omega, ↓reduceIte]
          · by_cases h2 : i < 4 * M - (x1 ++ ctx.1).length + 2 * M
            · rw [List.getElem_append_left (by
                  simp only [List.length_append, wordPow_singleton, List.length_replicate]
                    at h2 ⊢; omega),
                List.getElem_append_right (by
                  simp only [wordPow_singleton, List.length_replicate]; omega)]
              simp only [wordPow_singleton, List.getElem_replicate,
                show ¬ (x1 ++ ctx.1).length + i < 2 * M by
                  simp only [List.length_append]; omega,
                show ¬ (x1 ++ ctx.1).length + i < 4 * M by omega,
                show (x1 ++ ctx.1).length + i < 6 * M by omega, ↓reduceIte]
            · rw [List.getElem_append_right (by
                  simp only [List.length_append, wordPow_singleton, List.length_replicate]
                    at h2 ⊢; omega)]
              simp only [wordPow_singleton, List.getElem_replicate,
                show ¬ (x1 ++ ctx.1).length + i < 2 * M by
                  simp only [List.length_append]; omega,
                show ¬ (x1 ++ ctx.1).length + i < 4 * M by omega,
                show ¬ (x1 ++ ctx.1).length + i < 6 * M by omega, ↓reduceIte]
      have hy2S : wordPow [b] p0 ++ wordPow [c] (2 * M + 1) ++ wordPow [d] q0 ∈ p.selection := by
        obtain ⟨_, hnc⟩ := hkFn p hp
        have hkp := hleK p hp
        have hsplit1 : x2 = (wordPow [b] p0 ++ wordPow [c] (2 * M - kFn p)) ++
            wordPow [c] (kFn p) ++ wordPow [d] q0 := by
          rw [hx2_eq]; have hC : wordPow [c] (2 * M - kFn p) ++ wordPow [c] (kFn p) =
              wordPow [c] (2 * M) := by rw [← wordPow_add]; congr 1; simp only [M]; omega
          simp only [List.append_assoc] at hC ⊢; rw [← List.append_assoc (wordPow [c] _), hC]
        have hsplit2 : wordPow [b] p0 ++ wordPow [c] (2 * M + 1) ++ wordPow [d] q0 =
            (wordPow [b] p0 ++ wordPow [c] (2 * M - kFn p)) ++
              wordPow [c] (kFn p + 1) ++ wordPow [d] q0 := by
          have hC : wordPow [c] (2 * M - kFn p) ++ wordPow [c] (kFn p + 1) =
              wordPow [c] (2 * M + 1) := by rw [← wordPow_add]; congr 1; simp only [M]; omega
          simp only [List.append_assoc] at hC ⊢; rw [← List.append_assoc (wordPow [c] _), hC]
        rw [hsplit2]
        exact (hnc _ [c] _).mp (hsplit1 ▸ hx2S)
      have hc1_b : ctx.1 = wordPow [b] ctx.1.length := by
        rw [wordPow_singleton]
        refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hwi := hget1 i hi
        rw [hw_get] at hwi
        have hlo : 2 * M ≤ x1.length + i := by omega
        have hhi : x1.length + i < 4 * M := by simp only [List.length_append] at h1le; omega
        simp only [show ¬ x1.length + i < 2 * M by omega, hhi, ↓reduceIte] at hwi
        exact hwi.symm
      have hc2_d : ctx.2 = wordPow [d] ctx.2.length := by
        rw [wordPow_singleton]
        refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        have hwi := hget2 i hi
        rw [hw_get] at hwi
        have hlo : 6 * M ≤ (x1 ++ ctx.1 ++ x2).length + i := by omega
        simp only [show ¬ (x1 ++ ctx.1 ++ x2).length + i < 2 * M by omega,
          show ¬ (x1 ++ ctx.1 ++ x2).length + i < 4 * M by omega,
          show ¬ (x1 ++ ctx.1 ++ x2).length + i < 6 * M by omega, ↓reduceIte] at hwi
        exact hwi.symm
      have hr_eq : ctx.1.length = ctx.2.length := by
        rw [hc1_b, hc2_d] at hdb_dd
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hbd, hbd.symm, ↓reduceIte] at hdb_dd
        omega
      have hr_pos : 1 ≤ ctx.1.length := by
        rw [hc1_b, hc2_d] at hb_pos
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hbd.symm, ↓reduceIte] at hb_pos
        omega
      -- Embed `y2` into `z = a^{2M+1} b^{2M0} c^{2M+1} d^{4M0} ∈ L_{01}` (`M0 = p0 + q0 + 1`)!
      let M0 := p0 + q0 + 1
      let y2 := wordPow [b] p0 ++ wordPow [c] (2 * M + 1) ++ wordPow [d] q0
      let z1 := wordPow [a] (2 * M + 1) ++ wordPow [b] (2 * M0 - p0)
      let z3 := wordPow [d] (4 * M0 - q0)
      have hzG' : z1 ++ y2 ++ z3 ∈ intLanguage G' := by
        rw [hEq']
        refine Or.inr (Or.inr ⟨M, M0, by simp only [M]; omega, by simp only [M0]; omega, ?_⟩)
        have hB : wordPow [b] (2 * M0 - p0) ++ wordPow [b] p0 = wordPow [b] (2 * M0) := by
          rw [← wordPow_add]; congr 1; simp only [M0]; omega
        have hD : wordPow [d] q0 ++ wordPow [d] (4 * M0 - q0) = wordPow [d] (4 * M0) := by
          rw [← wordPow_add]; congr 1; simp only [M0]; omega
        simp only [z1, y2, z3]
        calc wordPow [a] (2 * M + 1) ++ wordPow [b] (2 * M0 - p0) ++
                (wordPow [b] p0 ++ wordPow [c] (2 * M + 1) ++ wordPow [d] q0) ++
                wordPow [d] (4 * M0 - q0)
            = wordPow [a] (2 * M + 1) ++ (wordPow [b] (2 * M0 - p0) ++ wordPow [b] p0) ++
                wordPow [c] (2 * M + 1) ++ (wordPow [d] q0 ++ wordPow [d] (4 * M0 - q0)) := by
              simp [List.append_assoc]
          _ = wordPow [a] (2 * M + 1) ++ wordPow [b] (2 * M0) ++ wordPow [c] (2 * M + 1) ++
                wordPow [d] (4 * M0) := by rw [hB, hD]
      let bad := z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ z3
      have hbadL : bad ∈ L := by
        rw [← hEq']
        exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, y2, z3, rfl, p, hp, hy2S,
          ctx, hctx, rfl⟩)
      have hcc_bad : bad.count c = 2 * M + 1 := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_b, hc2_d]
        simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, beq_iff_eq,
          hac, hbc, hcd.symm, ↓reduceIte]
        omega
      have hcb_bad : bad.count b = 2 * M0 + ctx.1.length := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_b, hc2_d]
        simp only [wordPow_singleton, List.count_replicate, List.length_replicate,
          beq_self_eq_true, beq_iff_eq, hab, hbc.symm, hbd.symm, ↓reduceIte]
        simp only [M0]; omega
      have hcd_bad : bad.count d = 4 * M0 + ctx.2.length := by
        simp only [bad, z1, y2, z3, List.count_append]
        rw [hc1_b, hc2_d]
        simp only [wordPow_singleton, List.count_replicate, List.length_replicate,
          beq_self_eq_true, beq_iff_eq, had, hbd, hcd, ↓reduceIte]
        simp only [M0]; omega
      rcases hbadL with ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩ | ⟨n', m', _, _, hE⟩
      · have hC := congrArg (List.count c) hE
        rw [hcc_bad] at hC
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hac, hbc, hcd.symm, ↓reduceIte] at hC; omega
      · have hC := congrArg (List.count c) hE
        rw [hcc_bad] at hC
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hac, hbc, hcd.symm, ↓reduceIte] at hC; omega
      · have hB := congrArg (List.count b) hE
        have hD := congrArg (List.count d) hE
        rw [hcb_bad] at hB; rw [hcd_bad] at hD
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hab, hbc.symm, hbd.symm, had, hbd, hcd, ↓reduceIte] at hB hD
        omega


end Papers.arxiv_2208_14725
