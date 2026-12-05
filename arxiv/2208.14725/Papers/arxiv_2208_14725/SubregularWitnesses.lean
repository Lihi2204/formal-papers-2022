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

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.SubregularInclusions

/-!
# Subregular Witness Languages and `SLT` Hierarchy Lemmas (Section 2.2)

This module proves the witness-language lemmas of Section 2.2 of Dassow and Truthe
(`arXiv:2208.14725`, `main.tex:304-466`) together with the public disproof and sharp repair
of the adjacent strictly locally testable inclusion:

- `lemma_abna` (`l-abna`): `L_{SLT_1, ¬DEF} = {a} ∪ {a b^n a | n ≥ 0} ∈ SLT 1 \ DEF`.
- `labna_not_mem_slt2` & `slt_not_subset_succ`: public disproofs showing that under the paper's
  explicit `SLT_k` definition (`main.tex:245-248, 276-278`), `SLT k ⊆ SLT (k + 1)` fails for
  every `k ≥ 1`.
- `langPeriodic_mem_slt_succ`, `langPeriodic_not_mem_slt`, `slt_incomparable_succ`: `{a b^k}^+`
  separates `SLT (k + 1)` from `SLT k`, establishing `Incomparable (SLT k) (SLT (k + 1))`.
- `slt_ssubset_of_add_two_le` & `slt_ssubset_sltAll`: sharp repaired strict hierarchy
  `SLT k ⊂ SLT k'` for `k ≥ 1`, `k' ≥ k + 2` and `SLT k ⊂ SLTAll`.
- `lemma_mon_slt1` (`l-mon-slt1`), `lemma_comb_slt1` (`l-comb-slt1`),
  `lemma_def_slt` (`l-def-slt`), and `lemma_uncomp_def_sltk` (`l-uncomp-def-sltk`).
-/

public section

namespace Papers.arxiv_2208_14725

variable {α : Type*}

/-! ## Word-Power and Distinct-Symbol Utilities -/

theorem mem_wordPow_singleton {a x : α} {n : ℕ} :
    x ∈ wordPow [a] n ↔ n ≠ 0 ∧ x = a := by
  rw [wordPow_singleton, List.mem_replicate]

theorem wordPow_singleton_mem_alphabetStar {a : α} {U : Finset α} (ha : a ∈ U) (n : ℕ) :
    wordPow [a] n ∈ alphabetStar U := by
  apply mem_alphabetStar.mpr
  intro c hc
  rw [mem_wordPow_singleton] at hc
  exact hc.2 ▸ ha

theorem exists_distinct_two [Infinite α] : ∃ a b : α, a ≠ b := by
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset α)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({a} : Finset α)
  exact ⟨a, b, fun h ↦ hb (Finset.mem_singleton.mpr h.symm)⟩

theorem exists_distinct_three [Infinite α] : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset α)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({a} : Finset α)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a, b} : Finset α)
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · intro h; exact hb (Finset.mem_singleton.mpr h.symm)
  · intro h; exact hc (Finset.mem_insert.mpr (Or.inl h.symm))
  · intro h; exact hc (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))

/-! ## Lemma 2.1 (`l-abna`) and Disproof of `SLT k ⊆ SLT (k + 1)` -/

/-- Witness language `L_{SLT_1, ¬DEF} = {a} ∪ {a b^n a | n ≥ 0}` (`main.tex:322`). -/
def langAbna (a b : α) : Language α :=
  {w : List α | w = [a] ∨ ∃ n : ℕ, w = [a] ++ wordPow [b] n ++ [a]}

theorem mem_langAbna_iff {a b : α} {w : List α} :
    w ∈ langAbna a b ↔ w = [a] ∨ ∃ n : ℕ, w = [a] ++ wordPow [b] n ++ [a] :=
  Iff.rfl

theorem langAbna_mem_slt1 (a b : α) : langAbna a b ∈ SLT 1 := by
  classical
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U (langAbna a b) := by
    apply overAlphabet_iff.mpr
    rintro w (rfl | ⟨n, rfl⟩)
    · exact mem_alphabetStar.mpr (fun c hc ↦ by
        simp only [List.mem_singleton] at hc; exact hc ▸ haU)
    · refine append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨?_,
        wordPow_singleton_mem_alphabetStar hbU n⟩, ?_⟩
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ haU)
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ haU)
  rw [mem_slt_iff]
  refine ⟨U, isSLTOn_iff.mpr ⟨le_refl 1, hOver, {[a]}, {[b]}, {[a]}, ∅, ?_, ?_, ?_, by simp, ?_⟩⟩
  · intro w hw
    simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
      simp only [List.mem_singleton] at hc; exact hc ▸ haU), rfl⟩
  · intro w hw
    simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
      simp only [List.mem_singleton] at hc; exact hc ▸ hbU), rfl⟩
  · intro w hw
    simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
      simp only [List.mem_singleton] at hc; exact hc ▸ haU), rfl⟩
  · ext w
    by_cases hlen : w.length < 1
    · rw [mem_sltLanguage_of_lt hlen]
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [mem_langAbna_iff, Finset.coe_empty, Set.mem_empty_iff_false, iff_false, not_or,
        not_exists]
      refine ⟨by simp, fun n h ↦ ?_⟩
      have := congrArg List.length h
      simp at this
    · have hge : 1 ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      simp only [mem_langAbna_iff, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨n, rfl⟩)
        · exact ⟨rfl, fun j hj1 hj2 ↦ by simp at hj2, rfl⟩
        · refine ⟨rfl, fun j hj1 hj2 ↦ ?_, ?_⟩
          · have hlen_w : ([a] ++ wordPow [b] n ++ [a]).length = n + 2 := by
              simp [wordPow_singleton]
            rw [hlen_w] at hj2
            rw [wordPow_singleton]
            cases j with
            | zero => omega
            | succ j' =>
              have hrew : [a] ++ List.replicate n b ++ [a] = a :: (List.replicate n b ++ [a]) := rfl
              rw [hrew, List.drop_succ_cons,
                List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
                List.take_append_of_le_length (by simp; omega), List.take_replicate,
                min_eq_left (by omega)]
              rfl
          · rw [wordPow_singleton]
            have hidx : ([a] ++ List.replicate n b ++ [a]).length - 1 =
                ([a] ++ List.replicate n b).length := by simp
            rw [hidx, List.drop_left]
      · rintro ⟨hB, hI, hE⟩
        by_cases h1 : w.length = 1
        · left
          have := List.take_length (l := w)
          rw [h1] at this
          exact this.symm.trans hB
        · right
          have hge2 : 2 ≤ w.length := by omega
          refine ⟨w.length - 2, ?_⟩
          rw [wordPow_singleton]
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            by_cases hi0 : i = 0
            · subst hi0
              have hget := congrArg (fun l ↦ l[0]?) hB
              simp only [List.getElem?_take_of_lt (by omega : 0 < 1),
                List.getElem?_eq_getElem (by omega : 0 < w.length), List.getElem?_cons_zero,
                Option.some.injEq] at hget
              simp [hget]
            · by_cases hiLast : i = w.length - 1
              · have hget := congrArg (fun l ↦ l[0]?) hE
                simp only [List.getElem?_drop, Nat.add_zero,
                  List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
                  List.getElem?_cons_zero, Option.some.injEq] at hget
                have hwi : w[i]'hi1 = a := by
                  have hrew : w[i]'hi1 = w[w.length - 1]'(by omega) := by congr 1
                  exact hrew.trans hget
                rw [hwi]
                have hr : ([a] ++ List.replicate (w.length - 2) b ++ [a])[i]'hi2 = a := by
                  rw [List.getElem_append_right (by simp; omega)]
                  simp
                exact hr.symm
              · have hj1 : 1 ≤ i := by omega
                have hj2 : i + 1 < w.length := by omega
                have hIi := hI i hj1 hj2
                have hget := congrArg (fun l ↦ l[0]?) hIi
                simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
                  Nat.add_zero, List.getElem?_eq_getElem hi1, List.getElem?_cons_zero,
                  Option.some.injEq] at hget
                rw [hget]
                have hr : ([a] ++ List.replicate (w.length - 2) b ++ [a])[i]'hi2 = b := by
                  rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
                exact hr.symm

theorem langAbna_not_mem_def {a b : α} (hab : a ≠ b) : langAbna a b ∉ DEF := by
  classical
  intro hDef
  rw [mem_def_iff] at hDef
  rcases hDef with ⟨U, hDefOn⟩
  rcases isDefiniteOn_iff.mp hDefOn with ⟨A, B, _, _, hEq⟩
  let k : ℕ := (A ∪ B).sup List.length + 1
  have hkA : ∀ w ∈ A, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_left B hw))
  have hkB : ∀ w ∈ B, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_right A hw))
  let w := [a] ++ wordPow [b] k ++ [a]
  have hwL : w ∈ langAbna a b := Or.inr ⟨k, rfl⟩
  rw [hEq] at hwL
  rcases hwL with hwA | ⟨u, huU, d, hdB, hwu⟩
  · have hlt := hkA w (Finset.mem_coe.mp hwA)
    have hlen : w.length = k + 2 := by simp [w, wordPow_singleton]
    omega
  · have hdlt := hkB d hdB
    have hulen : 3 ≤ u.length := by
      have hlen := congrArg List.length hwu
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate] at hlen
      omega
    cases u with
    | nil => simp at hulen
    | cons x u' =>
      cases u' with
      | nil => simp at hulen
      | cons y u'' =>
        have hy : y = b := by
          have h1 := congrArg (fun l ↦ l[1]?) hwu
          have hw1 : w[1]? = some b := by
            have hwEq : w = a :: (List.replicate k b ++ [a]) := by
              simp [w, wordPow_singleton]
            rw [hwEq, List.getElem?_cons_succ,
              List.getElem?_append_left (show 0 < (List.replicate k b).length by simp [k]),
              List.getElem?_replicate]
            simp [k]
          rw [hw1] at h1
          simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at h1
          exact h1.symm
        have hbU : b ∈ U := hy ▸ mem_alphabetStar.mp huU y (by simp)
        have hu''U : u'' ∈ alphabetStar U :=
          mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp huU c (by simp [hc]))
        have hbadU : [b, b] ++ u'' ∈ alphabetStar U :=
          append_mem_alphabetStar.mpr
            ⟨mem_alphabetStar.mpr (fun c hc ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;> exact hbU),
              hu''U⟩
        have hbad : ([b, b] ++ u'') ++ d ∈ langAbna a b := by
          rw [hEq]
          exact Or.inr ⟨[b, b] ++ u'', hbadU, d, hdB, rfl⟩
        rcases hbad with h1 | ⟨n, hn⟩
        · have := congrArg List.head? h1
          simp at this
          exact hab this.symm
        · have := congrArg List.head? hn
          simp at this
          exact hab this.symm

/-- **Lemma 2.1 (`l-abna`, `main.tex:321-342`)**:
`L_{SLT_1, ¬DEF} = {a} ∪ {a b^n a | n ≥ 0} ∈ SLT 1 \ DEF`. -/
theorem lemma_abna {a b : α} (hab : a ≠ b) :
    langAbna a b ∈ SLT 1 ∧ langAbna a b ∉ DEF :=
  ⟨langAbna_mem_slt1 a b, langAbna_not_mem_def hab⟩

/-- **Disproof (`langAbna a b ∉ SLT 2`)**: Under the paper's explicit `SLT_k` definition
(`main.tex:245-248, 276-278`), `L_{SLT_1, ¬DEF} ∈ SLT 1 \ SLT 2`, refuting both
`SLT 1 ⊆ SLT 2` and the step in Lemma `l-uncomp-def-sltk` (`main.tex:439`) asserting
`L_{SLT_1, ¬DEF} ∈ SLT_k` for all `k > 1`. -/
theorem labna_not_mem_slt2 {a b : α} (hab : a ≠ b) : langAbna a b ∉ SLT 2 := by
  intro hSLT
  rw [mem_slt_iff] at hSLT
  rcases hSLT with ⟨U, hOn⟩
  rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hEq⟩
  have haa : [a, a] ∈ langAbna a b := Or.inr ⟨0, by simp [wordPow_zero]⟩
  rw [hEq, mem_sltLanguage_of_ge (show 2 ≤ ([a, a] : List α).length by simp)] at haa
  have haaa : [a, a, a] ∈ langAbna a b := by
    rw [hEq, mem_sltLanguage_of_ge (show 2 ≤ ([a, a, a] : List α).length by simp)]
    refine ⟨haa.1, fun j hj1 hj2 ↦ ?_, haa.2.2⟩
    simp at hj2
    omega
  rcases haaa with h1 | ⟨n, hn⟩
  · have := congrArg List.length h1; simp at this
  · have hlen := congrArg List.length hn
    simp [wordPow_singleton] at hlen
    have hn1 : n = 1 := by omega
    subst hn1
    rw [wordPow_singleton, List.replicate_one] at hn
    have hmid := congrArg (fun l ↦ l[1]?) hn
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hmid
    exact hab hmid

/-- Two-word witness `{a^k, a^{k+1}}` refuting `SLT k ⊆ SLT (k + 1)` for every `k ≥ 1`. -/
def langPowPair (a : α) (k : ℕ) : Language α :=
  {w : List α | w = wordPow [a] k ∨ w = wordPow [a] (k + 1)}

theorem langPowPair_mem_slt (a : α) {k : ℕ} (hk : 1 ≤ k) : langPowPair a k ∈ SLT k := by
  classical
  let U : Finset α := {a}
  have haU : a ∈ U := Finset.mem_singleton_self a
  have hOver : OverAlphabet U (langPowPair a k) := by
    apply overAlphabet_iff.mpr
    rintro w (rfl | rfl)
    · exact wordPow_singleton_mem_alphabetStar haU k
    · exact wordPow_singleton_mem_alphabetStar haU (k + 1)
  rw [mem_slt_iff]
  refine ⟨U, isSLTOn_iff.mpr ⟨hk, hOver, {wordPow [a] k}, ∅, {wordPow [a] k}, ∅,
    ?_, by simp, ?_, by simp, ?_⟩⟩
  · intro w hw
    simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨wordPow_singleton_mem_alphabetStar haU k, by simp [wordPow_singleton]⟩
  · intro w hw
    simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨wordPow_singleton_mem_alphabetStar haU k, by simp [wordPow_singleton]⟩
  · ext w
    by_cases hlen : w.length < k
    · rw [mem_sltLanguage_of_lt hlen]
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro (rfl | rfl)
      · simp [wordPow_singleton] at hlen
      · simp [wordPow_singleton] at hlen
    · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.coe_empty,
        Set.mem_empty_iff_false]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨by simp [wordPow_singleton], fun j hj1 hj2 ↦ by
              simp [wordPow_singleton] at hj2,
            by simp [wordPow_singleton]⟩
        · refine ⟨?_, fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2; omega, ?_⟩
          · simp only [wordPow_singleton, List.take_replicate, min_eq_left (Nat.le_succ k)]
          · simp only [wordPow_singleton, List.length_replicate, Nat.add_sub_cancel_left,
              List.drop_replicate, Nat.add_sub_cancel]
      · rintro ⟨hB, hI, hE⟩
        have hle : w.length ≤ k + 1 := by
          by_contra hgt
          exact hI 1 (le_refl 1) (by omega)
        have hall : ∀ i (hi : i < w.length), w[i] = a := by
          intro i hi
          by_cases hik : i < k
          · have hget := congrArg (fun l ↦ l[i]?) hB
            simp only [List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hi,
              wordPow_singleton, List.getElem?_replicate, hik, ↓reduceIte,
              Option.some.injEq] at hget
            exact hget
          · have hiEq : i = k := by omega
            have hget := congrArg (fun l ↦ l[k - 1]?) hE
            have hsub : w.length - k + (k - 1) = i := by omega
            rw [List.getElem?_drop, hsub, List.getElem?_eq_getElem hi, wordPow_singleton,
              List.getElem?_replicate] at hget
            simp only [show k - 1 < k by omega, ↓reduceIte, Option.some.injEq] at hget
            exact hget
        have hrep : w = List.replicate w.length a := by
          apply List.ext_getElem (by simp)
          intro i hi1 _
          simp [hall i hi1]
        change w = wordPow [a] k ∨ w = wordPow [a] (k + 1)
        by_cases heq : w.length = k
        · exact Or.inl (by rw [hrep, heq, wordPow_singleton])
        · have heq1 : w.length = k + 1 := by omega
          exact Or.inr (by rw [hrep, heq1, wordPow_singleton])

theorem langPowPair_not_mem_slt_succ (a : α) {k : ℕ} (hk : 1 ≤ k) :
    langPowPair a k ∉ SLT (k + 1) := by
  intro hSLT
  rw [mem_slt_iff] at hSLT
  rcases hSLT with ⟨U, hOn⟩
  rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hEq⟩
  have h1 : wordPow [a] (k + 1) ∈ langPowPair a k := Or.inr rfl
  rw [hEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])] at h1
  have hB : wordPow [a] (k + 1) ∈ (B : Set (List α)) := by
    simpa [wordPow_singleton] using h1.1
  have hE : wordPow [a] (k + 1) ∈ (E : Set (List α)) := by
    simpa [wordPow_singleton] using h1.2.2
  have h2 : wordPow [a] (k + 2) ∈ langPowPair a k := by
    rw [hEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
    refine ⟨?_, fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2; omega, ?_⟩
    · have htk : (wordPow [a] (k + 2)).take (k + 1) = wordPow [a] (k + 1) := by
        simp only [wordPow_singleton, List.take_replicate, min_eq_left (Nat.le_succ (k + 1))]
      rwa [htk]
    · have hdr : (wordPow [a] (k + 2)).drop ((wordPow [a] (k + 2)).length - (k + 1)) =
          wordPow [a] (k + 1) := by
        simp only [wordPow_singleton, List.length_replicate, List.drop_replicate]
        congr 1; omega
      rwa [hdr]
  rcases h2 with heq | heq
  · have hlen := congrArg List.length heq; simp [wordPow_singleton] at hlen; omega
  · have hlen := congrArg List.length heq; simp [wordPow_singleton] at hlen

/-- **Public Disproof of `SLT k ⊆ SLT (k + 1)`** (Figure 1 / Theorem `th-struct-hier`,
`main.tex:524-529, 563-568`): under the paper's explicit `SLT_k` definition (`main.tex:245-248,
276-278`), `SLT k ⊆ SLT (k + 1)` fails for every `k ≥ 1`. -/
theorem slt_not_subset_succ [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    ¬ (SLT (α := α) k ⊆ SLT (k + 1)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hsub
  exact langPowPair_not_mem_slt_succ a hk (hsub (langPowPair_mem_slt a hk))

/-! ## `{a b^k}^+ ∈ SLT (k + 1) \ SLT k`, Incomparability, and Repaired `SLT` Hierarchy -/

/-- Periodic witness language `L_k = {a b^k}^+` (`main.tex:312`). -/
def langPeriodic (a b : α) (k : ℕ) : Language α :=
  {w : List α | ∃ m : ℕ, 1 ≤ m ∧ w = wordPow ([a] ++ wordPow [b] k) m}

theorem langPeriodic_mem_slt_succ {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    langPeriodic a b k ∈ SLT (k + 1) := by
  classical
  let u : List α := [a] ++ wordPow [b] k
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have huU : u ∈ alphabetStar U :=
    append_mem_alphabetStar.mpr
      ⟨mem_alphabetStar.mpr (fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ haU),
        wordPow_singleton_mem_alphabetStar hbU k⟩
  have hulen : u.length = k + 1 := by simp [u, wordPow_singleton]
  have hu_get : ∀ i, u[i]? = if i < k + 1 then some (if i = 0 then a else b) else none := by
    intro i
    cases i with
    | zero => simp [u]
    | succ i' =>
      simp only [u, wordPow_singleton, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_replicate, Nat.succ_lt_succ_iff, Nat.succ_ne_zero, ↓reduceIte]
  have hpow_get? : ∀ (m i : ℕ),
      (wordPow u m)[i]? =
        if i < m * (k + 1) then some (if i % (k + 1) = 0 then a else b) else none := by
    intro m
    induction m with
    | zero => intro i; simp [wordPow_zero]
    | succ m ih =>
      intro i
      rw [wordPow_succ]
      by_cases hlt : i < k + 1
      · rw [List.getElem?_append_left (by omega), hu_get i]
        have hlt2 : i < (m + 1) * (k + 1) := by nlinarith
        simp only [hlt, hlt2, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · rw [List.getElem?_append_right (by omega), ih (i - u.length)]
        have hmod : (i - u.length) % (k + 1) = i % (k + 1) := by
          rw [hulen]
          have hadd : (i - (k + 1)) + (k + 1) = i := by omega
          conv_rhs => rw [← hadd]
          rw [Nat.add_mod_right]
        have hiff : i - u.length < m * (k + 1) ↔ i < (m + 1) * (k + 1) := by
          rw [hulen]
          have hmul : (m + 1) * (k + 1) = m * (k + 1) + (k + 1) := Nat.succ_mul m (k + 1)
          omega
        rw [hmod]
        by_cases h2 : i < (m + 1) * (k + 1)
        · have h1 : i - u.length < m * (k + 1) := hiff.mpr h2
          simp [h1, h2]
        · have h1 : ¬ i - u.length < m * (k + 1) := fun h ↦ h2 (hiff.mp h)
          simp [h1, h2]
  have hpow_get : ∀ (m i : ℕ) (hi : i < (wordPow u m).length),
      (wordPow u m)[i]'hi = if i % (k + 1) = 0 then a else b := by
    intro m i hi
    have h1 := hpow_get? m i
    rw [List.getElem?_eq_getElem hi] at h1
    have hlt : i < m * (k + 1) := by rwa [length_wordPow, hulen] at hi
    simp only [hlt, ↓reduceIte, Option.some.injEq] at h1
    exact h1
  have hOver : OverAlphabet U (langPeriodic a b k) := by
    apply overAlphabet_iff.mpr
    rintro w ⟨m, _, rfl⟩
    exact wordPow_mem_alphabetStar huU m
  let I : Finset (List α) := (wordsOfLength U (k + 1)).filter (fun w ↦ w.count a = 1)
  have huCount : u.count a = 1 := by
    simp only [u, wordPow_singleton, List.count_append, List.count_singleton_self,
      List.count_replicate, beq_iff_eq, hab.symm, ↓reduceIte, Nat.add_zero]
  rw [mem_slt_iff]
  refine ⟨U, isSLTOn_iff.mpr ⟨by omega, hOver, {u}, I, {u}, ∅, ?_, ?_, ?_, by simp, ?_⟩⟩
  · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨huU, hulen⟩
  · intro w hw; exact mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1
  · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨huU, hulen⟩
  · ext w
    by_cases hlen : w.length < k + 1
    · rw [mem_sltLanguage_of_lt hlen]
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, hm, rfl⟩
      rw [length_wordPow, hulen] at hlen
      nlinarith
    · have hge : k + 1 ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe, I,
        Finset.mem_filter, mem_wordsOfLength]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hwU : wordPow u m ∈ alphabetStar U := wordPow_mem_alphabetStar huU m
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
          rw [Nat.add_comm 1 m', wordPow_succ, List.take_append_of_le_length (by rw [hulen]),
            ← hulen, List.take_length]
        · intro j hj1 hj2
          change j + (k + 1) < (wordPow u m).length at hj2
          have hsublen : (((wordPow u m).drop j).take (k + 1)).length = k + 1 := by
            simp only [List.length_take, List.length_drop]
            exact min_eq_left (by omega)
          refine ⟨⟨mem_alphabetStar.mpr (fun c hc ↦
              mem_alphabetStar.mp hwU c (List.mem_of_mem_drop (List.mem_of_mem_take hc))),
            hsublen⟩, ?_⟩
          let win := ((wordPow u m).drop j).take (k + 1)
          have hcnt : ∀ l : List α, l.count a =
              ((List.finRange l.length).filter (fun idx ↦ decide (l[idx.1] = a))).length := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ih =>
              rw [List.count_cons, ih]
              simp only [List.length_cons, List.finRange_succ, List.filter_cons]
              have hmap :
                  ((List.finRange xs.length).map Fin.succ).filter
                    (fun idx : Fin (xs.length + 1) ↦ decide ((x :: xs)[idx.1] = a)) =
                  ((List.finRange xs.length).filter
                    (fun idx ↦ decide (xs[idx.1] = a))).map Fin.succ := by
                rw [List.filter_map]
                rfl
              rw [hmap]
              by_cases hxa : x = a
              · simp [hxa, Nat.add_comm]
              · simp [hxa]
          rw [hcnt win]
          have hwin_get : ∀ idx : Fin win.length,
              win[idx.1] = if (j + idx.1) % (k + 1) = 0 then a else b := by
            intro idx
            have hidx_lt : idx.1 < k + 1 := lt_of_lt_of_eq idx.2 hsublen
            have hlt : j + idx.1 < (wordPow u m).length := by omega
            have h1 : win[idx.1] = (wordPow u m)[j + idx.1]'hlt := by
              simp [win, List.getElem_take, List.getElem_drop]
            rw [h1, hpow_get m (j + idx.1) hlt]
          let r0 : ℕ := (k + 1 - j % (k + 1)) % (k + 1)
          have hr0_lt : r0 < win.length := by
            rw [hsublen]
            exact Nat.mod_lt _ (by omega)
          have huniq : ∀ idx : Fin win.length, (win[idx.1] = a) ↔ idx.1 = r0 := by
            intro idx
            rw [hwin_get idx]
            have hne : (if (j + idx.1) % (k + 1) = 0 then a else b) = a ↔
                (j + idx.1) % (k + 1) = 0 := by
              split_ifs with h0
              · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
              · exact ⟨fun h ↦ False.elim (hab h.symm), fun h ↦ False.elim (h0 h)⟩
            rw [hne]
            have hidx_lt : idx.1 < k + 1 := lt_of_lt_of_eq idx.2 hsublen
            have hjmod : j % (k + 1) < k + 1 := Nat.mod_lt j (by omega)
            constructor
            · intro hdiv
              have hmod : (j % (k + 1) + idx.1) % (k + 1) = 0 := by
                simpa [Nat.add_mod] using hdiv
              by_cases hj0 : j % (k + 1) = 0
              · simp only [r0, hj0, Nat.sub_zero, Nat.mod_self]
                rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt hidx_lt] at hmod
                exact hmod
              · have hsum : j % (k + 1) + idx.1 = k + 1 := by
                  have hlt2 : j % (k + 1) + idx.1 < 2 * (k + 1) := by omega
                  have hq := Nat.div_add_mod (j % (k + 1) + idx.1) (k + 1)
                  rw [hmod, Nat.add_zero] at hq
                  have hge1 : 1 ≤ (j % (k + 1) + idx.1) / (k + 1) := by
                    by_contra h0
                    have hz : (j % (k + 1) + idx.1) / (k + 1) = 0 :=
                      Nat.eq_zero_of_not_pos (fun hp ↦ h0 hp)
                    rw [hz, Nat.mul_zero] at hq
                    omega
                  have hlt1 : (j % (k + 1) + idx.1) / (k + 1) < 2 :=
                    Nat.div_lt_of_lt_mul (by omega)
                  have hd1 : (j % (k + 1) + idx.1) / (k + 1) = 1 := by omega
                  rw [hd1, Nat.mul_one] at hq
                  exact hq.symm
                have hr0_eq : r0 = k + 1 - j % (k + 1) := Nat.mod_eq_of_lt (by omega)
                omega
            · intro heq
              rw [heq]
              by_cases hj0 : j % (k + 1) = 0
              · simp only [r0, hj0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
              · have hjpos : 0 < j % (k + 1) := Nat.pos_of_ne_zero hj0
                have hsub_lt : k + 1 - j % (k + 1) < k + 1 := by omega
                have hr0_eq : r0 = k + 1 - j % (k + 1) := Nat.mod_eq_of_lt hsub_lt
                rw [hr0_eq, Nat.add_mod, Nat.mod_eq_of_lt hsub_lt]
                have hadd : j % (k + 1) + (k + 1 - j % (k + 1)) = k + 1 := by omega
                rw [hadd, Nat.mod_self]
          have hfilt : (List.finRange win.length).filter (fun idx ↦ decide (win[idx.1] = a)) =
              [⟨r0, hr0_lt⟩] := by
            have hnodup : ((List.finRange win.length).filter
                (fun idx ↦ decide (win[idx.1] = a))).Nodup :=
              (List.nodup_finRange _).filter _
            have hmem : ∀ x : Fin win.length,
                x ∈ (List.finRange win.length).filter (fun idx ↦ decide (win[idx.1] = a)) ↔
                x = ⟨r0, hr0_lt⟩ := by
              intro x
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, huniq,
                Fin.ext_iff]
            have h1 : ⟨r0, hr0_lt⟩ ∈ (List.finRange win.length).filter
                (fun idx ↦ decide (win[idx.1] = a)) := (hmem _).mpr rfl
            cases hL : (List.finRange win.length).filter (fun idx ↦ decide (win[idx.1] = a)) with
            | nil => rw [hL] at h1; simp at h1
            | cons x xs =>
              have hx : x = ⟨r0, hr0_lt⟩ := (hmem x).mp (by rw [hL]; simp)
              subst hx
              cases xs with
              | nil => rfl
              | cons y ys =>
                have hy : y = ⟨r0, hr0_lt⟩ := (hmem y).mp (by rw [hL]; simp)
                subst hy
                rw [hL] at hnodup
                simp at hnodup
          rw [hfilt]
          rfl
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
          rw [Nat.add_comm 1 m', wordPow_succ_right]
          have hidx : (wordPow u m' ++ u).length - (k + 1) = (wordPow u m').length := by
            simp [hulen]
          rw [hidx, List.drop_left]
      · rintro ⟨hB, hI, hE⟩
        have hallWin : ∀ j : ℕ, j + (k + 1) ≤ w.length →
            ((w.drop j).take (k + 1)).count a = 1 ∧
            ((w.drop j).take (k + 1)) ∈ alphabetStar U := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            simp only [List.drop_zero, hB]
            exact ⟨huCount, huU⟩
          · by_cases hjE : j + (k + 1) = w.length
            · have hjeq : j = w.length - (k + 1) := by omega
              subst hjeq
              have htk : (w.drop (w.length - (k + 1))).take (k + 1) =
                  w.drop (w.length - (k + 1)) := by
                rw [List.take_of_length_le (by simp; omega)]
              rw [htk, hE]
              exact ⟨huCount, huU⟩
            · have h := hI j (by omega) (by omega)
              exact ⟨h.2, h.1.1⟩
        have hstep : ∀ j : ℕ, (hj : j + (k + 1) < w.length) →
            (w[j]'(by omega) = a ↔ w[j + (k + 1)]'hj = a) := by
          intro j hj
          have h1 := (hallWin j (by omega)).1
          have h2 := (hallWin (j + 1) (by omega)).1
          let mid := (w.drop (j + 1)).take k
          have hw1 : (w.drop j).take (k + 1) = w[j]'(by omega) :: mid := by
            apply List.ext_getElem
            · simp only [mid, List.length_take, List.length_drop, List.length_cons]; omega
            · intro i hi1 hi2
              cases i with
              | zero => simp [List.getElem_take, List.getElem_drop]
              | succ i' =>
                simp only [mid, List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
                congr 1; omega
          have hw2 : (w.drop (j + 1)).take (k + 1) = mid ++ [w[j + (k + 1)]'hj] := by
            apply List.ext_getElem
            · simp only [mid, List.length_take, List.length_drop, List.length_append,
                List.length_singleton]; omega
            · intro i hi1 hi2
              by_cases hik : i < k
              · rw [List.getElem_append_left (by simp [mid]; omega)]
                simp [mid, List.getElem_take, List.getElem_drop]
              · have hik' : i = k := by
                  simp only [List.length_take, List.length_drop] at hi1; omega
                subst i
                have hmidlen : mid.length = k := by simp [mid]; omega
                rw [List.getElem_append_right (by omega)]
                simp only [hmidlen, Nat.sub_self, List.getElem_singleton, List.getElem_take,
                  List.getElem_drop]
                congr 1; omega
          simp only [hw1, List.count_cons, beq_iff_eq] at h1
          simp only [hw2, List.count_append, List.count_singleton, beq_iff_eq] at h2
          by_cases hja : w[j]'(by omega) = a <;> by_cases hka : w[j + (k + 1)]'hj = a
          · simp [hja, hka]
          · simp [hja, hka] at h1 h2; omega
          · simp [hja, hka] at h1 h2; omega
          · simp [hja, hka]
        have hmemU : ∀ i (hi : i < w.length), w[i]'hi = a ∨ w[i]'hi = b := by
          intro i hi
          by_cases hik : i + (k + 1) ≤ w.length
          · have hU := (hallWin i hik).2
            have h0 : w[i]'hi ∈ (w.drop i).take (k + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨0, by simp; omega, by simp⟩
            have hc := mem_alphabetStar.mp hU (w[i]'hi) h0
            simpa [U] using hc
          · have hU := (hallWin (w.length - (k + 1)) (by omega)).2
            have h0 : w[i]'hi ∈ (w.drop (w.length - (k + 1))).take (k + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨i - (w.length - (k + 1)), by simp; omega, by
                simp only [List.getElem_take, List.getElem_drop]
                congr 1; omega⟩
            have hc := mem_alphabetStar.mp hU (w[i]'hi) h0
            simpa [U] using hc
        have hper : ∀ i (hi : i < w.length), w[i]'hi = if i % (k + 1) = 0 then a else b := by
          intro i
          induction i using Nat.strong_induction_on with
          | _ i ih =>
            intro hi
            by_cases hik : i < k + 1
            · have hget := congrArg (fun l ↦ l[i]?) hB
              rw [List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hi, hu_get i] at hget
              simp only [hik, ↓reduceIte, Option.some.injEq] at hget
              rw [hget, Nat.mod_eq_of_lt hik]
            · have hih := ih (i - (k + 1)) (by omega) (by omega)
              have hst := hstep (i - (k + 1)) (by omega)
              have hadd : i - (k + 1) + (k + 1) = i := by omega
              have hmod : (i - (k + 1)) % (k + 1) = i % (k + 1) := by
                conv_rhs => rw [← hadd]
                rw [Nat.add_mod_right]
              rw [hmod] at hih
              have hst' : w[i - (k + 1)]'(by omega) = a ↔ w[i]'hi = a := by
                simpa only [hadd] using hst
              by_cases hm0 : i % (k + 1) = 0
              · simp only [hm0, ↓reduceIte] at hih ⊢
                exact hst'.mp hih
              · simp only [hm0, ↓reduceIte] at hih ⊢
                rcases hmemU i hi with ha' | hb'
                · exact False.elim (hab ((hst'.mpr ha').symm.trans hih))
                · exact hb'
        have hlast_a : w[w.length - (k + 1)]'(by omega) = a := by
          have hget := congrArg (fun l ↦ l[0]?) hE
          simp only [List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega : w.length - (k + 1) < w.length),
            show u[0]? = some a by simp [u], Option.some.injEq] at hget
          exact hget
        have hdiv : (k + 1) ∣ w.length := by
          have hperLast := hper (w.length - (k + 1)) (by omega)
          rw [hlast_a] at hperLast
          have hmod0 : (w.length - (k + 1)) % (k + 1) = 0 := by
            by_contra hne
            simp only [hne, ↓reduceIte] at hperLast
            exact hab hperLast
          have hsub : w.length - (k + 1) + (k + 1) = w.length := by omega
          rw [Nat.dvd_iff_mod_eq_zero, ← hsub, Nat.add_mod_right]
          exact hmod0
        obtain ⟨m, hmEq⟩ := hdiv
        refine ⟨m, by nlinarith, ?_⟩
        apply List.ext_getElem
        · rw [length_wordPow, hulen]; nlinarith
        · intro i hi1 hi2
          rw [hper i hi1, hpow_get m i hi2]

theorem langPeriodic_not_mem_slt (a b : α) {k : ℕ} (hk : 1 ≤ k) :
    langPeriodic a b k ∉ SLT k := by
  intro hSLT
  rw [mem_slt_iff] at hSLT
  rcases hSLT with ⟨U, hOn⟩
  rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hEq⟩
  let u := [a] ++ wordPow [b] k
  let w := u ++ u
  let w' := [a] ++ wordPow [b] (k + 1) ++ u
  have hwL : w ∈ langPeriodic a b k :=
    ⟨2, by decide, by simp [w, u, wordPow_succ, wordPow_zero]⟩
  have hge_w : k ≤ w.length := by simp [w, u, wordPow_singleton]; omega
  rw [hEq, mem_sltLanguage_of_ge hge_w] at hwL
  have hge_w' : k ≤ w'.length := by simp [w', u, wordPow_singleton]; omega
  have hw'_in : w' ∈ langPeriodic a b k := by
    rw [hEq, mem_sltLanguage_of_ge hge_w']
    have htakeEq : w'.take k = w.take k := by
      have h1 : w' = ([a] ++ List.replicate k b) ++ ([b, a] ++ List.replicate k b) := by
        simp only [w', u, wordPow_singleton]
        rw [List.replicate_succ']
        simp [List.append_assoc]
      have h2 : w = ([a] ++ List.replicate k b) ++ ([a] ++ List.replicate k b) := by
        simp [w, u, wordPow_singleton]
      have hle : k ≤ ([a] ++ List.replicate k b).length := by simp
      rw [h1, h2, List.take_append_of_le_length hle, List.take_append_of_le_length hle]
    have hdrop2 : w'.drop 2 = w.drop 1 := by
      have h1 : w' = a :: b :: (List.replicate k b ++ u) := by
        simp [w', wordPow_singleton]
      have h2 : w = a :: (List.replicate k b ++ u) := by
        simp [w, u, wordPow_singleton]
      rw [h1, h2]
      rfl
    have hsuffEq : w'.drop (w'.length - k) = w.drop (w.length - k) := by
      have h1 : w'.drop (w'.length - k) = (w'.drop 2).drop (k + 1) := by
        rw [List.drop_drop]; congr 1; simp [w', u, wordPow_singleton]; omega
      have h2 : w.drop (w.length - k) = (w.drop 1).drop (k + 1) := by
        rw [List.drop_drop]; congr 1; simp [w, u, wordPow_singleton]; omega
      rw [h1, h2, hdrop2]
    refine ⟨htakeEq ▸ hwL.1, fun j hj1 hj2 ↦ ?_, hsuffEq ▸ hwL.2.2⟩
    by_cases hjEq : j = 1
    · subst hjEq
      have hsub1 : (w'.drop 1).take k = (w.drop 1).take k := by
        have hd1 : w'.drop 1 = List.replicate (k + 1) b ++ u := by
          simp only [w', wordPow_singleton, List.cons_append, List.nil_append,
            List.drop_succ_cons, List.drop_zero]
        have hd2 : w.drop 1 = List.replicate k b ++ u := by
          simp only [w, u, wordPow_singleton, List.cons_append, List.nil_append,
            List.drop_succ_cons, List.drop_zero]
        rw [hd1, hd2, List.take_append_of_le_length (by simp),
          List.take_append_of_le_length (by simp), List.take_replicate, List.take_replicate,
          min_eq_left (Nat.le_succ k), min_self]
      rw [hsub1]
      exact hwL.2.1 1 (le_refl 1) (by simp [w, u, wordPow_singleton]; omega)
    · have hjge2 : 2 ≤ j := by omega
      have hdrop_j : w'.drop j = w.drop (j - 1) := by
        have h1 : w'.drop j = (w'.drop 2).drop (j - 2) := by
          rw [List.drop_drop]; congr 1; omega
        have h2 : w.drop (j - 1) = (w.drop 1).drop (j - 2) := by
          rw [List.drop_drop]; congr 1; omega
        rw [h1, h2, hdrop2]
      rw [hdrop_j]
      exact hwL.2.1 (j - 1) (by omega) (by
        simp only [w', w, u, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate] at hj2 ⊢; omega)
  rcases hw'_in with ⟨m, _, hmEq⟩
  have hlen := congrArg List.length hmEq
  simp only [w', u, List.length_append, List.length_singleton, length_wordPow, wordPow_singleton,
    List.length_replicate] at hlen
  have hmod := congrArg (fun n ↦ n % (k + 1)) hlen
  have hl : (1 + (k + 1) + (1 + k)) % (k + 1) = 1 := by
    have hrewrite : 1 + (k + 1) + (1 + k) = 1 + 2 * (k + 1) := by omega
    rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hr : (m * (1 + k)) % (k + 1) = 0 := by
    rw [Nat.add_comm 1 k, Nat.mul_mod_left]
  omega

theorem slt_succ_not_subset [Infinite α] {k : ℕ} (hk : 1 ≤ k) :
    ¬ (SLT (α := α) (k + 1) ⊆ SLT k) := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  intro hsub
  exact langPeriodic_not_mem_slt a b hk (hsub (langPeriodic_mem_slt_succ hab hk))

/-- For every `k ≥ 1`, `SLT k` and `SLT (k + 1)` are **incomparable** under the paper's
explicit `SLT_k` definition (`main.tex:245-248, 276-278`). -/
theorem slt_incomparable_succ [Infinite α] {k : ℕ} (hk : 1 ≤ k) :
    Incomparable (SLT (α := α) k) (SLT (k + 1)) :=
  incomparable_iff.mpr ⟨slt_not_subset_succ hk, slt_succ_not_subset hk⟩

theorem singleton_pow_succ_mem_fin (a : α) (k : ℕ) :
    ({wordPow [a] (k + 1)} : Language α) ∈ FIN := by
  classical
  refine mem_fin_iff.mpr ⟨{a}, isFiniteOn_iff.mpr ⟨overAlphabet_iff.mpr ?_, Set.finite_singleton _⟩⟩
  rintro w hw
  change w = wordPow [a] (k + 1) at hw
  subst hw
  exact wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) (k + 1)

theorem singleton_pow_succ_not_mem_slt (a : α) (k : ℕ) :
    ({wordPow [a] (k + 1)} : Language α) ∉ SLT k := by
  intro hSLT
  rw [mem_slt_iff] at hSLT
  rcases hSLT with ⟨U, hOn⟩
  rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hEq⟩
  have h1 : wordPow [a] (k + 1) ∈ ({wordPow [a] (k + 1)} : Language α) := rfl
  rw [hEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])] at h1
  have hB : wordPow [a] k ∈ (B : Set (List α)) := by
    have := h1.1
    simp only [wordPow_singleton, List.take_replicate, min_eq_left (Nat.le_succ k)] at this
    rwa [wordPow_singleton]
  have hE : wordPow [a] k ∈ (E : Set (List α)) := by
    have := h1.2.2
    simp only [wordPow_singleton, List.length_replicate, Nat.add_sub_cancel_left,
      List.drop_replicate, Nat.add_sub_cancel] at this
    rwa [wordPow_singleton]
  have h2 : wordPow [a] k ∈ ({wordPow [a] (k + 1)} : Language α) := by
    rw [hEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
    refine ⟨by simpa [wordPow_singleton] using hB,
      fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2,
      by simpa [wordPow_singleton] using hE⟩
  have hlen := congrArg List.length h2
  simp [wordPow_singleton] at hlen

/-- **Repaired strict `SLT` hierarchy**: `SLT k ⊂ SLT k'` for all `k ≥ 1` and `k' ≥ k + 2`. -/
theorem slt_ssubset_of_add_two_le [Nonempty α] {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k + 2 ≤ k') :
    SLT (α := α) k ⊂ SLT k' := by
  classical
  refine ssubset_iff_subset_ne.mpr ⟨slt_subset_slt_of_add_two_le hk hkk', fun hEq ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  have hmem : ({wordPow [a] (k + 1)} : Language α) ∈ SLT k' := by
    rw [mem_slt_iff]
    refine ⟨{a}, isSLTOn_iff.mpr ⟨by omega, overAlphabet_iff.mpr (by
        rintro w hw; change w = wordPow [a] (k + 1) at hw; subst hw
        exact wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) (k + 1)),
      ∅, ∅, ∅, {wordPow [a] (k + 1)}, by simp, by simp, by simp, ?_, ?_⟩⟩
    · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
      exact ⟨wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) (k + 1),
        by simp [wordPow_singleton]; omega⟩
    · ext w
      by_cases hlen : w.length < k'
      · rw [mem_sltLanguage_of_lt hlen]
        simp only [Finset.coe_singleton]
        rfl
      · rw [mem_sltLanguage_of_ge (Nat.le_of_not_lt hlen)]
        simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_and, iff_false]
        intro hw
        change w = wordPow [a] (k + 1) at hw
        subst hw
        simp [wordPow_singleton] at hlen
        omega
  rw [← hEq] at hmem
  exact singleton_pow_succ_not_mem_slt a k hmem

theorem slt_ssubset_sltAll [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    SLT (α := α) k ⊂ SLTAll :=
  ssubset_of_ssubset_of_subset (slt_ssubset_of_add_two_le hk (le_refl (k + 2)))
    (slt_subset_sltAll (by omega))

/-! ## Lemmas 2.2–2.5 (`l-mon-slt1`, `l-comb-slt1`, `l-def-slt`, `l-uncomp-def-sltk`) -/

/-- Prefix witness `a^k {a, b}^* ∈ SLT k \ DEF` for all `k ≥ 1`. -/
def langPrefPow (a b : α) (k : ℕ) : Language α :=
  {w : List α | (∀ c ∈ w, c = a ∨ c = b) ∧ w.take k = wordPow [a] k}

theorem langPrefPow_mem_slt (a b : α) {k : ℕ} (hk : 1 ≤ k) :
    langPrefPow a b k ∈ SLT k := by
  classical
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hOver : OverAlphabet U (langPrefPow a b k) :=
    overAlphabet_iff.mpr (fun _ hw ↦ mem_alphabetStar.mpr (fun c hc ↦ by
      rcases hw.1 c hc with rfl | rfl <;> simp [U]))
  rw [mem_slt_iff]
  refine ⟨U, isSLTOn_iff.mpr ⟨hk, hOver, {wordPow [a] k}, wordsOfLength U k,
    wordsOfLength U k, ∅, ?_, fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp hw, by simp, ?_⟩⟩
  · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
    exact ⟨wordPow_singleton_mem_alphabetStar haU k, by simp [wordPow_singleton]⟩
  · ext w
    by_cases hlen : w.length < k
    · rw [mem_sltLanguage_of_lt hlen]
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, htk⟩
      have := congrArg List.length htk
      simp only [List.length_take, wordPow_singleton, List.length_replicate] at this
      omega
    · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe, mem_wordsOfLength,
        List.length_take, List.length_drop]
      constructor
      · rintro ⟨hwAB, htk⟩
        have hwU : w ∈ alphabetStar U :=
          mem_alphabetStar.mpr (fun c hc ↦ by rcases hwAB c hc with rfl | rfl <;> simp [U])
        refine ⟨htk, fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr (fun c hc ↦
            mem_alphabetStar.mp hwU c (List.mem_of_mem_drop (List.mem_of_mem_take hc))),
          by omega⟩, ⟨mem_alphabetStar.mpr (fun c hc ↦
            mem_alphabetStar.mp hwU c (List.mem_of_mem_drop hc)), by omega⟩⟩
      · rintro ⟨htk, hI, ⟨hE, _⟩⟩
        refine ⟨?_, htk⟩
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        by_cases hik : i < k
        · have hget := congrArg (fun l ↦ l[i]?) htk
          simp only [List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hi,
            wordPow_singleton, List.getElem?_replicate, hik, ↓reduceIte,
            Option.some.injEq] at hget
          exact Or.inl hget
        · by_cases hiE : w.length - k ≤ i
          · have hcU : w[i] ∈ U := by
              apply mem_alphabetStar.mp hE
              rw [List.mem_iff_getElem]
              exact ⟨i - (w.length - k), by simp; omega, by
                simp [List.getElem_drop, Nat.add_sub_of_le hiE]⟩
            simpa [U] using hcU
          · have hcU : w[i] ∈ U := by
              apply mem_alphabetStar.mp (hI i (by omega) (by omega)).1
              rw [List.mem_iff_getElem]
              exact ⟨0, by simp; omega, by simp⟩
            simpa [U] using hcU

theorem langPrefPow_not_mem_def {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    langPrefPow a b k ∉ DEF := by
  classical
  intro hDef
  rw [mem_def_iff] at hDef
  rcases hDef with ⟨U, hDefOn⟩
  rcases isDefiniteOn_iff.mp hDefOn with ⟨A, B, _, _, hEq⟩
  let m : ℕ := (A ∪ B).sup List.length + k + 1
  have hmA : ∀ w ∈ A, w.length < m := fun w hw ↦ by
    have := Finset.le_sup (f := List.length) (Finset.mem_union_left B hw); omega
  have hmB : ∀ w ∈ B, w.length < m := fun w hw ↦ by
    have := Finset.le_sup (f := List.length) (Finset.mem_union_right A hw); omega
  let w := wordPow [a] k ++ wordPow [b] m
  have hwL : w ∈ langPrefPow a b k := by
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hc with hca | hcb
      · exact Or.inl (mem_wordPow_singleton.mp hca).2
      · exact Or.inr (mem_wordPow_singleton.mp hcb).2
    · simp [w, wordPow_singleton]
  rw [hEq] at hwL
  rcases hwL with hwA | ⟨u, huU, d, hdB, hwu⟩
  · have := hmA w (Finset.mem_coe.mp hwA)
    simp [w, wordPow_singleton] at this
  · have hdlt := hmB d hdB
    have hulen : k + 1 ≤ u.length := by
      have hlen := congrArg List.length hwu
      simp [w, wordPow_singleton] at hlen; omega
    have hbU : b ∈ U := by
      have hget := congrArg (fun l ↦ l[k]?) hwu
      have hlt_u : k < u.length := by omega
      have hlt_w : k < w.length := by simp [w, wordPow_singleton]; omega
      rw [List.getElem?_append_left hlt_u, List.getElem?_eq_getElem hlt_u,
        List.getElem?_eq_getElem hlt_w] at hget
      have hwk : w[k]'hlt_w = b := by
        simp only [w, wordPow_singleton]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hwk, Option.some.injEq] at hget
      exact hget ▸ mem_alphabetStar.mp huU u[k] (List.getElem_mem hlt_u)
    have hbad : wordPow [b] k ++ d ∈ langPrefPow a b k := by
      rw [hEq]
      exact Or.inr ⟨wordPow [b] k, wordPow_singleton_mem_alphabetStar hbU k, d, hdB, rfl⟩
    have htk := hbad.2
    rw [List.take_append_of_le_length (by simp [wordPow_singleton]), wordPow_singleton,
      List.take_replicate, min_self, wordPow_singleton] at htk
    have h0 := congrArg (fun l ↦ l[0]?) htk
    simp only [List.getElem?_replicate, show 0 < k by omega, ↓reduceIte, Option.some.injEq] at h0
    exact hab h0.symm

/-- **Lemma 2.2 (`l-mon-slt1`, `main.tex:347-361`)**: `MON ⊂ SLT 1`. -/
theorem lemma_mon_slt1 [Infinite α] : MON (α := α) ⊂ SLT 1 := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  refine ssubset_iff_subset_ne.mpr ⟨mon_subset_slt1, fun hEq ↦ ?_⟩
  have hmem : langAbna a b ∈ MON := hEq.symm ▸ langAbna_mem_slt1 a b
  exact langAbna_not_mem_def hab (nil_subset_def (mon_subset_nil hmem))

theorem mon_ssubset_slt [Infinite α] {k : ℕ} (hk : 1 ≤ k) : MON (α := α) ⊂ SLT k := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  refine ssubset_iff_subset_ne.mpr ⟨mon_subset_slt hk, fun hEq ↦ ?_⟩
  have hmem : langPrefPow a b k ∈ MON := hEq.symm ▸ langPrefPow_mem_slt a b hk
  exact langPrefPow_not_mem_def hab hk (nil_subset_def (mon_subset_nil hmem))

/-- **Lemma 2.3 (`l-comb-slt1`, `main.tex:363-377`)**: `COMB ⊂ SLT 1`. -/
theorem lemma_comb_slt1 [Infinite α] : COMB (α := α) ⊂ SLT 1 := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  refine ssubset_iff_subset_ne.mpr ⟨comb_subset_slt1, fun hEq ↦ ?_⟩
  have hmem : langAbna a b ∈ COMB := hEq.symm ▸ langAbna_mem_slt1 a b
  exact langAbna_not_mem_def hab (comb_subset_def hmem)

theorem comb_ssubset_slt [Infinite α] {k : ℕ} (hk : 1 ≤ k) : COMB (α := α) ⊂ SLT k := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  refine ssubset_iff_subset_ne.mpr ⟨comb_subset_slt hk, fun hEq ↦ ?_⟩
  have hmem : langPrefPow a b k ∈ COMB := hEq.symm ▸ langPrefPow_mem_slt a b hk
  exact langPrefPow_not_mem_def hab hk (comb_subset_def hmem)

/-- **Lemma 2.4 (`l-def-slt`, `main.tex:379-425`)**: `DEF ⊂ SLTAll`. -/
theorem lemma_def_slt [Infinite α] : DEF (α := α) ⊂ SLTAll := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  refine ssubset_iff_subset_ne.mpr ⟨def_subset_sltAll, fun hEq ↦ ?_⟩
  have hmem : langAbna a b ∈ DEF := hEq.symm ▸ slt_subset_sltAll (le_refl 1) (langAbna_mem_slt1 a b)
  exact langAbna_not_mem_def hab hmem

/-- **Lemma 2.5 (`l-uncomp-def-sltk`, `main.tex:433-456`)**: For every `k ≥ 1`, `SLT k` is
incomparable to `FIN`, `NIL`, and `DEF`. -/
theorem lemma_uncomp_def_sltk [Infinite α] {k : ℕ} (hk : 1 ≤ k) :
    Incomparable (SLT (α := α) k) FIN ∧
    Incomparable (SLT (α := α) k) NIL ∧
    Incomparable (SLT (α := α) k) DEF := by
  obtain ⟨a, b, hab⟩ := exists_distinct_two (α := α)
  have h1 : ¬ (SLT (α := α) k ⊆ DEF) := fun hsub ↦
    langPrefPow_not_mem_def hab hk (hsub (langPrefPow_mem_slt a b hk))
  have h2 : ¬ (FIN (α := α) ⊆ SLT k) := fun hsub ↦
    singleton_pow_succ_not_mem_slt a k (hsub (singleton_pow_succ_mem_fin a k))
  refine ⟨incomparable_iff.mpr ⟨fun h ↦ h1 (h.trans (fin_subset_nil.trans nil_subset_def)), h2⟩,
    incomparable_iff.mpr ⟨fun h ↦ h1 (h.trans nil_subset_def), fun h ↦ h2 (fin_subset_nil.trans h)⟩,
    incomparable_iff.mpr ⟨h1, fun h ↦ h2 ((fin_subset_nil.trans nil_subset_def).trans h)⟩⟩

end Papers.arxiv_2208_14725
