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

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.OrderedAutomata
import Papers.arxiv_2208_14725.SubregularInclusions
import Papers.arxiv_2208_14725.SubregularWitnesses

/-!
# Hierarchy of Subregular Language Families (Section 2.2, Lemma `l-ord` & Figure 1)

This module completes Section 2.2 of Dassow and Truthe (`arXiv:2208.14725`, `main.tex:467-575`):

- `lemma_ord` (`l-ord`, `main.tex:488-491`): proves the omitted inclusion `SLT 1 ⊂ ORD` (via
  `{a}^* {b} {a}^* ∈ ORD \ SLTAll`) and `Incomparable (SLT k) ORD` for all `k ≥ 2` (via
  `a^* ∪ b^* ∪ c^* ∈ SLT k \ ORD`).
- Structural union-free, suffix-closed, commutative, and circular separation witnesses.
- `theorem_subregular_hierarchy` (`th-struct-hier`, `main.tex:563-568`, repaired for `SLT_k`):
  full Figure 1 hierarchy proving every proper inclusion and every pairwise incomparability
  across all 15 subregular language families.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## Lemma 2.6 (`l-ord`): `SLT 1 ⊂ ORD` and `Incomparable (SLT k) ORD` (`k ≥ 2`) -/

/-- Witness language `L_{ORD, ¬SLT} = {a}^* {b} {a}^*`. -/
def langOneB (a b : α) : Language α :=
  {w : List α | ∃ m n : ℕ, w = wordPow [a] m ++ [b] ++ wordPow [a] n}

theorem langOneB_mem_ord {a b : α} (hab : a ≠ b) : langOneB a b ∈ ORD := by
  classical
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U (langOneB a b) := by
    apply overAlphabet_iff.mpr
    rintro w ⟨m, n, rfl⟩
    exact append_mem_alphabetStar.mpr
      ⟨append_mem_alphabetStar.mpr ⟨wordPow_singleton_mem_alphabetStar haU m,
          mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbU)⟩,
        wordPow_singleton_mem_alphabetStar haU n⟩
  let M : DFA (↑U) (Fin 3) :=
    { step := fun s x ↦
        if x.1 = a then s
        else if s = 0 then 1 else 2
      start := 0
      accept := {1} }
  have hmono : ∀ x : ↑U, Monotone (fun s : Fin 3 ↦ M.step s x) := by
    intro x s t hst
    simp only [M]
    by_cases hxa : x.1 = a
    · simp only [hxa, ↓reduceIte]; exact hst
    · simp only [hxa, ↓reduceIte]
      by_cases hs : s = 0 <;> by_cases ht : t = 0
      · simp [hs, ht]
      · simp only [hs, ht, ↓reduceIte]; decide
      · exfalso; subst ht; exact hs (Fin.le_zero_iff.mp hst)
      · simp [hs, ht]
  have heval : ∀ u : List ↑U,
      (M.evalFrom 0 u = 0 ↔ ∀ x ∈ u, x.1 = a) ∧
      (M.evalFrom 0 u = 1 ↔ ∃ p q : List ↑U,
        (∀ x ∈ p, x.1 = a) ∧ (∀ x ∈ q, x.1 = a) ∧ u = p ++ [⟨b, hbU⟩] ++ q) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, ⟨fun h ↦ by simp at h, ?_⟩⟩
      rintro ⟨p, q, _, _, hEq⟩
      have := congrArg List.length hEq; simp at this
    | append_singleton u x ih =>
      rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton]
      have hxmem : x.1 = a ∨ x.1 = b := (Finset.mem_insert.mp x.2).imp id Finset.mem_singleton.mp
      constructor
      · constructor
        · intro h0
          have hstep : M.evalFrom 0 u = 0 ∧ x.1 = a := by
            rcases hxmem with hxa | hxb
            · simp only [M, hxa, ↓reduceIte] at h0
              exact ⟨h0, hxa⟩
            · simp only [M, hxb, hab.symm, ↓reduceIte] at h0
              split_ifs at h0 <;> exact absurd h0 (by decide)
          intro y hy
          rcases List.mem_append.mp hy with hyu | hyx
          · exact ih.1.mp hstep.1 y hyu
          · simp only [List.mem_singleton] at hyx; exact hyx ▸ hstep.2
        · intro hall
          have h0 : M.evalFrom 0 u = 0 := ih.1.mpr (fun y hy ↦ hall y (List.mem_append_left _ hy))
          have hxa : x.1 = a := hall x (by simp)
          simp [M, h0, hxa]
      · constructor
        · intro h1
          rcases hxmem with hxa | hxb
          · simp only [M, hxa, ↓reduceIte] at h1
            obtain ⟨p, q, hp, hq, huEq⟩ := ih.2.mp h1
            refine ⟨p, q ++ [x], hp, fun y hy ↦ ?_, by simp [huEq, List.append_assoc]⟩
            rcases List.mem_append.mp hy with hyq | hyx
            · exact hq y hyq
            · simp only [List.mem_singleton] at hyx; exact hyx ▸ hxa
          · simp only [M, hxb, hab.symm, ↓reduceIte] at h1
            have h0 : M.evalFrom 0 u = 0 := by
              split_ifs at h1 with hs0
              · exact hs0
              · simp at h1
            have hxEq : x = ⟨b, hbU⟩ := Subtype.ext hxb
            refine ⟨u, [], ih.1.mp h0, by simp, by simp [hxEq]⟩
        · rintro ⟨p, q, hp, hq, hEq⟩
          cases q using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at hEq
            have huEq : u = p := List.append_inj_left' hEq rfl
            have hxEq : x = ⟨b, hbU⟩ := List.singleton_inj.mp (List.append_inj_right' hEq rfl)
            have h0 : M.evalFrom 0 u = 0 := ih.1.mpr (huEq ▸ hp)
            simp [M, h0, hxEq, hab.symm]
          | append_singleton q' y =>
            have hEq' : u ++ [x] = (p ++ [⟨b, hbU⟩] ++ q') ++ [y] := by
              simpa [List.append_assoc] using hEq
            have huEq : u = p ++ [⟨b, hbU⟩] ++ q' := List.append_inj_left' hEq' rfl
            have hxy : x = y := List.singleton_inj.mp (List.append_inj_right' hEq' rfl)
            have hxa : x.1 = a := hxy ▸ hq y (by simp)
            have h1 : M.evalFrom 0 u = 1 := ih.2.mpr ⟨p, q', hp,
              fun z hz ↦ hq z (List.mem_append_left _ hz), huEq⟩
            simp [M, h1, hxa]
  rw [mem_ord_iff]
  refine ⟨U, isOrderedOn_iff.mpr ⟨hOver, Fin 3, inferInstance, inferInstance, M, hmono, ?_⟩⟩
  ext w
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨List.replicate m ⟨a, haU⟩ ++ [⟨b, hbU⟩] ++ List.replicate n ⟨a, haU⟩, ?_, ?_⟩
    · change M.evalFrom 0 _ = 1
      rw [(heval _).2]
      exact ⟨List.replicate m ⟨a, haU⟩, List.replicate n ⟨a, haU⟩,
        fun x hx ↦ congrArg Subtype.val (List.mem_replicate.mp hx).2,
        fun x hx ↦ congrArg Subtype.val (List.mem_replicate.mp hx).2, rfl⟩
    · simp [wordPow_singleton]
  · rintro ⟨u, hu, rfl⟩
    change M.evalFrom 0 u = 1 at hu
    obtain ⟨p, q, hp, hq, rfl⟩ := (heval u).2.mp hu
    refine ⟨p.length, q.length, ?_⟩
    have hpMap : p.map Subtype.val = wordPow [a] p.length := by
      rw [wordPow_singleton]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < p.length := by simpa using hi
      simp [hp (p[i]'hi') (List.getElem_mem hi')]
    have hqMap : q.map Subtype.val = wordPow [a] q.length := by
      rw [wordPow_singleton]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < q.length := by simpa using hi
      simp [hq (q[i]'hi') (List.getElem_mem hi')]
    simp [hpMap, hqMap]

theorem langOneB_not_mem_sltAll {a b : α} (hab : a ≠ b) : langOneB a b ∉ SLTAll := by
  intro hAll
  rw [mem_sltAll_iff] at hAll
  rcases hAll with ⟨U, hAllOn⟩
  rcases isSLTAllOn_iff.mp hAllOn with ⟨k, hk, hSLTOn⟩
  rcases isSLTOn_iff.mp hSLTOn with ⟨_, _, B, I, E, F, _, _, _, _, hEq⟩
  let w := wordPow [a] k ++ [b] ++ wordPow [a] k
  have hwL : w ∈ langOneB a b := ⟨k, k, rfl⟩
  rw [hEq, mem_sltLanguage_of_ge (by simp [w, wordPow_singleton])] at hwL
  have hB : wordPow [a] k ∈ (B : Set (List α)) := by
    have := hwL.1
    simp only [w, wordPow_singleton] at this
    rwa [List.append_assoc, List.take_append_of_le_length (by simp), List.take_replicate,
      min_self, ← wordPow_singleton] at this
  have hE : wordPow [a] k ∈ (E : Set (List α)) := by
    have := hwL.2.2
    simp only [w, wordPow_singleton] at this
    have hidx : (List.replicate k a ++ [b] ++ List.replicate k a).length - k =
        (List.replicate k a ++ [b]).length := by simp
    rw [hidx, List.drop_left, ← wordPow_singleton] at this
    exact this
  have hbad : wordPow [a] k ∈ langOneB a b := by
    rw [hEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
    refine ⟨by simpa [wordPow_singleton] using hB,
      fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2,
      by simpa [wordPow_singleton] using hE⟩
  rcases hbad with ⟨m, n, hmn⟩
  have hbmem : b ∈ wordPow [a] k := by rw [hmn]; simp
  rw [mem_wordPow_singleton] at hbmem
  exact hab hbmem.2.symm

/-- Three-letter unary union `a^* ∪ b^* ∪ c^* ∈ SLT k \ ORD` for all `k ≥ 2`. -/
def langThreeUnary (a b c : α) : Language α :=
  {w : List α | (∀ x ∈ w, x = a) ∨ (∀ x ∈ w, x = b) ∨ (∀ x ∈ w, x = c)}

theorem langThreeUnary_mem_slt {a b c : α} {k : ℕ} (hk : 2 ≤ k) :
    langThreeUnary a b c ∈ SLT k := by
  classical
  let U : Finset α := {a, b, c}
  have hOver : OverAlphabet U (langThreeUnary a b c) := by
    apply overAlphabet_iff.mpr
    rintro w (hw | hw | hw) <;>
      exact mem_alphabetStar.mpr (fun x hx ↦ by rw [hw x hx]; simp [U])
  let K : Finset (List α) := {wordPow [a] k, wordPow [b] k, wordPow [c] k}
  let F : Finset (List α) := (wordsOfLengthLt U k).filter (fun w ↦ w ∈ langThreeUnary a b c)
  have hK : ∀ w ∈ K, w ∈ alphabetStar U ∧ w.length = k := by
    intro w hw
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact ⟨wordPow_singleton_mem_alphabetStar (by simp [U]) k, by simp [wordPow_singleton]⟩
  rw [mem_slt_iff]
  refine ⟨U, isSLTOn_iff.mpr ⟨by omega, hOver, K, K, K, F, hK, hK, hK,
    fun _ hw ↦ mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1, ?_⟩⟩
  ext w
  by_cases hlen : w.length < k
  · rw [mem_sltLanguage_of_lt hlen]
    simp only [F, Finset.mem_coe, Finset.mem_filter, mem_wordsOfLengthLt]
    exact ⟨fun hw ↦ ⟨⟨overAlphabet_iff.mp hOver w hw, hlen⟩, hw⟩, fun hw ↦ hw.2⟩
  · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
    rw [mem_sltLanguage_of_ge hge]
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hwL
      have hrep : ∀ x : α, (∀ y ∈ w, y = x) →
          w.take k = wordPow [x] k ∧
          (∀ j, 1 ≤ j → j + k < w.length → (w.drop j).take k = wordPow [x] k) ∧
          w.drop (w.length - k) = wordPow [x] k := by
        intro x hwx
        have hwEq : w = List.replicate w.length x := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp [hwx w[i] (List.getElem_mem hi)]
        rw [hwEq]
        refine ⟨by simp [wordPow_singleton, List.take_replicate, min_eq_left hge],
          fun j _ hj2 ↦ by
            simp only [List.length_replicate] at hj2
            simp only [wordPow_singleton, List.drop_replicate, List.take_replicate]
            rw [min_eq_left (by omega)],
          by simp only [wordPow_singleton, List.length_replicate, List.drop_replicate]
             congr 1; omega⟩
      rcases hwL with hwa | hwb | hwc
      · have h := hrep a hwa
        exact ⟨Or.inl h.1, fun j hj1 hj2 ↦ Or.inl (h.2.1 j hj1 hj2), Or.inl h.2.2⟩
      · have h := hrep b hwb
        exact ⟨Or.inr (Or.inl h.1), fun j hj1 hj2 ↦ Or.inr (Or.inl (h.2.1 j hj1 hj2)),
          Or.inr (Or.inl h.2.2)⟩
      · have h := hrep c hwc
        exact ⟨Or.inr (Or.inr h.1), fun j hj1 hj2 ↦ Or.inr (Or.inr (h.2.1 j hj1 hj2)),
          Or.inr (Or.inr h.2.2)⟩
    · rintro ⟨hB, hI, hE⟩
      have hallWin : ∀ j : ℕ, j + k ≤ w.length →
          ∃ x : α, (x = a ∨ x = b ∨ x = c) ∧ (w.drop j).take k = List.replicate k x := by
        intro j hj
        have hmem : (w.drop j).take k = wordPow [a] k ∨
            (w.drop j).take k = wordPow [b] k ∨ (w.drop j).take k = wordPow [c] k := by
          by_cases hj0 : j = 0
          · subst hj0; simpa using hB
          · by_cases hjE : j + k = w.length
            · have hjeq : j = w.length - k := by omega
              subst hjeq
              rw [List.take_of_length_le (by simp; omega)]
              exact hE
            · exact hI j (by omega) (by omega)
        rcases hmem with ha' | hb' | hc'
        · exact ⟨a, Or.inl rfl, wordPow_singleton a k ▸ ha'⟩
        · exact ⟨b, Or.inr (Or.inl rfl), wordPow_singleton b k ▸ hb'⟩
        · exact ⟨c, Or.inr (Or.inr rfl), wordPow_singleton c k ▸ hc'⟩
      obtain ⟨x0, hx0, hwin0⟩ := hallWin 0 (by omega)
      have hallEq : ∀ i (hi : i < w.length), w[i]'hi = x0 := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          intro hi
          by_cases hik : i < k
          · have hget := congrArg (fun l ↦ l[i]?) hwin0
            simp only [List.drop_zero, List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hi,
              List.getElem?_replicate, hik, ↓reduceIte, Option.some.injEq] at hget
            exact hget
          · obtain ⟨x, _, hwin⟩ := hallWin (i + 1 - k) (by omega)
            have hprev := ih (i - 1) (by omega) (by omega)
            have hget1 := congrArg (fun l ↦ l[k - 2]?) hwin
            have hidx1 : i + 1 - k + (k - 2) = i - 1 := by omega
            simp only [List.getElem?_take_of_lt (by omega : k - 2 < k), List.getElem?_drop, hidx1,
              List.getElem?_eq_getElem (by omega : i - 1 < w.length),
              List.getElem?_replicate, show k - 2 < k by omega, ↓reduceIte,
              Option.some.injEq] at hget1
            have hxEq : x = x0 := hget1.symm.trans hprev
            have hget2 := congrArg (fun l ↦ l[k - 1]?) hwin
            have hidx2 : i + 1 - k + (k - 1) = i := by omega
            simp only [List.getElem?_take_of_lt (by omega : k - 1 < k), List.getElem?_drop, hidx2,
              List.getElem?_eq_getElem hi, List.getElem?_replicate, show k - 1 < k by omega,
              ↓reduceIte, Option.some.injEq] at hget2
            exact hget2.trans hxEq
      have hwx0 : ∀ y ∈ w, y = x0 := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        exact hallEq i hi
      rcases hx0 with rfl | rfl | rfl
      · exact Or.inl hwx0
      · exact Or.inr (Or.inl hwx0)
      · exact Or.inr (Or.inr hwx0)

/-- Pigeonhole stabilization helper for monotone endomorphisms of a finite partial order. -/
private theorem monotone_iter_stabilizes {σ : Type*} [Finite σ] [PartialOrder σ]
    {f : σ → σ} (hf : Monotone f) (s0 : σ) :
    (s0 ≤ f s0 → ∃ n : ℕ, 1 ≤ n ∧ s0 ≤ f^[n] s0 ∧ f (f^[n] s0) = f^[n] s0) ∧
    (f s0 ≤ s0 → ∃ n : ℕ, 1 ≤ n ∧ f^[n] s0 ≤ s0 ∧ f (f^[n] s0) = f^[n] s0) := by
  have : Fintype σ := Fintype.ofFinite σ
  have hinc : s0 ≤ f s0 → ∀ m : ℕ, f^[m] s0 ≤ f^[m + 1] s0 := by
    intro h0 m
    induction m with
    | zero => exact h0
    | succ m ih =>
      conv_lhs => rw [Function.iterate_succ_apply' f m s0]
      conv_rhs => rw [Function.iterate_succ_apply' f (m + 1) s0]
      exact hf ih
  have hdec : f s0 ≤ s0 → ∀ m : ℕ, f^[m + 1] s0 ≤ f^[m] s0 := by
    intro h0 m
    induction m with
    | zero => exact h0
    | succ m ih =>
      conv_lhs => rw [Function.iterate_succ_apply' f (m + 1) s0]
      conv_rhs => rw [Function.iterate_succ_apply' f m s0]
      exact hf ih
  constructor
  · intro h0
    have hmono : Monotone (fun m : ℕ ↦ f^[m] s0) := monotone_nat_of_le_succ (hinc h0)
    have hnotInj : ¬ Function.Injective (fun m : Fin (Fintype.card σ + 1) ↦ f^[m.1 + 1] s0) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnotInj
    push Not at hnotInj
    obtain ⟨i, j, hEq, hne⟩ := hnotInj
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt with hij | hji
    · refine ⟨i.1 + 1, by omega, hmono (by omega : 0 ≤ i.1 + 1), ?_⟩
      apply le_antisymm
      · have hle1 : f^[i.1 + 1 + 1] s0 ≤ f^[j.1 + 1] s0 := hmono (by omega)
        rw [Function.iterate_succ_apply' f (i.1 + 1), ← hEq] at hle1
        exact hle1
      · simpa only [Function.iterate_succ_apply'] using hinc h0 (i.1 + 1)
    · refine ⟨j.1 + 1, by omega, hmono (by omega : 0 ≤ j.1 + 1), ?_⟩
      apply le_antisymm
      · have hle1 : f^[j.1 + 1 + 1] s0 ≤ f^[i.1 + 1] s0 := hmono (by omega)
        rw [Function.iterate_succ_apply' f (j.1 + 1), hEq] at hle1
        exact hle1
      · simpa only [Function.iterate_succ_apply'] using hinc h0 (j.1 + 1)
  · intro h0
    have hanti : Antitone (fun m : ℕ ↦ f^[m] s0) := antitone_nat_of_succ_le (hdec h0)
    have hnotInj : ¬ Function.Injective (fun m : Fin (Fintype.card σ + 1) ↦ f^[m.1 + 1] s0) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnotInj
    push Not at hnotInj
    obtain ⟨i, j, hEq, hne⟩ := hnotInj
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt with hij | hji
    · refine ⟨i.1 + 1, by omega, hanti (by omega : 0 ≤ i.1 + 1), ?_⟩
      apply le_antisymm
      · simpa only [Function.iterate_succ_apply'] using hdec h0 (i.1 + 1)
      · have hle1 : f^[j.1 + 1] s0 ≤ f^[i.1 + 1 + 1] s0 := hanti (by omega)
        rw [Function.iterate_succ_apply' f (i.1 + 1), ← hEq] at hle1
        exact hle1
    · refine ⟨j.1 + 1, by omega, hanti (by omega : 0 ≤ j.1 + 1), ?_⟩
      apply le_antisymm
      · simpa only [Function.iterate_succ_apply'] using hdec h0 (j.1 + 1)
      · have hle1 : f^[i.1 + 1] s0 ≤ f^[j.1 + 1 + 1] s0 := hanti (by omega)
        rw [Function.iterate_succ_apply' f (j.1 + 1), hEq] at hle1
        exact hle1

theorem langThreeUnary_not_mem_ord {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    langThreeUnary a b c ∉ ORD := by
  intro hOrd
  rw [mem_ord_iff] at hOrd
  rcases hOrd with ⟨U, hOn⟩
  rcases isOrderedOn_iff.mp hOn with ⟨hOver, σ, _, _, M, hmono, hEq⟩
  have haU : a ∈ U := mem_alphabetStar.mp
    (overAlphabet_iff.mp hOver [a] (Or.inl (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; exact hx))) a (by simp)
  have hbU : b ∈ U := mem_alphabetStar.mp
    (overAlphabet_iff.mp hOver [b] (Or.inr (Or.inl (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; exact hx)))) b (by simp)
  have hcU : c ∈ U := mem_alphabetStar.mp
    (overAlphabet_iff.mp hOver [c] (Or.inr (Or.inr (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; exact hx)))) c (by simp)
  let a' : ↑U := ⟨a, haU⟩
  let b' : ↑U := ⟨b, hbU⟩
  let c' : ↑U := ⟨c, hcU⟩
  have hmono_eval : ∀ w : List ↑U, Monotone (fun s : σ ↦ M.evalFrom s w) := by
    intro w
    induction w with
    | nil => exact monotone_id
    | cons x xs ih =>
      intro s t hst
      exact ih (hmono x hst)
  have heval_rep : ∀ (x : ↑U) (s : σ) (n : ℕ),
      M.evalFrom s (List.replicate n x) = (fun t ↦ M.step t x)^[n] s := by
    intro x s n
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, DFA.evalFrom_cons, ih, Function.iterate_succ_apply]
  have hsame_dir : ∃ x y : ↑U, x.1 ≠ y.1 ∧
      (x.1 = a ∨ x.1 = b ∨ x.1 = c) ∧ (y.1 = a ∨ y.1 = b ∨ y.1 = c) ∧
      ((M.start ≤ M.step M.start x ∧ M.start ≤ M.step M.start y) ∨
       (M.step M.start x ≤ M.start ∧ M.step M.start y ≤ M.start)) := by
    rcases le_total M.start (M.step M.start a') with ha | ha <;>
    rcases le_total M.start (M.step M.start b') with hb | hb <;>
    rcases le_total M.start (M.step M.start c') with hc | hc
    · exact ⟨a', b', hab, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl ⟨ha, hb⟩⟩
    · exact ⟨a', b', hab, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl ⟨ha, hb⟩⟩
    · exact ⟨a', c', hac, Or.inl rfl, Or.inr (Or.inr rfl), Or.inl ⟨ha, hc⟩⟩
    · exact ⟨b', c', hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr ⟨hb, hc⟩⟩
    · exact ⟨b', c', hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl ⟨hb, hc⟩⟩
    · exact ⟨a', c', hac, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr ⟨ha, hc⟩⟩
    · exact ⟨a', b', hab, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr ⟨ha, hb⟩⟩
    · exact ⟨a', b', hab, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr ⟨ha, hb⟩⟩
  obtain ⟨x, y, hxy, hxMem, hyMem, hdir⟩ := hsame_dir
  have hkill : ∀ (u v : ↑U), u.1 ≠ v.1 →
      (u.1 = a ∨ u.1 = b ∨ u.1 = c) → (v.1 = a ∨ v.1 = b ∨ v.1 = c) →
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      M.evalFrom M.start (List.replicate m u ++ List.replicate n v) =
      M.evalFrom M.start (List.replicate n v) → False := by
    intro u v huv _ hvMem m n hm hn hEqState
    have hvIn : List.replicate n v.1 ∈ langThreeUnary a b c := by
      rcases hvMem with h | h | h
      · exact Or.inl (fun z hz ↦ (List.mem_replicate.mp hz).2.trans h)
      · exact Or.inr (Or.inl (fun z hz ↦ (List.mem_replicate.mp hz).2.trans h))
      · exact Or.inr (Or.inr (fun z hz ↦ (List.mem_replicate.mp hz).2.trans h))
    have hvAcc : M.evalFrom M.start (List.replicate n v) ∈ M.accept := by
      rw [hEq] at hvIn
      rcases hvIn with ⟨w, hwAcc, hwMap⟩
      have hwEq : w = List.replicate n v := by
        apply List.ext_getElem
        · have := congrArg List.length hwMap; simpa using this
        · intro i hi1 hi2
          apply Subtype.ext
          have := congrArg (fun l ↦ l[i]?) hwMap
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, Option.map_some,
            List.getElem?_replicate, show i < n by simpa using hi2, ↓reduceIte,
            Option.some.injEq] at this
          simpa using this
      change M.evalFrom M.start w ∈ M.accept at hwAcc
      exact hwEq ▸ hwAcc
    have huvIn : List.replicate m u.1 ++ List.replicate n v.1 ∈ langThreeUnary a b c := by
      rw [hEq]
      refine ⟨List.replicate m u ++ List.replicate n v, ?_, by simp⟩
      change M.evalFrom M.start _ ∈ M.accept
      rw [hEqState]
      exact hvAcc
    have huMem : u.1 ∈ List.replicate m u.1 ++ List.replicate n v.1 := by
      simp [show m ≠ 0 by omega]
    have hvMem' : v.1 ∈ List.replicate m u.1 ++ List.replicate n v.1 := by
      simp [show n ≠ 0 by omega]
    rcases huvIn with hw | hw | hw <;>
      exact huv ((hw u.1 huMem).trans (hw v.1 hvMem').symm)
  have hfix_iter : ∀ (z : ↑U) (s : σ), M.step s z = s →
      ∀ r : ℕ, M.evalFrom s (List.replicate r z) = s := by
    intro z s hs r
    induction r with
    | zero => rfl
    | succ r ih => rw [List.replicate_succ, DFA.evalFrom_cons, hs, ih]
  rcases hdir with ⟨hxle, hyle⟩ | ⟨hxge, hyge⟩
  · obtain ⟨m, hm, hmx, hfx⟩ := (monotone_iter_stabilizes (hmono x) M.start).1 hxle
    obtain ⟨n, hn, hny, hfy⟩ := (monotone_iter_stabilizes (hmono y) M.start).1 hyle
    rw [← heval_rep x M.start m] at hmx hfx
    rw [← heval_rep y M.start n] at hny hfy
    rcases le_total (M.evalFrom M.start (List.replicate m x))
        (M.evalFrom M.start (List.replicate n y)) with hxyLe | hyxLe
    · apply hkill x y hxy hxMem hyMem m n hm hn
      rw [DFA.evalFrom_of_append]
      apply le_antisymm
      · calc M.evalFrom (M.evalFrom M.start (List.replicate m x)) (List.replicate n y)
            ≤ M.evalFrom (M.evalFrom M.start (List.replicate n y)) (List.replicate n y) :=
              hmono_eval _ hxyLe
          _ = M.evalFrom M.start (List.replicate n y) := hfix_iter y _ hfy n
      · exact hmono_eval _ hmx
    · apply hkill y x hxy.symm hyMem hxMem n m hn hm
      rw [DFA.evalFrom_of_append]
      apply le_antisymm
      · calc M.evalFrom (M.evalFrom M.start (List.replicate n y)) (List.replicate m x)
            ≤ M.evalFrom (M.evalFrom M.start (List.replicate m x)) (List.replicate m x) :=
              hmono_eval _ hyxLe
          _ = M.evalFrom M.start (List.replicate m x) := hfix_iter x _ hfx m
      · exact hmono_eval _ hny
  · obtain ⟨m, hm, hmx, hfx⟩ := (monotone_iter_stabilizes (hmono x) M.start).2 hxge
    obtain ⟨n, hn, hny, hfy⟩ := (monotone_iter_stabilizes (hmono y) M.start).2 hyge
    rw [← heval_rep x M.start m] at hmx hfx
    rw [← heval_rep y M.start n] at hny hfy
    rcases le_total (M.evalFrom M.start (List.replicate m x))
        (M.evalFrom M.start (List.replicate n y)) with hxyLe | hyxLe
    · apply hkill y x hxy.symm hyMem hxMem n m hn hm
      rw [DFA.evalFrom_of_append]
      apply le_antisymm
      · exact hmono_eval _ hny
      · calc M.evalFrom M.start (List.replicate m x)
            = M.evalFrom (M.evalFrom M.start (List.replicate m x)) (List.replicate m x) :=
              (hfix_iter x _ hfx m).symm
          _ ≤ M.evalFrom (M.evalFrom M.start (List.replicate n y)) (List.replicate m x) :=
              hmono_eval _ hxyLe
    · apply hkill x y hxy hxMem hyMem m n hm hn
      rw [DFA.evalFrom_of_append]
      apply le_antisymm
      · exact hmono_eval _ hmx
      · calc M.evalFrom M.start (List.replicate n y)
            = M.evalFrom (M.evalFrom M.start (List.replicate n y)) (List.replicate n y) :=
              (hfix_iter y _ hfy n).symm
          _ ≤ M.evalFrom (M.evalFrom M.start (List.replicate m x)) (List.replicate n y) :=
              hmono_eval _ hyxLe

/-- **Lemma 2.6 (`l-ord`, `main.tex:488-491`)**: `SLT 1 ⊂ ORD`, and `SLT k` is incomparable
to `ORD` for every `k ≥ 2`. -/
theorem lemma_ord [Infinite α] :
    (SLT (α := α) 1 ⊂ ORD) ∧ ∀ k : ℕ, 2 ≤ k → Incomparable (SLT (α := α) k) ORD := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_distinct_three (α := α)
  have hOrdNotSLT : ¬ (ORD (α := α) ⊆ SLTAll) := fun hsub ↦
    langOneB_not_mem_sltAll hab (hsub (langOneB_mem_ord hab))
  refine ⟨ssubset_iff_subset_ne.mpr ⟨slt1_subset_ord, fun hEq ↦
      hOrdNotSLT (hEq.symm ▸ slt_subset_sltAll (le_refl 1))⟩,
    fun k hk ↦ incomparable_iff.mpr ⟨fun hsub ↦ langThreeUnary_not_mem_ord hab hac hbc
        (hsub (langThreeUnary_mem_slt hk)),
      fun hsub ↦ hOrdNotSLT (hsub.trans (slt_subset_sltAll (by omega)))⟩⟩

/-! ## Structural Lemmas for Union-Free Languages -/

private theorem uf_expr_finite_subsingleton {β : Type*} {r : RegularExpression β}
    (hr : IsUnionFreeExpr r) (hfin : (r.matches' : Set (List β)).Finite) :
    (r.matches' : Set (List β)).Subsingleton := by
  induction r with
  | zero =>
    intro u hu
    exact False.elim hu
  | epsilon =>
    intro u hu v hv
    have hu' : u = [] := hu
    have hv' : v = [] := hv
    exact hu'.trans hv'.symm
  | char a =>
    intro u hu v hv
    have hu' : u = [a] := hu
    have hv' : v = [a] := hv
    exact hu'.trans hv'.symm
  | plus r₁ r₂ => exact False.elim ((isUnionFreeExpr_plus r₁ r₂).mp hr)
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [isUnionFreeExpr_comp_iff] at hr
    by_cases h1 : ∃ x₀ : List β, x₀ ∈ r₁.matches'
    · by_cases h2 : ∃ y₀ : List β, y₀ ∈ r₂.matches'
      · obtain ⟨x₀, hx₀⟩ := h1
        obtain ⟨y₀, hy₀⟩ := h2
        have hfin₁ : (r₁.matches' : Set (List β)).Finite := by
          refine Set.Finite.of_finite_image (f := fun x ↦ x ++ y₀) ?_
            (fun u _ v _ huv ↦ List.append_cancel_right huv)
          refine hfin.subset ?_
          rintro _ ⟨x, hx, rfl⟩
          change x ++ y₀ ∈ (r₁ * r₂).matches'
          rw [RegularExpression.matches'_mul, Language.mem_mul]
          exact ⟨x, hx, y₀, hy₀, rfl⟩
        have hfin₂ : (r₂.matches' : Set (List β)).Finite := by
          refine Set.Finite.of_finite_image (f := fun y ↦ x₀ ++ y) ?_
            (fun u _ v _ huv ↦ List.append_cancel_left huv)
          refine hfin.subset ?_
          rintro _ ⟨y, hy, rfl⟩
          change x₀ ++ y ∈ (r₁ * r₂).matches'
          rw [RegularExpression.matches'_mul, Language.mem_mul]
          exact ⟨x₀, hx₀, y, hy, rfl⟩
        have hs₁ := ih₁ hr.1 hfin₁
        have hs₂ := ih₂ hr.2 hfin₂
        intro u hu v hv
        change u ∈ (r₁ * r₂).matches' at hu
        change v ∈ (r₁ * r₂).matches' at hv
        rw [RegularExpression.matches'_mul, Language.mem_mul] at hu hv
        rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [hs₁ hu₁ hv₁, hs₂ hu₂ hv₂]
      · intro u hu
        change u ∈ (r₁ * r₂).matches' at hu
        rw [RegularExpression.matches'_mul, Language.mem_mul] at hu
        rcases hu with ⟨_, _, y, hy, _⟩
        exact False.elim (h2 ⟨y, hy⟩)
    · intro u hu
      change u ∈ (r₁ * r₂).matches' at hu
      rw [RegularExpression.matches'_mul, Language.mem_mul] at hu
      rcases hu with ⟨x, hx, _, _, _⟩
      exact False.elim (h1 ⟨x, hx⟩)
  | star r₁ =>
    by_cases hsub : ∀ w : List β, w ∈ r₁.matches' → w = []
    · intro u hu v hv
      rw [RegularExpression.matches'_star] at hu hv
      have hnil : ∀ w : List β, w ∈ r₁.matches'∗ → w = [] := by
        intro w hw
        obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
        clear hw
        induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatten_cons, hsub x (hL x (by simp)), List.nil_append]
          exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
      exact (hnil u hu).trans (hnil v hv).symm
    · push Not at hsub
      obtain ⟨w, hw, hne⟩ := hsub
      have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
      have hpow : ∀ n : ℕ, wordPow w n ∈ (RegularExpression.star r₁).matches' := by
        intro n
        rw [RegularExpression.matches'_star]
        refine Language.mem_kstar.mpr ⟨List.replicate n w, ?_, fun y hy ↦ ?_⟩
        · induction n with
          | zero => simp [wordPow_zero]
          | succ n ih => rw [List.replicate_succ, List.flatten_cons, wordPow_succ, ← ih]
        · rw [List.mem_replicate] at hy; exact hy.2 ▸ hw
      have hinj : Function.Injective (fun n : ℕ ↦ wordPow w n) := by
        intro m n hEq
        have hlen := congrArg List.length hEq
        simp only [length_wordPow] at hlen
        exact Nat.eq_of_mul_eq_mul_right hpos hlen
      have hinf : Set.Infinite (Set.range (fun n : ℕ ↦ wordPow w n)) :=
        Set.infinite_range_of_injective hinj
      exact False.elim (hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hpow n)))

private theorem uf_finite_subsingleton {L : Language α} (hUF : L ∈ UF) (hfin : Set.Finite L) :
    Set.Subsingleton L := by
  rw [mem_uf_iff] at hUF
  rcases hUF with ⟨U, hOn⟩
  rcases isUnionFreeOn_iff.mp hOn with ⟨_, r, hr, rfl⟩
  have hfin_r : (r.matches' : Set (List ↑U)).Finite := by
    refine Set.Finite.of_finite_image (f := List.map Subtype.val) ?_
      (fun u _ v _ huv ↦ List.map_injective_iff.mpr Subtype.val_injective huv)
    refine hfin.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  have hs := uf_expr_finite_subsingleton hr hfin_r
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact congrArg (List.map Subtype.val) (hs hu hv)

private theorem uf_expr_nil_mem_of_two_singletons {β : Type*} {r : RegularExpression β}
    (hr : IsUnionFreeExpr r) {x y : β} (hxy : x ≠ y)
    (hx : [x] ∈ r.matches') (hy : [y] ∈ r.matches') :
    [] ∈ r.matches' := by
  induction r with
  | zero => exact False.elim hx
  | epsilon => exact rfl
  | char c =>
    have hx' : [x] = [c] := hx
    have hy' : [y] = [c] := hy
    exact False.elim (hxy (List.singleton_inj.mp (hx'.trans hy'.symm)))
  | plus r₁ r₂ => exact False.elim ((isUnionFreeExpr_plus r₁ r₂).mp hr)
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [isUnionFreeExpr_comp_iff] at hr
    change [x] ∈ (r₁ * r₂).matches' at hx
    change [y] ∈ (r₁ * r₂).matches' at hy
    rw [RegularExpression.matches'_mul, Language.mem_mul] at hx hy
    rcases hx with ⟨u₁, hu₁, u₂, hu₂, hux⟩
    rcases hy with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
    have hsplit : ∀ {z : β} {p q : List β}, p ++ q = [z] →
        (p = [z] ∧ q = []) ∨ (p = [] ∧ q = [z]) := by
      intro z p q hpq
      cases p with
      | nil => exact Or.inr ⟨rfl, hpq⟩
      | cons a ps =>
        cases ps with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpq
          exact Or.inl ⟨congrArg (fun t ↦ [t]) hpq.1, hpq.2⟩
        | cons b qs => simp at hpq
    change [] ∈ (r₁ * r₂).matches'
    rw [RegularExpression.matches'_mul, Language.mem_mul]
    rcases hsplit hux with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hsplit hvy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[], ih₁ hr.1 hu₁ hv₁, [], hu₂, rfl⟩
    · exact ⟨[], hv₁, [], hu₂, rfl⟩
    · exact ⟨[], hu₁, [], hv₂, rfl⟩
    · exact ⟨[], hu₁, [], ih₂ hr.2 hu₂ hv₂, rfl⟩
  | star r₁ =>
    rw [RegularExpression.matches'_star]
    exact Language.nil_mem_kstar _

/-! ## Remaining Figure 1 Witnesses -/

private theorem kstar_singleton_eq (w : List α) :
    (({w} : Language α)∗) = {u : List α | ∃ n : ℕ, u = wordPow w n} := by
  ext u
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => simp [wordPow_zero]
    | cons x xs ih =>
      have hx : x = w := hL x (by simp)
      rw [hx, List.flatten_cons, List.length_cons, wordPow_succ,
        ← ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))]
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n w, ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction n with
    | zero => simp [wordPow_zero]
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, wordPow_succ, ← ih]

/-- `{b a^{2n} | n ≥ 0} ∪ {a}^* ∈ SUF \ NC`. -/
def langSufNotNC (a b : α) : Language α :=
  {w : List α | (∃ n : ℕ, w = [b] ++ wordPow [a] (2 * n)) ∨ w ∈ alphabetStar ({a} : Finset α)}

theorem mem_langSufNotNC_iff {a b : α} {w : List α} :
    w ∈ langSufNotNC a b ↔
      (∃ n : ℕ, w = [b] ++ wordPow [a] (2 * n)) ∨ w ∈ alphabetStar ({a} : Finset α) :=
  Iff.rfl

theorem langSufNotNC_mem_suf (a b : α) : langSufNotNC a b ∈ SUF := by
  classical
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U (langSufNotNC a b) := by
    apply overAlphabet_iff.mpr
    rintro w (⟨n, rfl⟩ | hwa)
    · exact append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ hbU),
          wordPow_singleton_mem_alphabetStar haU (2 * n)⟩
    · exact mem_alphabetStar.mpr (fun c hc ↦ by
        have := mem_alphabetStar.mp hwa c hc
        simp only [Finset.mem_singleton] at this; exact this ▸ haU)
  have hpow2 : ∀ n : ℕ, wordPow [a, a] n = wordPow [a] (2 * n) := by
    intro n
    induction n with
    | zero => simp [wordPow_zero]
    | succ n ih =>
      rw [wordPow_succ, ih, wordPow_singleton, wordPow_singleton]
      have h2 : 2 * (n + 1) = 2 + 2 * n := by omega
      rw [h2, List.replicate_add]
      rfl
  have hEq : langSufNotNC a b =
      (({[b]} : Language α) * (({[a, a]} : Language α)∗)) + alphabetStar ({a} : Finset α) := by
    ext w
    rw [Language.mem_add, Language.mem_mul, kstar_singleton_eq]
    constructor
    · rintro (⟨n, rfl⟩ | hwa)
      · exact Or.inl ⟨[b], rfl, wordPow [a, a] n, ⟨n, rfl⟩, by rw [hpow2]⟩
      · exact Or.inr hwa
    · rintro (⟨x, hx, y, ⟨n, rfl⟩, rfl⟩ | hwa)
      · have hx' : x = [b] := hx; subst hx'
        exact Or.inl ⟨n, by rw [hpow2]⟩
      · exact Or.inr hwa
  have hReg : (langSufNotNC a b).IsRegular := by
    rw [hEq]
    exact Cslib.Language.IsRegular.add
      (Cslib.Language.IsRegular.mul (isRegular_singleton [b])
        (Cslib.Language.IsRegular.kstar (isRegular_singleton [a, a])))
      (isRegular_alphabetStar {a})
  rw [mem_suf_iff]
  refine ⟨U, isSuffixClosedOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, hReg⟩, fun x y hxy ↦ ?_⟩⟩
  rcases hxy with ⟨n, hEqxy⟩ | hwa
  · cases x with
    | nil => exact Or.inl ⟨n, hEqxy⟩
    | cons c cs =>
      right
      apply mem_alphabetStar.mpr
      intro d hd
      have hd_mem : d ∈ cs ++ y := List.mem_append_right cs hd
      have htail := congrArg List.tail hEqxy
      simp only [List.cons_append, List.tail_cons, List.nil_append] at htail
      rw [htail, mem_wordPow_singleton] at hd_mem
      exact Finset.mem_singleton.mpr hd_mem.2
  · exact Or.inr (append_mem_alphabetStar.mp hwa).2

theorem langSufNotNC_not_mem_nc {a b : α} (hab : a ≠ b) : langSufNotNC a b ∉ NC := by
  intro hNC
  rw [mem_nc_iff] at hNC
  rcases hNC with ⟨U, hOn⟩
  rcases isNonCountingOn_iff.mp hOn with ⟨_, k, _, hnc⟩
  have hstep : ∀ n : ℕ, k ≤ n →
      ([b] ++ wordPow [a] n ∈ langSufNotNC a b ↔
       [b] ++ wordPow [a] (n + 1) ∈ langSufNotNC a b) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : [b] ++ wordPow [a] (k + d) = [b] ++ wordPow [a] k ++ wordPow [a] d := by
      simp [wordPow_add]
    have h2 : [b] ++ wordPow [a] (k + d + 1) = [b] ++ wordPow [a] (k + 1) ++ wordPow [a] d := by
      have heq : k + d + 1 = (k + 1) + d := by omega
      rw [heq, wordPow_add, List.append_assoc]
    rw [h1, h2]
    exact hnc [b] [a] (wordPow [a] d)
  have heven : [b] ++ wordPow [a] (2 * k) ∈ langSufNotNC a b := Or.inl ⟨k, rfl⟩
  have hodd : [b] ++ wordPow [a] (2 * k + 1) ∈ langSufNotNC a b :=
    (hstep (2 * k) (by omega)).mp heven
  rcases hodd with ⟨n, hn⟩ | hwa
  · have hlen := congrArg List.length hn
    simp [wordPow_singleton] at hlen
    omega
  · have hb := mem_alphabetStar.mp hwa b (by simp)
    simp only [Finset.mem_singleton] at hb
    exact hab hb.symm

/-- `{a^{2n} | n ≥ 0} ∈ COMM \ PS`. -/
def langEvenA (a : α) : Language α :=
  {w : List α | ∃ n : ℕ, w = wordPow [a] (2 * n)}

theorem mem_langEvenA_iff {a : α} {w : List α} :
    w ∈ langEvenA a ↔ ∃ n : ℕ, w = wordPow [a] (2 * n) :=
  Iff.rfl

theorem langEvenA_mem_comm (a : α) : langEvenA a ∈ COMM := by
  classical
  have hOver : OverAlphabet ({a} : Finset α) (langEvenA a) := by
    apply overAlphabet_iff.mpr
    rintro w ⟨n, rfl⟩
    exact wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) (2 * n)
  have hEq : langEvenA a = ({[a, a]} : Language α)∗ := by
    rw [kstar_singleton_eq]
    ext w
    change (∃ n, w = wordPow [a] (2 * n)) ↔ ∃ n, w = wordPow [a, a] n
    refine exists_congr (fun n ↦ ?_)
    have hpow : wordPow [a, a] n = wordPow [a] (2 * n) := by
      induction n with
      | zero => simp [wordPow_zero]
      | succ n ih =>
        rw [wordPow_succ, ih, wordPow_singleton, wordPow_singleton]
        have h2 : 2 * (n + 1) = 2 + 2 * n := by omega
        rw [h2, List.replicate_add]; rfl
    rw [hpow]
  have hReg : (langEvenA a).IsRegular := by
    rw [hEq]
    exact Cslib.Language.IsRegular.kstar (isRegular_singleton [a, a])
  rw [mem_comm_iff]
  refine ⟨{a}, isCommutativeOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, hReg⟩,
    fun w₁ w₂ hperm ⟨n, hn⟩ ↦ ?_⟩⟩
  refine ⟨n, ?_⟩
  rw [wordPow_singleton] at hn ⊢
  subst hn
  apply List.ext_getElem
  · rw [← hperm.length_eq, List.length_replicate]
  · intro i hi _
    have hmem : w₂[i] ∈ List.replicate (2 * n) a := hperm.mem_iff.mpr (List.getElem_mem hi)
    simp [(List.mem_replicate.mp hmem).2]

theorem langEvenA_not_mem_ps (a : α) : langEvenA a ∉ PS := by
  intro hPS
  rw [mem_ps_iff] at hPS
  rcases hPS with ⟨U, hOn⟩
  rcases isPowerSeparatingOn_iff.mp hOn with ⟨_, k, _, hps⟩
  rcases hps [a] with hdisj | hsub
  · exact hdisj (2 * k) (by omega) ⟨k, rfl⟩
  · rcases hsub (2 * k + 1) (by omega) with ⟨n, hn⟩
    have hlen := congrArg List.length hn
    simp [wordPow_singleton] at hlen
    omega

/-- `(aa)^* b^* ∈ UF \ (PS ∪ CIRC)`. -/
def langUFNotPSNotCirc (a b : α) : Language α :=
  {w : List α | ∃ m n : ℕ, w = wordPow [a] (2 * m) ++ wordPow [b] n}

theorem langUFNotPSNotCirc_mem_uf (a b : α) : langUFNotPSNotCirc a b ∈ UF := by
  classical
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U (langUFNotPSNotCirc a b) := by
    apply overAlphabet_iff.mpr
    rintro w ⟨m, n, rfl⟩
    exact append_mem_alphabetStar.mpr
      ⟨wordPow_singleton_mem_alphabetStar haU (2 * m),
        wordPow_singleton_mem_alphabetStar hbU n⟩
  let a' : ↑U := ⟨a, haU⟩
  let b' : ↑U := ⟨b, hbU⟩
  let r : RegularExpression (↑U) :=
    .comp (.star (.comp (.char a') (.char a'))) (.star (.char b'))
  have hr : IsUnionFreeExpr r := by
    rw [isUnionFreeExpr_comp_iff, isUnionFreeExpr_star, isUnionFreeExpr_comp_iff,
      isUnionFreeExpr_star]
    exact ⟨⟨isUnionFreeExpr_char a', isUnionFreeExpr_char a'⟩, isUnionFreeExpr_char b'⟩
  have hpow2 : ∀ m : ℕ, wordPow [a', a'] m = wordPow [a'] (2 * m) := by
    intro m
    induction m with
    | zero => simp [wordPow_zero]
    | succ m ih =>
      rw [wordPow_succ, ih, wordPow_singleton, wordPow_singleton]
      have h2 : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [h2, List.replicate_add]; rfl
  rw [mem_uf_iff]
  refine ⟨U, isUnionFreeOn_iff.mpr ⟨hOver, r, hr, ?_⟩⟩
  ext w
  change (∃ m n, w = wordPow [a] (2 * m) ++ wordPow [b] n) ↔
    ∃ u ∈ r.matches', u.map Subtype.val = w
  have hmatches : ∀ u : List ↑U, u ∈ r.matches' ↔
      ∃ m n : ℕ, u = wordPow [a'] (2 * m) ++ wordPow [b'] n := by
    intro u
    change u ∈ (((RegularExpression.char a' * RegularExpression.char a').star) *
      (RegularExpression.char b').star).matches' ↔ _
    rw [RegularExpression.matches'_mul, Language.mem_mul, RegularExpression.matches'_star,
      RegularExpression.matches'_star, RegularExpression.matches'_mul,
      RegularExpression.matches'_char, RegularExpression.matches'_char]
    have hmul : ({[a']} : Language ↑U) * ({[a']} : Language ↑U) = {[a', a']} := by
      ext z; rw [Language.mem_mul]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = [a'] := hx
        have hy' : y = [a'] := hy
        subst hx'; subst hy'; rfl
      · intro hz
        have hz' : z = [a', a'] := hz
        subst hz'
        exact ⟨[a'], rfl, [a'], rfl, rfl⟩
    rw [hmul, kstar_singleton_eq, kstar_singleton_eq]
    constructor
    · rintro ⟨x, ⟨m, rfl⟩, y, ⟨n, rfl⟩, rfl⟩
      exact ⟨m, n, by rw [hpow2]⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨wordPow [a', a'] m, ⟨m, rfl⟩, wordPow [b'] n, ⟨n, rfl⟩, by rw [hpow2]⟩
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨wordPow [a'] (2 * m) ++ wordPow [b'] n, (hmatches _).mpr ⟨m, n, rfl⟩, ?_⟩
    simp [wordPow_singleton, a', b']
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨m, n, rfl⟩ := (hmatches u).mp hu
    exact ⟨m, n, by simp [wordPow_singleton, a', b']⟩

theorem langUFNotPSNotCirc_not_mem_ps {a b : α} (hab : a ≠ b) :
    langUFNotPSNotCirc a b ∉ PS := by
  intro hPS
  rw [mem_ps_iff] at hPS
  rcases hPS with ⟨U, hOn⟩
  rcases isPowerSeparatingOn_iff.mp hOn with ⟨_, k, _, hps⟩
  rcases hps [a] with hdisj | hsub
  · exact hdisj (2 * k) (by omega) ⟨k, 0, by simp [wordPow_zero]⟩
  · rcases hsub (2 * k + 1) (by omega) with ⟨m, n, hmn⟩
    have hn0 : n = 0 := by
      by_contra hne
      have hb : b ∈ wordPow [a] (2 * k + 1) := by
        rw [hmn]
        exact List.mem_append_right _ (mem_wordPow_singleton.mpr ⟨hne, rfl⟩)
      exact hab (mem_wordPow_singleton.mp hb).2.symm
    subst hn0
    have hlen := congrArg List.length hmn
    simp [wordPow_singleton] at hlen
    omega

theorem langUFNotPSNotCirc_not_mem_circ {a b : α} (hab : a ≠ b) :
    langUFNotPSNotCirc a b ∉ CIRC := by
  intro hC
  rw [mem_circ_iff] at hC
  rcases hC with ⟨U, hOn⟩
  have hcirc := (isCircularOn_iff.mp hOn).2
  have h1 : [a, a] ++ [b] ∈ langUFNotPSNotCirc a b :=
    ⟨1, 1, by simp⟩
  have h2 : [b] ++ [a, a] ∈ langUFNotPSNotCirc a b := hcirc [a, a] [b] h1
  rcases h2 with ⟨m, n, hmn⟩
  cases m with
  | zero =>
    have ha : a ∈ wordPow [b] n := by
      have : a ∈ [b] ++ [a, a] := by simp
      rw [hmn] at this; simpa [wordPow_zero] using this
    exact hab (mem_wordPow_singleton.mp ha).2
  | succ m' =>
    have hhead := congrArg List.head? hmn
    have h2m : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
    rw [h2m, wordPow_singleton, List.replicate_succ] at hhead
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    exact hab hhead.symm

/-- `{aabb, abba, bbaa, baab} ∈ CIRC \ COMM`. -/
def langCircNotComm (a b : α) : Language α :=
  {[a, a, b, b], [a, b, b, a], [b, b, a, a], [b, a, a, b]}

theorem langCircNotComm_mem_circ (a b : α) : langCircNotComm a b ∈ CIRC := by
  classical
  let U : Finset α := {a, b}
  have hfin : Set.Finite (langCircNotComm a b) := by
    simp only [langCircNotComm]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  have hOver : OverAlphabet U (langCircNotComm a b) := by
    apply overAlphabet_iff.mpr
    intro w hw
    apply mem_alphabetStar.mpr
    intro c hc
    rcases hw with rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
       rcases hc with rfl | rfl | rfl | rfl <;> simp [U])
  rw [mem_circ_iff]
  refine ⟨U, isCircularOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, isRegular_of_finite hfin⟩,
    fun u v huv ↦ ?_⟩⟩
  have hrot4 : ∀ (x1 x2 x3 x4 : α), u ++ v = [x1, x2, x3, x4] →
      v ++ u = [x1, x2, x3, x4] ∨ v ++ u = [x2, x3, x4, x1] ∨
      v ++ u = [x3, x4, x1, x2] ∨ v ++ u = [x4, x1, x2, x3] := by
    intro x1 x2 x3 x4 h
    cases u with
    | nil => simp only [List.nil_append] at h; rw [h]; simp
    | cons u1 us1 =>
      cases us1 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        rw [h.1, h.2]; simp
      | cons u2 us2 =>
        cases us2 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rw [h.1, h.2.1, h.2.2]; simp
        | cons u3 us3 =>
          cases us3 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; simp
          | cons u4 us4 =>
            cases us4 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
              have hv : v = [] := h.2.2.2.2
              rw [hv, h.1, h.2.1, h.2.2.1, h.2.2.2.1]; simp
            | cons _ _ =>
              have := congrArg List.length h; simp at this
  rcases huv with h | h | h | h
  · rcases hrot4 a a b b h with h' | h' | h' | h' <;> rw [h']
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases hrot4 a b b a h with h' | h' | h' | h' <;> rw [h']
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
  · rcases hrot4 b b a a h with h' | h' | h' | h' <;> rw [h']
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases hrot4 b a a b h with h' | h' | h' | h' <;> rw [h']
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem langCircNotComm_not_mem_comm {a b : α} (hab : a ≠ b) :
    langCircNotComm a b ∉ COMM := by
  intro hC
  rw [mem_comm_iff] at hC
  rcases hC with ⟨U, hOn⟩
  have hcomm := (isCommutativeOn_iff.mp hOn).2
  have hperm : [a, a, b, b].Perm [a, b, a, b] := by
    apply List.Perm.cons
    exact List.Perm.swap b a [b]
  have hbad : [a, b, a, b] ∈ langCircNotComm a b := hcomm _ _ hperm (Or.inl rfl)
  rcases hbad with h | h | h | h
  · simp only [List.cons.injEq] at h; exact hab h.2.1.symm
  · simp only [List.cons.injEq] at h; exact hab h.2.2.1
  · simp only [List.cons.injEq] at h; exact hab h.1
  · change [a, b, a, b] = [b, a, a, b] at h
    simp only [List.cons.injEq] at h; exact hab h.1

/-! ## Compact Separation Witnesses for `FIN`, `MON`, `COMB`, `SUF`, `UF`, `COMM` -/

private theorem two_singletons_not_uf {a b : α} (hab : a ≠ b) :
    ({[a], [b]} : Language α) ∉ UF := by
  intro hUF
  have hfin : Set.Finite ({[a], [b]} : Language α) :=
    Set.Finite.insert _ (Set.finite_singleton _)
  have hs := uf_finite_subsingleton hUF hfin
  have hEq : ([a] : List α) = [b] := hs (Or.inl rfl) (Or.inr rfl)
  exact hab (List.singleton_inj.mp hEq)

private theorem two_singletons_mem_fin (a b : α) : ({[a], [b]} : Language α) ∈ FIN := by
  classical
  refine mem_fin_iff.mpr ⟨{a, b}, isFiniteOn_iff.mpr ⟨overAlphabet_iff.mpr ?_,
    Set.Finite.insert _ (Set.finite_singleton _)⟩⟩
  rintro w (rfl | rfl) <;>
    exact mem_alphabetStar.mpr (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; simp)

private theorem two_singletons_mem_comm (a b : α) : ({[a], [b]} : Language α) ∈ COMM := by
  classical
  have hfin : Set.Finite ({[a], [b]} : Language α) := Set.Finite.insert _ (Set.finite_singleton _)
  have hOver : OverAlphabet ({a, b} : Finset α) ({[a], [b]} : Language α) :=
    overAlphabet_iff.mpr (by
      rintro w (rfl | rfl) <;>
        exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; subst hc; simp))
  refine mem_comm_iff.mpr ⟨{a, b}, isCommutativeOn_iff.mpr
    ⟨isRegularOn_iff.mpr ⟨hOver, isRegular_of_finite hfin⟩, fun w₁ w₂ hperm hw₁ ↦ ?_⟩⟩
  rcases hw₁ with rfl | rfl
  · exact Or.inl (List.perm_singleton.mp hperm.symm)
  · exact Or.inr (List.perm_singleton.mp hperm.symm)

private theorem suf_three_mem_suf (a b : α) : ({[], [a], [b]} : Language α) ∈ SUF := by
  classical
  have hfin : Set.Finite ({[], [a], [b]} : Language α) :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  have hOver : OverAlphabet ({a, b} : Finset α) ({[], [a], [b]} : Language α) :=
    overAlphabet_iff.mpr (by
      rintro w (rfl | rfl | rfl)
      · exact nil_mem_alphabetStar _
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; subst hc; simp)
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; subst hc; simp))
  refine mem_suf_iff.mpr ⟨{a, b}, isSuffixClosedOn_iff.mpr
    ⟨isRegularOn_iff.mpr ⟨hOver, isRegular_of_finite hfin⟩, fun x y hxy ↦ ?_⟩⟩
  rcases hxy with h | h | h
  · exact Or.inl (List.append_eq_nil_iff.mp h).2
  · cases x with
    | nil => exact Or.inr (Or.inl h)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inl (List.append_eq_nil_iff.mp h.2).2
  · cases x with
    | nil => exact Or.inr (Or.inr h)
    | cons _ _ =>
      exact Or.inl (List.append_eq_nil_iff.mp (List.cons.inj h).2).2

private theorem suf_three_not_uf {a b : α} (hab : a ≠ b) :
    ({[], [a], [b]} : Language α) ∉ UF := by
  intro hUF
  have hfin : Set.Finite ({[], [a], [b]} : Language α) :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  have hs := uf_finite_subsingleton hUF hfin
  have hEq : ([a] : List α) = [b] := hs (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact hab (List.singleton_inj.mp hEq)

private theorem comb_nonempty_not_uf [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({w : List α | ∃ u ∈ alphabetStar ({a, b} : Finset α),
      ∃ x ∈ ({a, b} : Finset α), w = u ++ [x]} : Language α) ∉ UF := by
  intro hUF
  rcases mem_uf_iff.mp hUF with ⟨U, hOn⟩
  rcases isUnionFreeOn_iff.mp hOn with ⟨_, r, hr, hEq⟩
  have haIn : [a] ∈ Language.map Subtype.val r.matches' := by
    rw [← hEq]; exact ⟨[], nil_mem_alphabetStar _, a, by simp, rfl⟩
  have hbIn : [b] ∈ Language.map Subtype.val r.matches' := by
    rw [← hEq]; exact ⟨[], nil_mem_alphabetStar _, b, by simp, rfl⟩
  rcases haIn with ⟨ua, hua, huaMap⟩
  rcases hbIn with ⟨ub, hub, hubMap⟩
  cases ua with
  | nil => simp at huaMap
  | cons a' ua' =>
    cases ua' with
    | cons _ _ => simp at huaMap
    | nil =>
      cases ub with
      | nil => simp at hubMap
      | cons b' ub' =>
        cases ub' with
        | cons _ _ => simp at hubMap
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huaMap hubMap
          have hne : a' ≠ b' :=
            fun h ↦ hab (huaMap.symm.trans ((congrArg Subtype.val h).trans hubMap))
          have hnil := uf_expr_nil_mem_of_two_singletons hr hne hua hub
          have hnilIn : ([] : List α) ∈ ({w : List α | ∃ u ∈ alphabetStar ({a, b} : Finset α),
              ∃ x ∈ ({a, b} : Finset α), w = u ++ [x]} : Language α) := by
            rw [hEq]; exact ⟨[], hnil, rfl⟩
          rcases hnilIn with ⟨u, _, x, _, h⟩
          have := congrArg List.length h; simp at this

/-! ## Theorem `th-struct-hier` (Repaired Figure 1 Hierarchy) -/

/-- **Theorem 2.7 (`th-struct-hier`, `main.tex:563-568`, repaired for `SLT_k`)**:
Complete hierarchy of the 15 subregular language families in Figure 1 over any infinite alphabet. -/
theorem theorem_subregular_hierarchy [Infinite α] :
    (FIN (α := α) ⊂ NIL) ∧
    (MON (α := α) ⊂ NIL) ∧
    (∀ k ≥ 1, MON (α := α) ⊂ SLT k) ∧
    (MON (α := α) ⊂ SUF) ∧
    (MON (α := α) ⊂ UF) ∧
    (MON (α := α) ⊂ COMM) ∧
    (NIL (α := α) ⊂ DEF) ∧
    (COMB (α := α) ⊂ DEF) ∧
    (∀ k ≥ 1, COMB (α := α) ⊂ SLT k) ∧
    (DEF (α := α) ⊂ ORD) ∧
    (DEF (α := α) ⊂ SLTAll) ∧
    (SLT (α := α) 1 ⊂ ORD) ∧
    (∀ k ≥ 1, ∀ k' ≥ k + 2, SLT (α := α) k ⊂ SLT k') ∧
    (∀ k ≥ 1, SLT (α := α) k ⊂ SLTAll) ∧
    (SLTAll (α := α) ⊂ NC) ∧
    (ORD (α := α) ⊂ NC) ∧
    (NC (α := α) ⊂ PS) ∧
    (SUF (α := α) ⊂ PS) ∧
    (PS (α := α) ⊂ REG) ∧
    (COMM (α := α) ⊂ CIRC) ∧
    (CIRC (α := α) ⊂ REG) ∧
    (UF (α := α) ⊂ REG) ∧
    (∀ k ≥ 1, Incomparable (SLT (α := α) k) (SLT (k + 1))) ∧
    (¬ (MON (α := α) ⊆ FIN) ∧ ¬ (MON (α := α) ⊆ COMB)) ∧
    (¬ (FIN (α := α) ⊆ MON) ∧ ¬ (FIN (α := α) ⊆ COMB) ∧ ¬ (FIN (α := α) ⊆ SUF) ∧
      ¬ (FIN (α := α) ⊆ CIRC) ∧ ¬ (FIN (α := α) ⊆ UF) ∧ ∀ k ≥ 1, ¬ (FIN (α := α) ⊆ SLT k)) ∧
    (¬ (COMB (α := α) ⊆ NIL) ∧ ¬ (COMB (α := α) ⊆ SUF) ∧ ¬ (COMB (α := α) ⊆ CIRC) ∧
      ¬ (COMB (α := α) ⊆ UF)) ∧
    (∀ k ≥ 1, ¬ (SLT (α := α) k ⊆ DEF)) ∧
    (∀ k ≥ 2, ¬ (SLT (α := α) k ⊆ ORD)) ∧
    (¬ (ORD (α := α) ⊆ SLTAll)) ∧
    (¬ (SUF (α := α) ⊆ NC) ∧ ¬ (SUF (α := α) ⊆ CIRC) ∧ ¬ (SUF (α := α) ⊆ UF)) ∧
    (¬ (UF (α := α) ⊆ PS) ∧ ¬ (UF (α := α) ⊆ CIRC)) ∧
    (¬ (COMM (α := α) ⊆ PS) ∧ ¬ (COMM (α := α) ⊆ UF)) ∧
    (¬ (CIRC (α := α) ⊆ COMM)) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_distinct_three (α := α)
  have hMonNotFin : ¬ (MON (α := α) ⊆ FIN) := by
    intro hsub
    have hmem : alphabetStar ({a} : Finset α) ∈ FIN :=
      hsub (mem_mon_iff.mpr ⟨{a}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty a, rfl⟩⟩)
    rw [mem_fin_iff] at hmem
    rcases hmem with ⟨_, hFinOn⟩
    have hfin := (isFiniteOn_iff.mp hFinOn).2
    have hinj : Function.Injective (fun n : ℕ ↦ wordPow [a] n) := by
      intro m n hEq
      have hlen := congrArg List.length hEq
      simp only [wordPow_singleton, List.length_replicate] at hlen
      exact hlen
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (by rintro _ ⟨n, rfl⟩; exact wordPow_singleton_mem_alphabetStar (by simp) n))
  have hMonNotComb : ¬ (MON (α := α) ⊆ COMB) := by
    intro hsub
    have hmem : alphabetStar ({a} : Finset α) ∈ COMB :=
      hsub (mem_mon_iff.mpr ⟨{a}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty a, rfl⟩⟩)
    rw [mem_comb_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    rcases isCombinationalOn_iff.mp hOn with ⟨X, _, hEq⟩
    have hnil : ([] : List α) ∈ alphabetStar ({a} : Finset α) := nil_mem_alphabetStar _
    rw [hEq] at hnil
    rcases hnil with ⟨u, _, x, _, h⟩
    have := congrArg List.length h; simp at this
  have hPairFin : ({[a, b]} : Language α) ∈ FIN := by
    refine mem_fin_iff.mpr ⟨{a, b}, isFiniteOn_iff.mpr ⟨overAlphabet_iff.mpr ?_,
      Set.finite_singleton _⟩⟩
    rintro w rfl
    exact mem_alphabetStar.mpr (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp)
  have hFinNotMon : ¬ (FIN (α := α) ⊆ MON) := by
    intro hsub
    have hmem := hsub hPairFin
    rw [mem_mon_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    rcases isMonoidalOn_iff.mp hOn with ⟨_, hEq⟩
    have hnil : [] ∈ ({[a, b]} : Language α) := hEq ▸ nil_mem_alphabetStar U
    simp at hnil
  have hFinNotComb : ¬ (FIN (α := α) ⊆ COMB) := by
    intro hsub
    have hmem := hsub (mem_fin_iff.mpr ⟨∅, isFiniteOn_iff.mpr ⟨overAlphabet_iff.mpr
      (by rintro w rfl; exact nil_mem_alphabetStar _),
      Set.finite_singleton _⟩⟩ : ({[]} : Language α) ∈ FIN)
    rw [mem_comb_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    rcases isCombinationalOn_iff.mp hOn with ⟨X, _, hEq⟩
    have hnil : ([] : List α) ∈ ({[]} : Language α) := rfl
    rw [hEq] at hnil
    rcases hnil with ⟨u, _, x, _, h⟩
    have := congrArg List.length h; simp at this
  have hFinNotSuf : ¬ (FIN (α := α) ⊆ SUF) := by
    intro hsub
    have hmem := hsub hPairFin
    rw [mem_suf_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    have hnil : [] ∈ ({[a, b]} : Language α) := (isSuffixClosedOn_iff.mp hOn).2 [a, b] [] rfl
    simp at hnil
  have hFinNotCirc : ¬ (FIN (α := α) ⊆ CIRC) := by
    intro hsub
    have hmem := hsub hPairFin
    rw [mem_circ_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    have hba : [b, a] = [a, b] := (isCircularOn_iff.mp hOn).2 [a] [b] rfl
    simp only [List.cons.injEq] at hba
    exact hab hba.1.symm
  have hFinNotUf : ¬ (FIN (α := α) ⊆ UF) := fun hsub ↦
    two_singletons_not_uf hab (hsub (two_singletons_mem_fin a b))
  have hFinNotSlt : ∀ k ≥ 1, ¬ (FIN (α := α) ⊆ SLT k) := fun k _ hsub ↦
    singleton_pow_succ_not_mem_slt a k (hsub (singleton_pow_succ_mem_fin a k))
  let Lcomb : Language α :=
    {w : List α | ∃ u ∈ alphabetStar ({a, b} : Finset α), ∃ x ∈ ({a} : Finset α), w = u ++ [x]}
  have hLcomb : Lcomb ∈ COMB :=
    mem_comb_iff.mpr ⟨{a, b}, isCombinationalOn_iff.mpr ⟨{a}, by simp, rfl⟩⟩
  have hCombNotNil : ¬ (COMB (α := α) ⊆ NIL) := by
    intro hsub
    have hmem := hsub hLcomb
    rw [mem_nil_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    rcases isNilpotentOn_iff.mp hOn with ⟨hOver, hfin | hcofin⟩
    · have hinj : Function.Injective (fun n : ℕ ↦ wordPow [a] (n + 1)) := by
        intro m n hEq; have := congrArg List.length hEq; simp [wordPow_singleton] at this; omega
      exact Set.infinite_range_of_injective hinj (hfin.subset (by
        rintro _ ⟨n, rfl⟩
        exact ⟨wordPow [a] n, wordPow_singleton_mem_alphabetStar (by simp) n, a, by simp,
          by dsimp only; rw [wordPow_succ_right]⟩))
    · have hbU : b ∈ U := by
        have hba : [b, a] ∈ Lcomb :=
          ⟨[b], mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; subst hc; simp), a, by simp, rfl⟩
        exact mem_alphabetStar.mp (overAlphabet_iff.mp hOver [b, a] hba) b (by simp)
      have hinj : Function.Injective (fun n : ℕ ↦ wordPow [b] (n + 1)) := by
        intro m n hEq; have := congrArg List.length hEq; simp [wordPow_singleton] at this; omega
      exact Set.infinite_range_of_injective hinj (hcofin.subset (by
        rintro _ ⟨n, rfl⟩
        refine ⟨wordPow_singleton_mem_alphabetStar hbU (n + 1), ?_⟩
        rintro ⟨u, _, x, hx, hEq⟩
        simp only [Finset.mem_singleton] at hx
        dsimp only at hEq
        rw [hx] at hEq
        have ha : a ∈ wordPow [b] (n + 1) := by rw [hEq]; simp
        exact hab (mem_wordPow_singleton.mp ha).2))
  have hCombNotSuf : ¬ (COMB (α := α) ⊆ SUF) := by
    intro hsub
    have hmem := hsub hLcomb
    rw [mem_suf_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    have haIn : [a] ∈ Lcomb := ⟨[], nil_mem_alphabetStar _, a, by simp, rfl⟩
    have hnil : [] ∈ Lcomb := (isSuffixClosedOn_iff.mp hOn).2 [a] [] haIn
    rcases hnil with ⟨u, _, x, _, h⟩
    have := congrArg List.length h; simp at this
  have hCombNotCirc : ¬ (COMB (α := α) ⊆ CIRC) := by
    intro hsub
    have hmem := hsub hLcomb
    rw [mem_circ_iff] at hmem
    rcases hmem with ⟨U, hOn⟩
    have hba : [b, a] ∈ Lcomb :=
      ⟨[b], mem_alphabetStar.mpr (fun c hc ↦ by
        simp only [List.mem_singleton] at hc; subst hc; simp), a, by simp, rfl⟩
    have habIn : [a, b] ∈ Lcomb := (isCircularOn_iff.mp hOn).2 [b] [a] hba
    rcases habIn with ⟨u, _, x, hx, hEq⟩
    simp only [Finset.mem_singleton] at hx
    rw [hx] at hEq
    have hlast := congrArg List.getLast? hEq
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton] at hlast
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    exact hab hlast.symm
  have hCombNotUf : ¬ (COMB (α := α) ⊆ UF) := fun hsub ↦
    comb_nonempty_not_uf hab (hsub (mem_comb_iff.mpr
      ⟨{a, b}, isCombinationalOn_iff.mpr ⟨{a, b}, Finset.Subset.refl _, rfl⟩⟩))
  have hSltNotDef : ∀ k ≥ 1, ¬ (SLT (α := α) k ⊆ DEF) := fun k hk hsub ↦
    langPrefPow_not_mem_def hab hk (hsub (langPrefPow_mem_slt a b hk))
  have hSltNotOrd : ∀ k ≥ 2, ¬ (SLT (α := α) k ⊆ ORD) := fun k hk hsub ↦
    langThreeUnary_not_mem_ord hab hac hbc (hsub (langThreeUnary_mem_slt hk))
  have hOrdNotSlt : ¬ (ORD (α := α) ⊆ SLTAll) := fun hsub ↦
    langOneB_not_mem_sltAll hab (hsub (langOneB_mem_ord hab))
  have hSufNotNc : ¬ (SUF (α := α) ⊆ NC) := fun hsub ↦
    langSufNotNC_not_mem_nc hab (hsub (langSufNotNC_mem_suf a b))
  have hSufNotCirc : ¬ (SUF (α := α) ⊆ CIRC) := by
    intro hsub
    let Lsuf : Language α := {[], [b], [a, b]}
    have hfin : Set.Finite Lsuf :=
      Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
    have hOver : OverAlphabet ({a, b} : Finset α) Lsuf := overAlphabet_iff.mpr (by
      rintro w (rfl | rfl | rfl)
      · exact nil_mem_alphabetStar _
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; subst hc; simp)
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp))
    have hIn : Lsuf ∈ SUF := mem_suf_iff.mpr ⟨{a, b}, isSuffixClosedOn_iff.mpr
      ⟨isRegularOn_iff.mpr ⟨hOver, isRegular_of_finite hfin⟩, fun x y hxy ↦ by
        rcases hxy with h | h | h
        · exact Or.inl (List.append_eq_nil_iff.mp h).2
        · cases x with
          | nil => exact Or.inr (Or.inl h)
          | cons _ _ =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact Or.inl (List.append_eq_nil_iff.mp h.2).2
        · cases x with
          | nil => exact Or.inr (Or.inr h)
          | cons _ xs =>
            cases xs with
            | nil =>
              exact Or.inr (Or.inl (List.cons.inj h).2)
            | cons _ _ =>
              exact Or.inl (List.append_eq_nil_iff.mp (List.cons.inj (List.cons.inj h).2).2).2⟩⟩
    have hC := hsub hIn
    rw [mem_circ_iff] at hC
    rcases hC with ⟨_, hOn⟩
    have hba : [b, a] ∈ Lsuf := (isCircularOn_iff.mp hOn).2 [a] [b] (Or.inr (Or.inr rfl))
    rcases hba with h | h | h
    · exact List.cons_ne_nil _ _ h
    · exact List.cons_ne_nil _ _ (List.cons.inj h).2
    · change [b, a] = [a, b] at h
      exact hab (List.cons.inj h).1.symm
  have hSufNotUf : ¬ (SUF (α := α) ⊆ UF) := fun hsub ↦
    suf_three_not_uf hab (hsub (suf_three_mem_suf a b))
  have hUfNotPs : ¬ (UF (α := α) ⊆ PS) := fun hsub ↦
    langUFNotPSNotCirc_not_mem_ps hab (hsub (langUFNotPSNotCirc_mem_uf a b))
  have hUfNotCirc : ¬ (UF (α := α) ⊆ CIRC) := fun hsub ↦
    langUFNotPSNotCirc_not_mem_circ hab (hsub (langUFNotPSNotCirc_mem_uf a b))
  have hCommNotPs : ¬ (COMM (α := α) ⊆ PS) := fun hsub ↦
    langEvenA_not_mem_ps a (hsub (langEvenA_mem_comm a))
  have hCommNotUf : ¬ (COMM (α := α) ⊆ UF) := fun hsub ↦
    two_singletons_not_uf hab (hsub (two_singletons_mem_comm a b))
  have hCircNotComm : ¬ (CIRC (α := α) ⊆ COMM) := fun hsub ↦
    langCircNotComm_not_mem_comm hab (hsub (langCircNotComm_mem_circ a b))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ssubset_iff_subset_ne.mpr ⟨fin_subset_nil, fun h ↦ hMonNotFin (h ▸ mon_subset_nil)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨mon_subset_nil, fun h ↦ hFinNotMon (h ▸ fin_subset_nil)⟩
  · exact fun k hk ↦ mon_ssubset_slt hk
  · exact ssubset_iff_subset_ne.mpr ⟨mon_subset_suf, fun h ↦
      hSufNotNc (h ▸ mon_subset_nil.trans
        (nil_subset_def.trans (def_subset_ord.trans ord_subset_nc)))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨mon_subset_uf, fun h ↦
      hUfNotPs (h ▸ mon_subset_suf.trans suf_subset_ps)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨mon_subset_comm, fun h ↦
      hCommNotPs (h ▸ mon_subset_suf.trans suf_subset_ps)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨nil_subset_def, fun h ↦ hCombNotNil (h ▸ comb_subset_def)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨comb_subset_def, fun h ↦
      hFinNotComb (h ▸ fin_subset_nil.trans nil_subset_def)⟩
  · exact fun k hk ↦ comb_ssubset_slt hk
  · exact ssubset_iff_subset_ne.mpr ⟨def_subset_ord, fun h ↦
      hSltNotDef 1 (le_refl 1) (h ▸ slt1_subset_ord)⟩
  · exact lemma_def_slt
  · exact lemma_ord.1
  · exact fun k hk k' hkk' ↦ slt_ssubset_of_add_two_le hk hkk'
  · exact fun k hk ↦ slt_ssubset_sltAll hk
  · exact ssubset_iff_subset_ne.mpr ⟨sltAll_subset_nc, fun h ↦ hOrdNotSlt (h ▸ ord_subset_nc)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ord_subset_nc, fun h ↦
      hSltNotOrd 2 (le_refl 2) (h ▸ slt_subset_nc)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨nc_subset_ps, fun h ↦ hSufNotNc (h ▸ suf_subset_ps)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨suf_subset_ps, fun h ↦
      hFinNotSuf (h ▸ fin_subset_nil.trans (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans nc_subset_ps))))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ps_subset_reg, fun h ↦
      hCommNotPs (h ▸ comm_subset_circ.trans circ_subset_reg)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨comm_subset_circ, fun h ↦ hCircNotComm h.symm.subset⟩
  · exact ssubset_iff_subset_ne.mpr ⟨circ_subset_reg, fun h ↦
      hFinNotCirc (h ▸ fin_subset_nil.trans (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans (nc_subset_ps.trans ps_subset_reg)))))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨uf_subset_reg, fun h ↦
      hFinNotUf (h ▸ fin_subset_nil.trans (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans (nc_subset_ps.trans ps_subset_reg)))))⟩
  · exact fun k hk ↦ slt_incomparable_succ hk
  · exact ⟨hMonNotFin, hMonNotComb⟩
  · exact ⟨hFinNotMon, hFinNotComb, hFinNotSuf, hFinNotCirc, hFinNotUf, hFinNotSlt⟩
  · exact ⟨hCombNotNil, hCombNotSuf, hCombNotCirc, hCombNotUf⟩
  · exact hSltNotDef
  · exact hSltNotOrd
  · exact hOrdNotSlt
  · exact ⟨hSufNotNc, hSufNotCirc, hSufNotUf⟩
  · exact ⟨hUfNotPs, hUfNotCirc⟩
  · exact ⟨hCommNotPs, hCommNotUf⟩
  · exact hCircNotComm

end Papers.arxiv_2208_14725
