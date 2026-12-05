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
# Internal Contextual Grammars: Lemma 4.3 (`l-ic-34`)

This module formalizes Lemma 4.3 (`l-ic-34`, `main.tex:946-971`) of Dassow and Truthe
(`arXiv:2208.14725`): `{a^n b^m c^n d^m | m, n ≥ 1} ∈ IC (SLT 1) \ IC DEF`.
-/

public section

namespace Papers.arxiv_2208_14725

variable {α : Type*}

/-! ## Helper: Extracting Letter Order Contradictions from Splittings -/

private theorem mem_append_order_lt {x y : α} {w : List α} {p q : List α}
    (hpq : w = p ++ q) (hx : x ∈ p) (hy : y ∈ q) :
    ∃ i j : ℕ, ∃ (hi : i < w.length) (hj : j < w.length), i < j ∧ w[i] = x ∧ w[j] = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  refine ⟨i, p.length + j, by rw [hpq, List.length_append]; omega,
    by rw [hpq, List.length_append]; omega, by omega, ?_, ?_⟩
  · subst hpq; exact List.getElem_append_left hi
  · subst hpq; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp


/-! ## Lemma 4.3 (`l-ic-34`, `main.tex:946-971`) -/

/-- Witness language `L = {a^n b^m c^n d^m | m ≥ 1, n ≥ 1}` from Lemma `l-ic-34`. -/
def langIC34 (a b c d : α) : Language α :=
  {w : List α | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
    w = wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m}

theorem mem_langIC34_iff {a b c d : α} {w : List α} :
    w ∈ langIC34 a b c d ↔ ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
      w = wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m :=
  Iff.rfl

/-- **Lemma 4.3 (`l-ic-34`, `main.tex:946-971`)**:
`L = {a^n b^m c^n d^m | m ≥ 1, n ≥ 1} ∈ IC (SLT 1) \ IC DEF`. -/
theorem lemma_ic_34 {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    langIC34 a b c d ∈ IC (SLT 1) ∧ langIC34 a b c d ∉ IC DEF := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  -- Helper characterizing `sltLanguage 1 {[x]} {[y]} {[z]} ∅` when `x ≠ z`
  have hslt_triple : ∀ (x y z : α), x ≠ z →
      ∀ w : List α,
        w ∈ sltLanguage 1 ({[x]} : Finset (List α)) ({[y]} : Finset (List α))
          ({[z]} : Finset (List α)) (∅ : Finset (List α)) ↔
        ∃ r : ℕ, w = [x] ++ wordPow [y] r ++ [z] := by
    intro x y z hxz w
    constructor
    · intro hw
      by_cases hlen : w.length < 1
      · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
      · have hge : 1 ≤ w.length := Nat.le_of_not_lt hlen
        rw [mem_sltLanguage_of_ge hge] at hw
        have hB : w.take 1 = [x] := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.1)
        have hE : w.drop (w.length - 1) = [z] := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.2.2)
        have hw0 : w[0]'(by omega) = x := by
          have h0 := congrArg (fun l ↦ l[0]?) hB
          simp only [List.getElem?_take_of_lt (by omega : 0 < 1),
            List.getElem?_eq_getElem (by omega : 0 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hwL : w[w.length - 1]'(by omega) = z := by
          have h0 := congrArg (fun l ↦ l[0]?) hE
          simp only [List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
        have hge2 : 2 ≤ w.length := by
          by_contra hlt2
          have h1 : w.length = 1 := by omega
          have h0Eq : w[0]'(by omega) = w[w.length - 1]'(by omega) := by congr 1; omega
          exact hxz (hw0.symm.trans (h0Eq.trans hwL))
        refine ⟨w.length - 2, ?_⟩
        apply List.ext_getElem
        · simp [wordPow_singleton]; omega
        · intro i hi _
          by_cases hi0 : i = 0
          · subst hi0; simpa using hw0
          · by_cases hiLast : i = w.length - 1
            · rw [show w[i]'hi = w[w.length - 1]'(by omega) by congr 1, hwL]
              simp only [wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            · have hI : (w.drop i).take 1 = [y] :=
                Finset.mem_singleton.mp (Finset.mem_coe.mp (hw.2.1 i (by omega) (by omega)))
              have h0 := congrArg (fun l ↦ l[0]?) hI
              simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
                Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
                Option.some.injEq] at h0
              rw [h0]
              simp only [wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
    · rintro ⟨r, rfl⟩
      rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      refine ⟨by simp, fun j hj1 hj2 ↦ ?_, ?_⟩
      · have hlen : ([x] ++ wordPow [y] r ++ [z]).length = r + 2 := by
          simp [wordPow_singleton]
        have hjlt : j < r + 1 := by omega
        apply List.ext_getElem
        · simp; omega
        · intro i hi _
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton,
            wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
      · have hidx : ([x] ++ wordPow [y] r ++ [z]).length - 1 = ([x] ++ wordPow [y] r).length := by
          simp [wordPow_singleton]
        rw [hidx, List.drop_left]
  constructor
  · -- Part 1: `langIC34 a b c d ∈ IC (SLT 1)`
    let Sac : Language α :=
      sltLanguage 1 ({[a]} : Finset (List α)) ({[b]} : Finset (List α))
        ({[c]} : Finset (List α)) (∅ : Finset (List α))
    let Sbd : Language α :=
      sltLanguage 1 ({[b]} : Finset (List α)) ({[c]} : Finset (List α))
        ({[d]} : Finset (List α)) (∅ : Finset (List α))
    have hpowV : ∀ {x : α}, x ∈ V → ∀ k : ℕ, wordPow [x] k ∈ alphabetStar V := fun hx k ↦
      mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ hx)
    have hSacOver : OverAlphabet V Sac := overAlphabet_iff.mpr (fun w hw ↦ by
      obtain ⟨r, rfl⟩ := (hslt_triple a b c hac w).mp hw
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun x hx ↦ by simp only [List.mem_singleton] at hx; exact hx ▸ haV),
          hpowV hbV r⟩,
        mem_alphabetStar.mpr (fun x hx ↦ by simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩)
    have hSbdOver : OverAlphabet V Sbd := overAlphabet_iff.mpr (fun w hw ↦ by
      obtain ⟨r, rfl⟩ := (hslt_triple b c d hbd w).mp hw
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun x hx ↦ by simp only [List.mem_singleton] at hx; exact hx ▸ hbV),
          hpowV hcV r⟩,
        mem_alphabetStar.mpr (fun x hx ↦ by simp only [List.mem_singleton] at hx; exact hx ▸ hdV)⟩)
    let p1 : SelectionPair α := ⟨Sac, [([a], [c])]⟩
    let p2 : SelectionPair α := ⟨Sbd, [([b], [d])]⟩
    let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b, c, d]]⟩
    have hValid : ValidGrammar (SLT 1) G := by
      rw [validGrammar_iff]
      refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
      · simp only [G, List.mem_singleton] at hw; subst hw
        exact mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h | h
          · exact h ▸ haV
          · exact h ▸ hbV
          · exact h ▸ hcV
          · exact h ▸ hdV)
      · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        have hsingV : ∀ {x : α}, x ∈ V → [x] ∈ alphabetStar V := fun hx ↦
          mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hx)
        rcases hq with rfl | rfl
        · refine ⟨hSacOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨le_refl 1, hSacOver,
            {[a]}, {[b]}, {[c]}, ∅,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV haV, rfl⟩,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV hbV, rfl⟩,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV hcV, rfl⟩,
            by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨hsingV haV, hsingV hcV⟩
        · refine ⟨hSbdOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨le_refl 1, hSbdOver,
            {[b]}, {[c]}, {[d]}, ∅,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV hbV, rfl⟩,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV hcV, rfl⟩,
            fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact ⟨hsingV hdV, rfl⟩,
            by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
          simp only [p2, List.mem_singleton] at hctx; subst hctx
          exact ⟨hsingV hbV, hsingV hdV⟩
    refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply intLanguage_induction
      · intro x hx
        simp only [G, List.mem_singleton] at hx; subst hx
        exact ⟨1, 1, le_refl 1, le_refl 1, by simp⟩
      · intro x y _ hxL hstep
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        rcases hxL with ⟨n, m, hn, hm, hnmEq⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          obtain ⟨r, rfl⟩ := (hslt_triple a b c hac x2).mp hx2S
          -- `x1.length = n - 1` and `r = m` (since `[a] ++ b^r ++ [c]` sits across `a|b^m|c`)
          have hlen1 : x1.length = n - 1 := by
            have h0 := congrArg (fun l ↦ l[x1.length]?) (hnmEq.symm.trans hxEq)
            have hR0 : (x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3)[x1.length]? = some a := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
            rw [hR0] at h0
            have hlt_n : x1.length < n := by
              by_contra hge
              have hge' : n ≤ x1.length := Nat.le_of_not_lt hge
              by_cases h1 : x1.length < n + m
              · simp only [wordPow_singleton] at h0
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega),
                  List.length_replicate, List.getElem?_replicate] at h0
                simp only [show x1.length - n < m by omega, ↓reduceIte, Option.some.injEq] at h0
                exact hab h0.symm
              · by_cases h2 : x1.length < n + m + n
                · simp only [wordPow_singleton] at h0
                  rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega), List.length_append,
                    List.length_replicate, List.length_replicate, List.getElem?_replicate] at h0
                  simp only [show x1.length - (n + m) < n by omega, ↓reduceIte,
                    Option.some.injEq] at h0
                  exact hac h0.symm
                · simp only [wordPow_singleton] at h0
                  rw [List.getElem?_append_right (by simp; omega), List.length_append,
                    List.length_append, List.length_replicate, List.length_replicate,
                    List.length_replicate, List.getElem?_replicate] at h0
                  by_cases h3 : x1.length - (n + m + n) < m
                  · simp only [h3, ↓reduceIte, Option.some.injEq] at h0
                    exact had h0.symm
                  · simp only [h3, ↓reduceIte] at h0
                    exact absurd h0 (by simp)
            by_contra hne
            have hlt1 : x1.length + 1 < n := by omega
            have h1 := congrArg (fun l ↦ l[x1.length + 1]?) (hnmEq.symm.trans hxEq)
            let w0 := wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m
            have hL1 : w0[x1.length + 1]? = some a := by
              simp only [w0, wordPow_singleton]
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
              simp [hlt1]
            rw [hL1, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
              show x1.length + 1 - x1.length = 1 by omega] at h1
            cases r with
            | zero =>
              simp only [wordPow_zero, List.nil_append, List.cons_append, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at h1
              exact hac h1
            | succ r' =>
              rw [wordPow_succ] at h1
              simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at h1
              exact hab h1
          have hrm : r = m := by
            have hc := congrArg (fun l ↦ l[n + r]?) (hnmEq.symm.trans hxEq)
            have hRc : (x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3)[n + r]? = some c := by
              have hlenL : (x1 ++ [a] ++ wordPow [b] r).length = n + r := by
                simp only [List.length_append, List.length_singleton, wordPow_singleton,
                  List.length_replicate]; omega
              have hrew : x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3 =
                  (x1 ++ [a] ++ wordPow [b] r) ++ ([c] ++ x3) := by simp [List.append_assoc]
              rw [hrew, List.getElem?_append_right (by rw [hlenL]), hlenL, Nat.sub_self]; rfl
            rw [hRc] at hc
            by_contra hne
            rcases Nat.lt_or_gt.mp hne with hlt | hgt
            · simp only [wordPow_singleton] at hc
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp),
                List.length_replicate, List.getElem?_replicate] at hc
              simp only [show n + r - n < m by omega, ↓reduceIte, Option.some.injEq] at hc
              exact hbc hc
            · have hb := congrArg (fun l ↦ l[n + m]?) (hnmEq.symm.trans hxEq)
              let w0 := wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m
              have hLb : w0[n + m]? = some c := by
                simp only [w0, wordPow_singleton]
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp), List.length_append,
                  List.length_replicate, List.length_replicate, Nat.sub_self,
                  List.getElem?_replicate]
                simp [show 0 < n by omega]
              have hRb : (x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3)[n + m]? = some b := by
                have hlenA : (x1 ++ [a]).length = n := by
                  simp only [List.length_append, List.length_singleton]; omega
                have hrew : x1 ++ ([a] ++ wordPow [b] r ++ [c]) ++ x3 =
                    (x1 ++ [a]) ++ (wordPow [b] r ++ ([c] ++ x3)) := by simp [List.append_assoc]
                rw [hrew, List.getElem?_append_right (by rw [hlenA]; omega), hlenA,
                  Nat.add_sub_cancel_left,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  wordPow_singleton, List.getElem?_replicate]
                simp [hgt]
              rw [hLb, hRb, Option.some.injEq] at hb
              exact hbc hb.symm
          subst r
          have hx1_eq : x1 = wordPow [a] (n - 1) := by
            have h1 := congrArg (List.take (n - 1)) (hxEq.symm.trans hnmEq)
            rw [List.append_assoc x1, List.take_append_of_le_length (by omega),
              show n - 1 = x1.length by omega, List.take_length] at h1
            have hL1 : (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).take
                x1.length = wordPow [a] (n - 1) := by
              rw [List.append_assoc (wordPow [a] n), List.append_assoc (wordPow [a] n),
                List.take_append_of_le_length (by
                  simp only [wordPow_singleton, List.length_replicate]; omega),
                wordPow_singleton, List.take_replicate, min_eq_left (by omega), hlen1,
                wordPow_singleton]
            exact h1.trans hL1
          have hx3_eq : x3 = wordPow [c] (n - 1) ++ wordPow [d] m := by
            have h1 := congrArg (List.drop (n + m + 1)) (hnmEq.symm.trans hxEq)
            have hL : (x1 ++ ([a] ++ wordPow [b] m ++ [c])).length = n + m + 1 := by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate]; omega
            rw [← hL, List.drop_left] at h1
            rw [← h1]
            apply List.ext_getElem
            · simp [wordPow_singleton]; omega
            · intro i hi1 hi2
              simp only [List.getElem_drop, wordPow_singleton]
              by_cases hic : i < n - 1
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega),
                  List.getElem_append_left (by simp; omega)]
                simp
              · rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
          refine ⟨n + 1, m, by omega, hm, ?_⟩
          rw [hx1_eq, hx3_eq]
          have ha : wordPow [a] (n - 1) ++ [a] ++ [a] = wordPow [a] (n + 1) := by
            rw [wordPow_singleton, wordPow_singleton, ← List.replicate_one,
              ← List.replicate_add, ← List.replicate_add]
            congr 1; omega
          have hc : [c] ++ [c] ++ wordPow [c] (n - 1) = wordPow [c] (n + 1) := by
            rw [wordPow_singleton, wordPow_singleton, ← List.replicate_one,
              ← List.replicate_add, ← List.replicate_add]
            congr 1; omega
          calc wordPow [a] (n - 1) ++ [a] ++ ([a] ++ wordPow [b] m ++ [c]) ++ [c] ++
                (wordPow [c] (n - 1) ++ wordPow [d] m)
              = (wordPow [a] (n - 1) ++ [a] ++ [a]) ++ wordPow [b] m ++
                  ([c] ++ [c] ++ wordPow [c] (n - 1)) ++ wordPow [d] m := by
                simp [List.append_assoc]
            _ = wordPow [a] (n + 1) ++ wordPow [b] m ++ wordPow [c] (n + 1) ++ wordPow [d] m := by
                rw [ha, hc]
        · -- Rule `p2`: `([b] ++ c^r ++ [d], ([b], [d]))`
          simp only [p2, List.mem_singleton] at hctx; subst hctx
          obtain ⟨r, rfl⟩ := (hslt_triple b c d hbd x2).mp hx2S
          have hlen1 : x1.length = n + m - 1 := by
            have h0 := congrArg (fun l ↦ l[x1.length]?) (hnmEq.symm.trans hxEq)
            have hR0 : (x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3)[x1.length]? = some b := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
            rw [hR0] at h0
            have hge_n : n ≤ x1.length := by
              by_contra hlt
              simp only [wordPow_singleton] at h0
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h0
              simp only [Nat.lt_of_not_ge hlt, ↓reduceIte, Option.some.injEq] at h0
              exact hab h0
            have hlt_nm : x1.length < n + m := by
              by_contra hge
              have hge' : n + m ≤ x1.length := Nat.le_of_not_lt hge
              by_cases h2 : x1.length < n + m + n
              · simp only [wordPow_singleton] at h0
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega), List.length_append,
                  List.length_replicate, List.length_replicate, List.getElem?_replicate] at h0
                simp only [show x1.length - (n + m) < n by omega, ↓reduceIte,
                  Option.some.injEq] at h0
                exact hbc h0.symm
              · simp only [wordPow_singleton] at h0
                rw [List.getElem?_append_right (by simp; omega), List.length_append,
                  List.length_append, List.length_replicate, List.length_replicate,
                  List.length_replicate, List.getElem?_replicate] at h0
                by_cases h3 : x1.length - (n + m + n) < m
                · simp only [h3, ↓reduceIte, Option.some.injEq] at h0
                  exact hbd h0.symm
                · simp only [h3, ↓reduceIte] at h0
                  exact absurd h0 (by simp)
            by_contra hne
            have hlt1 : x1.length + 1 < n + m := by omega
            have h1 := congrArg (fun l ↦ l[x1.length + 1]?) (hnmEq.symm.trans hxEq)
            let w0 := wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m
            have hL1 : w0[x1.length + 1]? = some b := by
              simp only [w0, wordPow_singleton]
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega), List.length_replicate,
                List.getElem?_replicate]
              simp [show x1.length + 1 - n < m by omega]
            rw [hL1, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
              show x1.length + 1 - x1.length = 1 by omega] at h1
            cases r with
            | zero =>
              simp only [wordPow_zero, List.nil_append, List.cons_append, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at h1
              exact hbd h1
            | succ r' =>
              rw [wordPow_succ] at h1
              simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at h1
              exact hbc h1
          have hrn : r = n := by
            have hd := congrArg (fun l ↦ l[n + m + r]?) (hnmEq.symm.trans hxEq)
            have hRd : (x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3)[n + m + r]? = some d := by
              have hlenL : (x1 ++ [b] ++ wordPow [c] r).length = n + m + r := by
                simp only [List.length_append, List.length_singleton, wordPow_singleton,
                  List.length_replicate]; omega
              have hrew : x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3 =
                  (x1 ++ [b] ++ wordPow [c] r) ++ ([d] ++ x3) := by simp [List.append_assoc]
              rw [hrew, List.getElem?_append_right (by rw [hlenL]), hlenL, Nat.sub_self]; rfl
            rw [hRd] at hd
            by_contra hne
            rcases Nat.lt_or_gt.mp hne with hlt | hgt
            · simp only [wordPow_singleton] at hd
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp), List.length_append,
                List.length_replicate, List.length_replicate, List.getElem?_replicate] at hd
              simp only [show n + m + r - (n + m) < n by omega, ↓reduceIte,
                Option.some.injEq] at hd
              exact hcd hd
            · have hc := congrArg (fun l ↦ l[n + m + n]?) (hnmEq.symm.trans hxEq)
              let w0 := wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m
              have hLc : w0[n + m + n]? = some d := by
                simp only [w0, wordPow_singleton]
                rw [List.getElem?_append_right (by simp; omega), List.length_append,
                  List.length_append, List.length_replicate, List.length_replicate,
                  List.length_replicate, Nat.sub_self, List.getElem?_replicate]
                simp [show 0 < m by omega]
              have hRc : (x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3)[n + m + n]? = some c := by
                have hlenB : (x1 ++ [b]).length = n + m := by
                  simp only [List.length_append, List.length_singleton]; omega
                have hrew : x1 ++ ([b] ++ wordPow [c] r ++ [d]) ++ x3 =
                    (x1 ++ [b]) ++ (wordPow [c] r ++ ([d] ++ x3)) := by simp [List.append_assoc]
                rw [hrew, List.getElem?_append_right (by rw [hlenB]; omega), hlenB,
                  Nat.add_sub_cancel_left,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  wordPow_singleton, List.getElem?_replicate]
                simp [hgt]
              rw [hLc, hRc, Option.some.injEq] at hc
              exact hcd hc.symm
          subst r
          have hx1_eq : x1 = wordPow [a] n ++ wordPow [b] (m - 1) := by
            have h1 := congrArg (List.take (n + m - 1)) (hxEq.symm.trans hnmEq)
            rw [List.append_assoc x1, List.take_append_of_le_length (by omega),
              show n + m - 1 = x1.length by omega, List.take_length] at h1
            rw [h1]
            apply List.ext_getElem
            · simp [wordPow_singleton, hlen1]; omega
            · intro i hi1 hi2
              have hi_lt : i < n + m - 1 := by
                simp only [List.length_append, wordPow_singleton, List.length_replicate] at hi2
                omega
              simp only [List.getElem_take, wordPow_singleton]
              by_cases hia : i < n
              · rw [List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate]; omega),
                  List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate]; omega),
                  List.getElem_append_left (by simp only [List.length_replicate]; omega),
                  List.getElem_append_left (by simp only [List.length_replicate]; omega)]
              · rw [List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate]; omega),
                  List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate]; omega),
                  List.getElem_append_right (by simp only [List.length_replicate]; omega),
                  List.getElem_append_right (by simp only [List.length_replicate]; omega)]
                simp
          have hx3_eq : x3 = wordPow [d] (m - 1) := by
            have h1 := congrArg (List.drop (n + m + n + 1)) (hnmEq.symm.trans hxEq)
            have hL : (x1 ++ ([b] ++ wordPow [c] n ++ [d])).length = n + m + n + 1 := by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate]; omega
            rw [← hL, List.drop_left] at h1
            rw [← h1]
            apply List.ext_getElem
            · simp [wordPow_singleton]; omega
            · intro i hi1 hi2
              simp only [List.getElem_drop, wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
          refine ⟨n, m + 1, hn, by omega, ?_⟩
          rw [hx1_eq, hx3_eq]
          have hb : wordPow [b] (m - 1) ++ [b] ++ [b] = wordPow [b] (m + 1) := by
            rw [wordPow_singleton, wordPow_singleton, ← List.replicate_one,
              ← List.replicate_add, ← List.replicate_add]
            congr 1; omega
          have hd : [d] ++ [d] ++ wordPow [d] (m - 1) = wordPow [d] (m + 1) := by
            rw [wordPow_singleton, wordPow_singleton, ← List.replicate_one,
              ← List.replicate_add, ← List.replicate_add]
            congr 1; omega
          calc (wordPow [a] n ++ wordPow [b] (m - 1)) ++ [b] ++ ([b] ++ wordPow [c] n ++ [d]) ++
                [d] ++ wordPow [d] (m - 1)
              = wordPow [a] n ++ (wordPow [b] (m - 1) ++ [b] ++ [b]) ++ wordPow [c] n ++
                  ([d] ++ [d] ++ wordPow [d] (m - 1)) := by simp [List.append_assoc]
            _ = wordPow [a] n ++ wordPow [b] (m + 1) ++ wordPow [c] n ++ wordPow [d] (m + 1) := by
                rw [hb, hd]
    · rintro ⟨n, m, hn, hm, rfl⟩
      obtain ⟨dn, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hn hm
      induction dn with
      | zero =>
        induction dm with
        | zero => exact axiom_mem_intLanguage (by simp [G])
        | succ dm ih =>
          have hEq : wordPow [a] 1 ++ wordPow [b] (1 + (dm + 1)) ++ wordPow [c] 1 ++
              wordPow [d] (1 + (dm + 1)) =
              (wordPow [a] 1 ++ wordPow [b] dm) ++ [b] ++ ([b] ++ wordPow [c] 1 ++ [d]) ++
                [d] ++ wordPow [d] dm := by
            have hb : wordPow [b] (1 + (dm + 1)) = wordPow [b] dm ++ [b] ++ [b] := by
              rw [show 1 + (dm + 1) = (dm + 1) + 1 by omega, wordPow_succ_right, wordPow_succ_right]
            have hd : wordPow [d] (1 + (dm + 1)) = [d] ++ [d] ++ wordPow [d] dm := by
              rw [show 1 + (dm + 1) = (dm + 1) + 1 by omega, wordPow_succ, wordPow_succ]
              simp
            rw [hb, hd]; simp [List.append_assoc]
          have hPrev : wordPow [a] 1 ++ wordPow [b] (1 + dm) ++ wordPow [c] 1 ++
              wordPow [d] (1 + dm) =
              (wordPow [a] 1 ++ wordPow [b] dm) ++ ([b] ++ wordPow [c] 1 ++ [d]) ++
                wordPow [d] dm := by
            have hb : wordPow [b] (1 + dm) = wordPow [b] dm ++ [b] := by
              rw [Nat.add_comm 1 dm, wordPow_succ_right]
            have hd : wordPow [d] (1 + dm) = [d] ++ wordPow [d] dm := by
              rw [Nat.add_comm 1 dm, wordPow_succ]
            rw [hb, hd]; simp [List.append_assoc]
          rw [hEq]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] 1 ++ wordPow [b] dm,
            [b] ++ wordPow [c] 1 ++ [d], wordPow [d] dm, hPrev, p2, by simp [G],
            (hslt_triple b c d hbd _).mpr ⟨1, rfl⟩, ([b], [d]), by simp [p2], rfl⟩)
      | succ dn ih =>
        have hEq : wordPow [a] (1 + (dn + 1)) ++ wordPow [b] (1 + dm) ++
            wordPow [c] (1 + (dn + 1)) ++ wordPow [d] (1 + dm) =
            wordPow [a] dn ++ [a] ++ ([a] ++ wordPow [b] (1 + dm) ++ [c]) ++ [c] ++
              (wordPow [c] dn ++ wordPow [d] (1 + dm)) := by
          have ha : wordPow [a] (1 + (dn + 1)) = wordPow [a] dn ++ [a] ++ [a] := by
            rw [show 1 + (dn + 1) = (dn + 1) + 1 by omega, wordPow_succ_right, wordPow_succ_right]
          have hc : wordPow [c] (1 + (dn + 1)) = [c] ++ [c] ++ wordPow [c] dn := by
            rw [show 1 + (dn + 1) = (dn + 1) + 1 by omega, wordPow_succ, wordPow_succ]
            simp
          rw [ha, hc]; simp [List.append_assoc]
        have hPrev : wordPow [a] (1 + dn) ++ wordPow [b] (1 + dm) ++
            wordPow [c] (1 + dn) ++ wordPow [d] (1 + dm) =
            wordPow [a] dn ++ ([a] ++ wordPow [b] (1 + dm) ++ [c]) ++
              (wordPow [c] dn ++ wordPow [d] (1 + dm)) := by
          have ha : wordPow [a] (1 + dn) = wordPow [a] dn ++ [a] := by
            rw [Nat.add_comm 1 dn, wordPow_succ_right]
          have hc : wordPow [c] (1 + dn) = [c] ++ wordPow [c] dn := by
            rw [Nat.add_comm 1 dn, wordPow_succ]
          rw [ha, hc]; simp [List.append_assoc]
        rw [hEq]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] dn,
          [a] ++ wordPow [b] (1 + dm) ++ [c], wordPow [c] dn ++ wordPow [d] (1 + dm), hPrev,
          p1, by simp [G], (hslt_triple a b c hac _).mpr ⟨1 + dm, rfl⟩, ([a], [c]),
          by simp [p1], rfl⟩)
  · -- Part 2: `langIC34 a b c d ∉ IC DEF`
    intro hDef
    rw [mem_ic_iff] at hDef
    rcases hDef with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G'.rules → ∃ (U : Finset α) (A B : Finset (List α)),
          (∀ w ∈ A, w.length < k) ∧ (∀ w ∈ B, w.length < k) ∧
          p.selection = (A : Set (List α)) ∪
            {w : List α | ∃ u ∈ alphabetStar U, ∃ t ∈ B, w = u ++ t} := by
      intro p
      by_cases hp : p ∈ G'.rules
      · have hpDef := (hValid.2 p hp).2.1
        rw [mem_def_iff] at hpDef
        rcases hpDef with ⟨U, hOn⟩
        rcases isDefiniteOn_iff.mp hOn with ⟨A, B, _, _, hSEq⟩
        refine ⟨(A ∪ B).sup List.length + 1, fun _ ↦ ⟨U, A, B,
          fun w hw ↦ Nat.lt_succ_of_le
            (Finset.le_sup (f := List.length) (Finset.mem_union_left B hw)),
          fun w hw ↦ Nat.lt_succ_of_le
            (Finset.le_sup (f := List.length) (Finset.mem_union_right A hw)),
          hSEq⟩⟩
      · exact ⟨1, fun h ↦ False.elim (hp h)⟩
    choose kFn hkFn using hK
    let K : ℕ := G'.rules.foldr (fun p m ↦ max (kFn p) m) 1
    have hleK : ∀ p ∈ G'.rules, kFn p ≤ K := by
      intro p hp
      have haux : ∀ (l : List (SelectionPair α)), p ∈ l →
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
    let M : ℕ := 2 * G0 + K + 4
    let w : List α := wordPow [a] M ++ wordPow [b] M ++ wordPow [c] M ++ wordPow [d] M
    have hwG : w ∈ intLanguage G' := by
      rw [hEq]; exact ⟨M, M, by omega, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 4 * M := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hctxLen : ctx.1.length + ctx.2.length ≤ G0 := context_length_le_grammarMaxSize hp hctx
    have hxL : x ∈ langIC34 a b c d := hEq ▸ hxG
    rcases hxL with ⟨r, s, hr, hs, hrsEq⟩
    have hcnt_split : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := by
      intro z
      have h1 := congrArg (fun l ↦ l.count z) hwx
      have h2 := congrArg (fun l ↦ l.count z) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hca_w : w.count a = M := by
      simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
    have hcb_w : w.count b = M := by
      simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
    have hcc_w : w.count c = M := by
      simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
    have hcd_w : w.count d = M := by
      simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
    have hca_x : x.count a = r := by
      rw [hrsEq]; simp [wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
    have hcb_x : x.count b = s := by
      rw [hrsEq]; simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
    have hcc_x : x.count c = r := by
      rw [hrsEq]; simp [wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
    have hcd_x : x.count d = s := by
      rw [hrsEq]; simp [wordPow_singleton, List.count_replicate, had, hbd, hcd]
    have hlt_rs : r < M ∨ s < M := by
      have hwl : w.length = 4 * M := by simp [w, wordPow_singleton]; omega
      have hxl : x.length = 2 * r + 2 * s := by rw [hrsEq]; simp [wordPow_singleton]; omega
      have hrle : r ≤ M := by have := hcnt_split a; omega
      have hsle : s ≤ M := by have := hcnt_split b; omega
      omega
    obtain ⟨U, A, B, hA, hB, hSEq⟩ := hkFn p hp
    have hkle : kFn p ≤ K := hleK p hp
    -- Helper: if `z1 ∈ ctx.1`, `z2 ∈ ctx.2`, and `w` has `z1` at `< lo`, `z2` at `≥ hi`,
    -- with `lo + K + 2 ≤ hi`, and a letter `mid` occupies `[lo, hi)`, then `x2` has a suffix
    -- starting right after a `mid` whose length is `≥ K`, giving `mid` before `z1` in `langIC34`!
    have hkill : ∀ (z1 z2 mid : α) (lo hi : ℕ),
        z1 ≠ mid → z2 ≠ mid → z1 ≠ z2 →
        lo + 2 * G0 + K + 2 ≤ hi → hi ≤ 4 * M →
        (∀ (i : ℕ) (h : i < w.length), w[i] = z1 → i < lo) →
        (∀ (i : ℕ) (h : i < w.length), w[i] = z2 → hi ≤ i) →
        (∀ (i : ℕ) (h : i < w.length), lo ≤ i → i < hi → w[i] = mid) →
        (∀ y ∈ langIC34 a b c d, ∀ (i j : ℕ) (hi' : i < y.length) (hj' : j < y.length),
          y[i] = mid → y[j] = z1 → j < i) →
        z1 ∈ ctx.1 ++ ctx.2 → z2 ∈ ctx.1 ++ ctx.2 → False := by
      intro z1 z2 mid lo hi hz1m hz2m hz12 hgap hhi hloc1 hloc2 hlocm horder hz1 hz2
      -- Cannot have both `z1, z2` in `ctx.1` (distance ≥ hi - lo > G0 ≥ ctx.1.length), nor in
      -- `ctx.2`
      have hnot_both1 : ¬ (z1 ∈ ctx.1 ∧ z2 ∈ ctx.1) := by
        rintro ⟨h1, h2⟩
        obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
        have hlt1 : x1.length + i1 < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hlt2 : x1.length + i2 < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by
          simpa [List.append_assoc] using hwx
        have hw1 : w[x1.length + i1]'hlt1 = z1 := by
          have hg := congrArg (fun l ↦ l[x1.length + i1]?) hwx1
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi1,
            List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
          exact hg.trans hi1Eq
        have hw2 : w[x1.length + i2]'hlt2 = z2 := by
          have hg := congrArg (fun l ↦ l[x1.length + i2]?) hwx1
          rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi2,
            List.getElem?_eq_getElem hi2, Option.some.injEq] at hg
          exact hg.trans hi2Eq
        have := hloc1 _ hlt1 hw1
        have := hloc2 _ hlt2 hw2
        omega
      have hnot_both2 : ¬ (z1 ∈ ctx.2 ∧ z2 ∈ ctx.2) := by
        rintro ⟨h1, h2⟩
        obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
        let off := (x1 ++ ctx.1 ++ x2).length
        have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by
          simpa [List.append_assoc] using hwx
        have hlt1 : off + i1 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
        have hlt2 : off + i2 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
        have hw1 : w[off + i1]'hlt1 = z1 := by
          have hg := congrArg (fun l ↦ l[off + i1]?) hwx2
          rw [List.getElem?_eq_getElem hlt1,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
          exact hg.trans hi1Eq
        have hw2 : w[off + i2]'hlt2 = z2 := by
          have hg := congrArg (fun l ↦ l[off + i2]?) hwx2
          rw [List.getElem?_eq_getElem hlt2,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.some.injEq] at hg
          exact hg.trans hi2Eq
        have := hloc1 _ hlt1 hw1
        have := hloc2 _ hlt2 hw2
        omega
      -- And cannot have `z2 ∈ ctx.1` and `z1 ∈ ctx.2` (order in `w`)
      have hz1_1 : z1 ∈ ctx.1 := by
        rcases List.mem_append.mp hz1 with h1 | h1
        · exact h1
        · rcases List.mem_append.mp hz2 with h2 | h2
          · obtain ⟨i, j, hi', hj', hij, h2i, h1j⟩ := mem_append_order_lt
              (show w = (x1 ++ ctx.1) ++ (x2 ++ ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
              (List.mem_append_right x1 h2)
              (List.mem_append_left x3 (List.mem_append_right x2 h1))
            have := hloc1 _ hj' h1j
            have := hloc2 _ hi' h2i
            omega
          · exact False.elim (hnot_both2 ⟨h1, h2⟩)
      have hz2_2 : z2 ∈ ctx.2 := by
        rcases List.mem_append.mp hz2 with h2 | h2
        · exact False.elim (hnot_both1 ⟨hz1_1, h2⟩)
        · exact h2
      -- Position bounds: `(x1 ++ ctx.1).length ≤ lo + G0` and `hi - G0 ≤ (x1 ++ ctx.1 ++
      -- x2).length`
      have hwx1_top : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by
        simpa [List.append_assoc] using hwx
      have hwx2_top : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by
        simpa [List.append_assoc] using hwx
      have hwxx2_top : w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) := by
        simpa [List.append_assoc] using hwx
      have hstart_le : (x1 ++ ctx.1).length ≤ lo + G0 := by
        obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp hz1_1
        have hlt1 : x1.length + i1 < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hw1 : w[x1.length + i1]'hlt1 = z1 := by
          have hg := congrArg (fun l ↦ l[x1.length + i1]?) hwx1_top
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi1,
            List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
          exact hg.trans hi1Eq
        have := hloc1 _ hlt1 hw1
        simp only [List.length_append]; omega
      have hend_ge : hi ≤ (x1 ++ ctx.1 ++ x2).length + G0 := by
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp hz2_2
        let off := (x1 ++ ctx.1 ++ x2).length
        have hlt2 : off + i2 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
        have hw2 : w[off + i2]'hlt2 = z2 := by
          have hg := congrArg (fun l ↦ l[off + i2]?) hwx2_top
          rw [List.getElem?_eq_getElem hlt2,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.some.injEq] at hg
          exact hg.trans hi2Eq
        have := hloc2 _ hlt2 hw2
        change hi ≤ off + G0; omega
      -- Choose split point `cut` in `x2` right after `lo + G0` (which is a `mid` inside `x2`)
      let cutPos : ℕ := lo + G0 + 1 - (x1 ++ ctx.1).length
      have hcut_pos : 1 ≤ cutPos := by simp only [cutPos]; omega
      have hcut_lt : cutPos + K ≤ x2.length := by
        simp only [cutPos, List.length_append] at hstart_le hend_ge ⊢; omega
      have hx2_len : kFn p ≤ x2.length := by omega
      -- Since `x2 ∈ A ∪ U^* B` and `x2.length ≥ kFn p`, `x2 = u ++ t` with `t.length < kFn p`,
      -- so `x2.drop cutPos ∈ U^* B = p.selection`!
      rw [hSEq] at hx2S
      rcases hx2S with hx2A | ⟨u, huU, t, htB, hx2ut⟩
      · have := hA x2 (Finset.mem_coe.mp hx2A); omega
      · have htlt : t.length < kFn p := hB t htB
        have hcut_le_u : cutPos ≤ u.length := by
          have hlen := congrArg List.length hx2ut
          simp only [List.length_append] at hlen; omega
        have hx2dropS : x2.drop cutPos ∈ p.selection := by
          rw [hSEq]
          refine Or.inr ⟨u.drop cutPos, mem_alphabetStar.mpr (fun y hy ↦
            mem_alphabetStar.mp huU y (List.mem_of_mem_drop hy)), t, htB, ?_⟩
          rw [hx2ut, List.drop_append_of_le_length hcut_le_u]
        -- Look at index `cutPos - 1` of `x2`: it equals `w[lo + G0] = mid`!
        have hmid_in_take : mid ∈ x2.take cutPos := by
          have hidx_lt : cutPos - 1 < (x2.take cutPos).length := by simp; omega
          have hget := congrArg (fun l ↦ l[lo + G0]?) hwxx2_top
          have hltw : lo + G0 < w.length := by
            have hwl : w.length = 4 * M := by simp [w, wordPow_singleton]; omega
            omega
          have hwm : w[lo + G0]'hltw = mid := hlocm (lo + G0) hltw (by omega) (by omega)
          have hpos_eq : lo + G0 = (x1 ++ ctx.1).length + (cutPos - 1) := by
            simp only [cutPos]; omega
          rw [List.getElem?_eq_getElem hltw, hwm, hpos_eq,
            List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left (by omega : cutPos - 1 < x2.length),
            List.getElem?_eq_getElem (by omega : cutPos - 1 < x2.length),
            Option.some.injEq] at hget
          have helem : (x2.take cutPos)[cutPos - 1]'hidx_lt = mid := by
            rw [List.getElem_take]; exact hget.symm
          exact helem ▸ List.getElem_mem hidx_lt
        -- Apply `(p, ctx)` to `x2.drop cutPos` inside `x = (x1 ++ x2.take cutPos) ++ x2.drop cutPos
        -- ++ x3`!
        have hxSplit : x = (x1 ++ x2.take cutPos) ++ x2.drop cutPos ++ x3 := by
          rw [hxEq, List.append_assoc x1 (x2.take cutPos), List.take_append_drop]
        have hbadL : (x1 ++ x2.take cutPos) ++ ctx.1 ++ x2.drop cutPos ++ ctx.2 ++ x3 ∈
            langIC34 a b c d := by
          rw [← hEq]
          exact intStep_mem_intLanguage hxG (intStep_iff.mpr ⟨x1 ++ x2.take cutPos, x2.drop cutPos,
            x3, hxSplit, p, hp, hx2dropS, ctx, hctx, rfl⟩)
        obtain ⟨i, j, hi', hj', hij, hmi, hz1j⟩ := mem_append_order_lt
          (show (x1 ++ x2.take cutPos) ++ ctx.1 ++ x2.drop cutPos ++ ctx.2 ++ x3 =
              (x1 ++ x2.take cutPos) ++ (ctx.1 ++ x2.drop cutPos ++ ctx.2 ++ x3) by
            simp [List.append_assoc])
          (List.mem_append_right x1 hmid_in_take)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hz1_1)))
        have := horder _ hbadL i j hi' hj' hmi hz1j
        omega
    rcases hlt_rs with hrlt | hslt
    · -- Case 1: `r < M` ⇒ `a, c ∈ ctx.1 ++ ctx.2`, `mid = b` sits on `[M, 2*M)`
      have ha_in : a ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
        rw [List.count_append]; have := hcnt_split a; omega)
      have hc_in : c ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
        rw [List.count_append]; have := hcnt_split c; omega)
      exact hkill a c b M (2 * M) hab hbc.symm hac (by omega) (by omega)
        (fun i hi hwi ↦ by
          by_contra hge
          have hge' : M ≤ i := Nat.le_of_not_lt hge
          by_cases h1 : i < 2 * M
          · have : w[i]'hi = b := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hab (hwi.symm.trans this)
          · by_cases h2 : i < 3 * M
            · have : w[i]'hi = c := by
                simp only [w, wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hac (hwi.symm.trans this)
            · have : w[i]'hi = d := by
                simp only [w, wordPow_singleton]
                rw [List.getElem_append_right (by simp; omega)]
                simp
              exact had (hwi.symm.trans this))
        (fun i hi hwi ↦ by
          by_contra hlti
          have hlti' : i < 2 * M := Nat.lt_of_not_ge hlti
          by_cases h1 : i < M
          · have : w[i]'hi = a := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp
            exact hac (this.symm.trans hwi)
          · have : w[i]'hi = b := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hbc (this.symm.trans hwi))
        (fun i hi h1 h2 ↦ by
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp)
        (fun y hy i j hi' hj' hbi haj ↦ by
          rcases hy with ⟨n', m', _, _, rfl⟩
          have hjlt : j < n' := by
            by_contra hge
            by_cases h1 : j < n' + m'
            · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[j]'hj' =
              b := by
                simp only [wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hab (haj.symm.trans this)
            · by_cases h2 : j < n' + m' + n'
              · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++
                    wordPow [d] m')[j]'hj' = c := by
                  simp only [wordPow_singleton]
                  rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
                exact hac (haj.symm.trans this)
              · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++
                    wordPow [d] m')[j]'hj' = d := by
                  simp only [wordPow_singleton]
                  rw [List.getElem_append_right (by simp; omega)]
                  simp
                exact had (haj.symm.trans this)
          have hige : n' ≤ i := by
            by_contra hlti
            have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[i]'hi' =
              a := by
              simp only [wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp
            exact hab (this.symm.trans hbi)
          omega)
        ha_in hc_in
    · -- Case 2: `s < M` ⇒ `b, d ∈ ctx.1 ++ ctx.2`, `mid = c` sits on `[2*M, 3*M)`
      have hb_in : b ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
        rw [List.count_append]; have := hcnt_split b; omega)
      have hd_in : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
        rw [List.count_append]; have := hcnt_split d; omega)
      exact hkill b d c (2 * M) (3 * M) hbc hcd.symm hbd (by omega) (by omega)
        (fun i hi hwi ↦ by
          by_contra hge
          have hge' : 2 * M ≤ i := Nat.le_of_not_lt hge
          by_cases h2 : i < 3 * M
          · have : w[i]'hi = c := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hbc (hwi.symm.trans this)
          · have : w[i]'hi = d := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            exact hbd (hwi.symm.trans this))
        (fun i hi hwi ↦ by
          by_contra hlti
          have hlti' : i < 3 * M := Nat.lt_of_not_ge hlti
          by_cases h1 : i < M
          · have : w[i]'hi = a := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp
            exact had (this.symm.trans hwi)
          · by_cases h2 : i < 2 * M
            · have : w[i]'hi = b := by
                simp only [w, wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hbd (this.symm.trans hwi)
            · have : w[i]'hi = c := by
                simp only [w, wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hcd (this.symm.trans hwi))
        (fun i hi h1 h2 ↦ by
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp)
        (fun y hy i j hi' hj' hci hbj ↦ by
          rcases hy with ⟨n', m', _, _, rfl⟩
          have hjlt : j < n' + m' := by
            by_contra hge
            by_cases h2 : j < n' + m' + n'
            · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[j]'hj' =
              c := by
                simp only [wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hbc (hbj.symm.trans this)
            · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[j]'hj' =
              d := by
                simp only [wordPow_singleton]
                rw [List.getElem_append_right (by simp; omega)]
                simp
              exact hbd (hbj.symm.trans this)
          have hige : n' + m' ≤ i := by
            by_contra hlti
            by_cases h1 : i < n'
            · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[i]'hi' =
              a := by
                simp only [wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega)]
                simp
              exact hac (this.symm.trans hci)
            · have : (wordPow [a] n' ++ wordPow [b] m' ++ wordPow [c] n' ++ wordPow [d] m')[i]'hi' =
              b := by
                simp only [wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              exact hbc (this.symm.trans hci)
          omega)
        hb_in hd_in

end Papers.arxiv_2208_14725
