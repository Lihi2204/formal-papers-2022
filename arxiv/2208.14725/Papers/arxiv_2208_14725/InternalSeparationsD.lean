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
public import Papers.arxiv_2208_14725.InternalLemma43

import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.SubregularInclusions

/-!
# Internal Contextual Grammars: Additional Separations (Figure 3, Part D)

This module proves two additional separation results needed for `l-ic-incomp+sltk-fin+nil+def`
and Figure 3 (`th-ic-struct-hier`, `main.tex:1095-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `langIC34_mem_ic_slt_k`: for every `k ≥ 1`, `langIC34 a b c d ∈ IC (SLT k)`.
- `ic_circ_not_comm`: `∃ L, L ∈ IC CIRC ∧ L ∉ IC COMM`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-! ## `langIC34 a b c d ∈ IC (SLT k)` for all `k ≥ 1` -/

/-- For distinct `x, y, z`, `{x y^r z | r ≥ 0} ∈ SLT 2`. -/
private theorem triple_mem_slt2 {V : Finset α} {x y z : α}
    (hxV : x ∈ V) (hyV : y ∈ V) (hzV : z ∈ V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsSLTOn 2 V ({w : List α | ∃ r : ℕ, w = [x] ++ wordPow [y] r ++ [z]} : Language α) := by
  classical
  let B : Finset (List α) := {[x, y], [x, z]}
  let I : Finset (List α) := {[y, y]}
  let E : Finset (List α) := {[y, z], [x, z]}
  let F : Finset (List α) := ∅
  have hS : ({w : List α | ∃ r : ℕ, w = [x] ++ wordPow [y] r ++ [z]} : Language α) =
      sltLanguage 2 (B : Set (List α)) (I : Set (List α))
        (E : Set (List α)) (F : Set (List α)) := by
    apply Language.ext
    intro w
    constructor
    · rintro ⟨r, rfl⟩
      have hlen : ([x] ++ wordPow [y] r ++ [z]).length = r + 2 := by
        simp [wordPow_singleton]
      rw [mem_sltLanguage_of_ge (by rw [hlen]; omega)]
      refine ⟨?_, ?_, ?_⟩
      · cases r with
        | zero =>
          simp only [wordPow_zero, List.append_nil, List.singleton_append,
            Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr rfl
        | succ r =>
          simp only [wordPow_succ, List.singleton_append,
            Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl rfl
      · intro i hi1 hi2
        have hdrop : (([x] ++ wordPow [y] r ++ [z]).drop i).take 2 = [y, y] := by
          have hri : i + 1 < r + 1 := by omega
          apply List.ext_getElem
          · simp; omega
          · intro j hj1 hj2
            simp only [List.length_cons, List.length_nil] at hj2
            rw [List.getElem_take, List.getElem_drop]
            have hltw : i + j < ([x] ++ wordPow [y] r ++ [z]).length := by omega
            have hget : ([x] ++ wordPow [y] r ++ [z])[i + j]'hltw = y := by
              rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_right (by simp; omega)]
              simp [wordPow_singleton]
            rw [hget]
            have hj01 : j = 0 ∨ j = 1 := by omega
            rcases hj01 with rfl | rfl <;> rfl
        rw [hdrop]; simp [I]
      · cases r with
        | zero =>
          simp only [wordPow_zero, List.append_nil, List.singleton_append, List.length_cons,
            List.length_nil, Nat.sub_self, List.drop_zero, Finset.mem_coe, E,
            Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr trivial
        | succ r =>
          have hrew : [x] ++ wordPow [y] (r + 1) ++ [z] =
              ([x] ++ wordPow [y] r) ++ [y, z] := by
            rw [wordPow_succ_right]; simp [List.append_assoc]
          have hsub : ([x] ++ wordPow [y] (r + 1) ++ [z]).length - 2 =
              ([x] ++ wordPow [y] r).length := by
            simp [wordPow_singleton]
          rw [hsub, hrew, List.drop_left]
          simp [E]
    · intro hw
      by_cases hlt : w.length < 2
      · rw [mem_sltLanguage_of_lt hlt] at hw; simp [F] at hw
      · have hge : 2 ≤ w.length := Nat.le_of_not_lt hlt
        rw [mem_sltLanguage_of_ge hge] at hw
        rcases hw with ⟨hB, hI, hE⟩
        simp only [Finset.mem_coe, B, E, Finset.mem_insert, Finset.mem_singleton] at hB hE
        by_cases hlen2 : w.length = 2
        · have htk : w.take 2 = w := List.take_of_length_le (by omega)
          have hdr : w.drop (w.length - 2) = w := by simp [hlen2]
          rw [htk] at hB; rw [hdr] at hE
          rcases hB with hB | hB
          · rcases hE with hE | hE
            · have := hB.symm.trans hE
              simp only [List.cons.injEq, and_true] at this
              exact False.elim (hxy this.1)
            · have := hB.symm.trans hE
              simp only [List.cons.injEq, true_and, and_true] at this
              exact False.elim (hyz this)
          · exact ⟨0, by simpa using hB⟩
        · have hge3 : 3 ≤ w.length := by omega
          have hB1 : w.take 2 = [x, y] := by
            rcases hB with hB | hB
            · exact hB
            · exfalso
              have hw1 : w[1]'(by omega) = z := by
                have hg := congrArg (fun l ↦ l[1]?) hB
                rw [List.getElem?_take_of_lt (by omega : 1 < 2),
                  List.getElem?_eq_getElem (by omega : 1 < w.length)] at hg
                simpa using hg
              by_cases hlen3 : w.length = 3
              · have hw1' : (w.drop (w.length - 2))[0]'(by simp; omega) = z := by
                  rw [List.getElem_drop]
                  have heq1 : w[w.length - 2 + 0]'(by omega) = w[1]'(by omega) := by
                    congr 1; omega
                  exact heq1.trans hw1
                rcases hE with hE | hE
                · have hg := congrArg (fun l ↦ l[0]?) hE
                  rw [List.getElem?_eq_getElem (by simp; omega), hw1'] at hg
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                  exact hyz hg.symm
                · have hg := congrArg (fun l ↦ l[0]?) hE
                  rw [List.getElem?_eq_getElem (by simp; omega), hw1'] at hg
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                  exact hxz hg.symm
              · have hI1 :=
                  Finset.mem_singleton.mp (Finset.mem_coe.mp (hI 1 (le_refl 1) (by omega)))
                have hg := congrArg (fun l ↦ l[0]?) hI1
                rw [List.getElem?_take_of_lt (by omega : 0 < 2), List.getElem?_drop, Nat.add_zero,
                  List.getElem?_eq_getElem (by omega : 1 < w.length), hw1] at hg
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hyz hg.symm
          have hE1 : w.drop (w.length - 2) = [y, z] := by
            rcases hE with hE | hE
            · exact hE
            · exfalso
              have hwL2 : w[w.length - 2]'(by omega) = x := by
                have hg := congrArg (fun l ↦ l[0]?) hE
                rw [List.getElem?_drop, Nat.add_zero,
                  List.getElem?_eq_getElem (by omega : w.length - 2 < w.length)] at hg
                simpa using hg
              by_cases hlen3 : w.length = 3
              · have hg := congrArg (fun l ↦ l[1]?) hB1
                rw [List.getElem?_take_of_lt (by omega : 1 < 2),
                  List.getElem?_eq_getElem (by omega : 1 < w.length)] at hg
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hg
                have h1 : w[1]'(by omega) = w[w.length - 2]'(by omega) := by congr 1; omega
                exact hxy (hwL2.symm.trans (h1.symm.trans hg))
              · have hI2 := Finset.mem_singleton.mp
                  (Finset.mem_coe.mp (hI (w.length - 3) (by omega) (by omega)))
                have hg := congrArg (fun l ↦ l[1]?) hI2
                rw [List.getElem?_take_of_lt (by omega : 1 < 2), List.getElem?_drop,
                  show w.length - 3 + 1 = w.length - 2 by omega,
                  List.getElem?_eq_getElem (by omega : w.length - 2 < w.length), hwL2] at hg
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hg
                exact hxy hg
          refine ⟨w.length - 2, ?_⟩
          apply List.ext_getElem
          · simp [wordPow_singleton]; omega
          · intro i hi _
            by_cases hi0 : i = 0
            · subst hi0
              have hg := congrArg (fun l ↦ l[0]?) hB1
              rw [List.getElem?_take_of_lt (by omega : 0 < 2),
                List.getElem?_eq_getElem hi] at hg
              simpa using hg
            · by_cases hiLast : i = w.length - 1
              · have hg := congrArg (fun l ↦ l[1]?) hE1
                rw [List.getElem?_drop, show w.length - 2 + 1 = i by omega,
                  List.getElem?_eq_getElem hi] at hg
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hg
                rw [hg, List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                simp [wordPow_singleton]
              · have hwy : w[i]'hi = y := by
                  by_cases hi1 : i = 1
                  · have hg := congrArg (fun l ↦ l[1]?) hB1
                    rw [List.getElem?_take_of_lt (by omega : 1 < 2),
                      List.getElem?_eq_getElem (by omega : 1 < w.length)] at hg
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.some.injEq] at hg
                    rw [← hg]; congr 1
                  · have hIi := Finset.mem_singleton.mp
                      (Finset.mem_coe.mp (hI (i - 1) (by omega) (by omega)))
                    have hg := congrArg (fun l ↦ l[1]?) hIi
                    rw [List.getElem?_take_of_lt (by omega : 1 < 2), List.getElem?_drop,
                      show i - 1 + 1 = i by omega, List.getElem?_eq_getElem hi] at hg
                    simpa using hg
                rw [hwy, List.getElem_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem_append_right (by simp; omega)]
                simp [wordPow_singleton]
  refine isSLTOn_iff.mpr ⟨by omega, overAlphabet_iff.mpr (fun w hw ↦ by
      rcases hw with ⟨r, rfl⟩
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hxV),
         wordPow_singleton_mem_alphabetStar hyV r⟩,
        mem_alphabetStar.mpr (fun u hu ↦ by
          simp only [List.mem_singleton] at hu; exact hu ▸ hzV)⟩),
    B, I, E, F, ?_, ?_, ?_, ?_, hS⟩
  · intro w hw
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      exact ⟨mem_alphabetStar.mpr (fun u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> first | exact hxV | exact hyV | exact hzV), rfl⟩
  · intro w hw
    simp only [I, Finset.mem_singleton] at hw; subst hw
    exact ⟨mem_alphabetStar.mpr (fun u hu ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact hyV), rfl⟩
  · intro w hw
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      exact ⟨mem_alphabetStar.mpr (fun u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> first | exact hxV | exact hyV | exact hzV), rfl⟩
  · intro w hw; simp [F] at hw

/-- For every `k ≥ 1`, `langIC34 a b c d ∈ IC (SLT k)`.
This strengthens the positive half of Lemma 4.3 (`l-ic-34`) to all `k ≥ 1` (including `k = 2`,
which cannot be obtained from `SLT 1` because `SLT 1 ⊈ SLT 2`). -/
theorem langIC34_mem_ic_slt_k {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {k : ℕ} (hk : 1 ≤ k) :
    langIC34 a b c d ∈ IC (SLT k) := by
  classical
  have h1 : langIC34 a b c d ∈ IC (SLT 1) := (lemma_ic_34 hab hac had hbc hbd hcd).1
  by_cases hk1 : k = 1
  · subst hk1; exact h1
  · by_cases hk2 : k = 2
    · subst hk2
      let V : Finset α := {a, b, c, d}
      have haV : a ∈ V := by simp [V]
      have hbV : b ∈ V := by simp [V]
      have hcV : c ∈ V := by simp [V]
      have hdV : d ∈ V := by simp [V]
      let S1 : Language α := {w : List α | ∃ r : ℕ, w = [a] ++ wordPow [b] r ++ [c]}
      let S2 : Language α := {w : List α | ∃ r : ℕ, w = [b] ++ wordPow [c] r ++ [d]}
      let p1 : SelectionPair α := ⟨S1, [([a], [c])]⟩
      let p2 : SelectionPair α := ⟨S2, [([b], [d])]⟩
      let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b, c, d]]⟩
      have hS1 : IsSLTOn 2 V S1 := triple_mem_slt2 haV hbV hcV hab hac hbc
      have hS2 : IsSLTOn 2 V S2 := triple_mem_slt2 hbV hcV hdV hbc hbd hcd
      have hValid : ValidGrammar (SLT 2) G := by
        rw [validGrammar_iff]
        refine ⟨fun w hw ↦ by
            simp only [G, List.mem_singleton] at hw; subst hw
            exact mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl <;>
                first | exact haV | exact hbV | exact hcV | exact hdV),
          fun q hq ↦ ?_⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · refine ⟨(isSLTOn_iff.mp hS1).2.1, mem_slt_iff.mpr ⟨V, hS1⟩, fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ haV),
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hcV)⟩
        · refine ⟨(isSLTOn_iff.mp hS2).2.1, mem_slt_iff.mpr ⟨V, hS2⟩, fun ctx hctx ↦ ?_⟩
          simp only [p2, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
      refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
      apply Language.ext
      intro w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_singleton] at hx; subst hx
          exact mem_langIC34_iff.mpr ⟨1, 1, le_refl 1, le_refl 1, by simp⟩
        · intro x y _ hxL hstep
          rcases mem_langIC34_iff.mp hxL with ⟨n, m, hn, hm, rfl⟩
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
          let lhs := wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m
          have hlhs_get : ∀ i (hi : i < lhs.length),
              lhs[i]'hi = if i < n then a else if i < n + m then b else
                if i < n + m + n then c else d := by
            intro i hi
            change (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m)[i]'hi = _
            by_cases h1 : i < n
            · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_left (by simp [wordPow_singleton]; omega)]
              simp [wordPow_singleton, h1]
            · by_cases h2 : i < n + m
              · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                simp [wordPow_singleton, h1, h2]
              · by_cases h3 : i < n + m + n
                · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                  simp [wordPow_singleton, h1, h2, h3]
                · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                  simp [wordPow_singleton, h1, h2, h3]
          rcases hq with rfl | rfl
          · simp only [p1, List.mem_singleton] at hctx; subst hctx
            rcases hx2S with ⟨r, rfl⟩
            have hax1 : x1.length = n - 1 := by
              have hltA : x1.length < lhs.length := by
                change x1.length <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp
              have hA : lhs[x1.length]'hltA = a := by
                have hg := congrArg (fun l ↦ l[x1.length]?) (show lhs =
                    x1 ++ (a :: (wordPow [b] r ++ [c] ++ x3)) by
                  simpa [lhs, List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              have hlt_n : x1.length < n := by
                rw [hlhs_get] at hA; split_ifs at hA
                · omega
                · exact False.elim (hab hA.symm)
                · exact False.elim (hac hA.symm)
                · exact False.elim (had hA.symm)
              have hltN : x1.length + 1 < lhs.length := by
                change x1.length + 1 <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp
              have hnext : lhs[x1.length + 1]'hltN ≠ a := by
                have hg := congrArg (fun l ↦ l[x1.length + 1]?) (show lhs =
                    x1 ++ (a :: (wordPow [b] r ++ [c] ++ x3)) by
                  simpa [lhs, List.append_assoc] using hxEq)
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
              rw [hlhs_get] at hnext
              simp only [show x1.length + 1 < n by omega, ↓reduceIte] at hnext
              exact hnext rfl
            have hrEq : r = m := by
              have hltC : x1.length + 1 + r < lhs.length := by
                change x1.length + 1 + r <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp [wordPow_singleton]; omega
              have hC : lhs[x1.length + 1 + r]'hltC = c := by
                have hg := congrArg (fun l ↦ l[x1.length + 1 + r]?) (show lhs =
                    (x1 ++ [a] ++ wordPow [b] r) ++ (c :: x3) by
                  simpa [lhs, List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem hltC,
                  List.getElem?_append_right (by simp [wordPow_singleton]; omega),
                  show x1.length + 1 + r - (x1 ++ [a] ++ wordPow [b] r).length = 0 by
                    simp [wordPow_singleton]; omega,
                  List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              by_contra hne
              rcases Nat.lt_or_gt.mp hne with hlt | hgt
              · rw [hlhs_get] at hC
                simp only [show ¬ x1.length + 1 + r < n by omega,
                  show x1.length + 1 + r < n + m by omega, ↓reduceIte] at hC
                exact hbc hC
              · have hltB : x1.length + 1 + m < lhs.length := by
                  change x1.length + 1 + m <
                    (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                  rw [hxEq]; simp [wordPow_singleton]; omega
                have hB1 : lhs[x1.length + 1 + m]'hltB = b := by
                  have hg := congrArg (fun l ↦ l[x1.length + 1 + m]?) (show lhs =
                      (x1 ++ [a]) ++ (wordPow [b] r ++ ([c] ++ x3)) by
                    simpa [lhs, List.append_assoc] using hxEq)
                  rw [List.getElem?_eq_getElem hltB,
                    List.getElem?_append_right (by simp),
                    show x1.length + 1 + m - (x1 ++ [a]).length = m by simp,
                    List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                    wordPow_singleton, List.getElem?_replicate] at hg
                  simp only [hgt, ↓reduceIte, Option.some.injEq] at hg
                  exact hg
                rw [hlhs_get] at hB1
                simp only [show ¬ x1.length + 1 + m < n by omega,
                  show ¬ x1.length + 1 + m < n + m by omega,
                  show x1.length + 1 + m < n + m + n by omega, ↓reduceIte] at hB1
                exact hbc hB1.symm
            rw [hrEq] at hxEq ⊢
            have hx1_eq : x1 = wordPow [a] (n - 1) := by
              have h1 := congrArg (List.take (n - 1)) hxEq
              rw [List.append_assoc (wordPow [a] n), List.append_assoc (wordPow [a] n),
                List.take_append_of_le_length (by simp [wordPow_singleton]),
                wordPow_singleton, List.take_replicate, min_eq_left (by omega),
                List.append_assoc x1, List.take_append_of_le_length (by omega),
                show x1.take (n - 1) = x1 by rw [← hax1, List.take_length]] at h1
              rw [wordPow_singleton]; exact h1.symm
            have hx3_eq : x3 = wordPow [c] (n - 1) ++ wordPow [d] m := by
              have ha : wordPow [a] n = wordPow [a] (n - 1) ++ [a] := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ_right]
              have hc : wordPow [c] n = [c] ++ wordPow [c] (n - 1) := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ]
              have h1 : (wordPow [a] (n - 1) ++ [a] ++ wordPow [b] m ++ [c]) ++
                    (wordPow [c] (n - 1) ++ wordPow [d] m) =
                  (wordPow [a] (n - 1) ++ [a] ++ wordPow [b] m ++ [c]) ++ x3 := by
                rw [ha, hc] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
              exact (List.append_cancel_left h1).symm
            refine mem_langIC34_iff.mpr ⟨n + 1, m, by omega, hm, ?_⟩
            rw [hx1_eq, hx3_eq]
            have ha : wordPow [a] (n + 1) = wordPow [a] (n - 1) ++ [a] ++ [a] := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right]
            have hc : wordPow [c] (n + 1) = [c] ++ [c] ++ wordPow [c] (n - 1) := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ, wordPow_succ]
              simp
            rw [ha, hc]; simp [List.append_assoc]
          · simp only [p2, List.mem_singleton] at hctx; subst hctx
            rcases hx2S with ⟨r, rfl⟩
            have hbx1 : x1.length = n + m - 1 := by
              have hltB : x1.length < lhs.length := by
                change x1.length <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp
              have hB : lhs[x1.length]'hltB = b := by
                have hg := congrArg (fun l ↦ l[x1.length]?) (show lhs =
                    x1 ++ (b :: (wordPow [c] r ++ [d] ++ x3)) by
                  simpa [lhs, List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              have hB_rng : n ≤ x1.length ∧ x1.length < n + m := by
                rw [hlhs_get] at hB; split_ifs at hB
                · exact False.elim (hab hB)
                · omega
                · exact False.elim (hbc hB.symm)
                · exact False.elim (hbd hB.symm)
              have hltN : x1.length + 1 < lhs.length := by
                change x1.length + 1 <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp
              have hnext : lhs[x1.length + 1]'hltN ≠ b := by
                have hg := congrArg (fun l ↦ l[x1.length + 1]?) (show lhs =
                    x1 ++ (b :: (wordPow [c] r ++ [d] ++ x3)) by
                  simpa [lhs, List.append_assoc] using hxEq)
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
              rw [hlhs_get] at hnext
              simp only [show ¬ x1.length + 1 < n by omega,
                show x1.length + 1 < n + m by omega, ↓reduceIte] at hnext
              exact hnext rfl
            have hrEq : r = n := by
              have hltD : x1.length + 1 + r < lhs.length := by
                change x1.length + 1 + r <
                  (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                rw [hxEq]; simp [wordPow_singleton]; omega
              have hD : lhs[x1.length + 1 + r]'hltD = d := by
                have hg := congrArg (fun l ↦ l[x1.length + 1 + r]?) (show lhs =
                    (x1 ++ [b] ++ wordPow [c] r) ++ (d :: x3) by
                  simpa [lhs, List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem hltD,
                  List.getElem?_append_right (by simp [wordPow_singleton]; omega),
                  show x1.length + 1 + r - (x1 ++ [b] ++ wordPow [c] r).length = 0 by
                    simp [wordPow_singleton]; omega,
                  List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              by_contra hne
              rcases Nat.lt_or_gt.mp hne with hlt | hgt
              · rw [hlhs_get] at hD
                simp only [show ¬ x1.length + 1 + r < n by omega,
                  show ¬ x1.length + 1 + r < n + m by omega,
                  show x1.length + 1 + r < n + m + n by omega, ↓reduceIte] at hD
                exact hcd hD
              · have hltC : x1.length + 1 + n < lhs.length := by
                  change x1.length + 1 + n <
                    (wordPow [a] n ++ wordPow [b] m ++ wordPow [c] n ++ wordPow [d] m).length
                  rw [hxEq]; simp [wordPow_singleton]; omega
                have hC1 : lhs[x1.length + 1 + n]'hltC = c := by
                  have hg := congrArg (fun l ↦ l[x1.length + 1 + n]?) (show lhs =
                      (x1 ++ [b]) ++ (wordPow [c] r ++ ([d] ++ x3)) by
                    simpa [lhs, List.append_assoc] using hxEq)
                  rw [List.getElem?_eq_getElem hltC,
                    List.getElem?_append_right (by simp),
                    show x1.length + 1 + n - (x1 ++ [b]).length = n by simp,
                    List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                    wordPow_singleton, List.getElem?_replicate] at hg
                  simp only [hgt, ↓reduceIte, Option.some.injEq] at hg
                  exact hg
                rw [hlhs_get] at hC1
                simp only [show ¬ x1.length + 1 + n < n by omega,
                  show ¬ x1.length + 1 + n < n + m by omega,
                  show ¬ x1.length + 1 + n < n + m + n by omega, ↓reduceIte] at hC1
                exact hcd hC1.symm
            rw [hrEq] at hxEq ⊢
            have hx1_eq : x1 = wordPow [a] n ++ wordPow [b] (m - 1) := by
              have hb : wordPow [b] m = wordPow [b] (m - 1) ++ [b] := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ_right]
              have h1 := congrArg (List.take (n + m - 1)) hxEq
              rw [hb] at h1
              have hL : (wordPow [a] n ++ (wordPow [b] (m - 1) ++ [b]) ++ wordPow [c] n ++
                    wordPow [d] m).take (n + m - 1) =
                  wordPow [a] n ++ wordPow [b] (m - 1) := by
                rw [show wordPow [a] n ++ (wordPow [b] (m - 1) ++ [b]) ++ wordPow [c] n ++
                      wordPow [d] m =
                    (wordPow [a] n ++ wordPow [b] (m - 1)) ++
                      ([b] ++ wordPow [c] n ++ wordPow [d] m) by simp [List.append_assoc],
                  show n + m - 1 = (wordPow [a] n ++ wordPow [b] (m - 1)).length by
                    simp [wordPow_singleton]; omega,
                  List.take_left]
              rw [hL, List.append_assoc x1, List.take_append_of_le_length (by omega),
                show x1.take (n + m - 1) = x1 by rw [← hbx1, List.take_length]] at h1
              exact h1.symm
            have hx3_eq : x3 = wordPow [d] (m - 1) := by
              have hb : wordPow [b] m = wordPow [b] (m - 1) ++ [b] := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ_right]
              have hd : wordPow [d] m = [d] ++ wordPow [d] (m - 1) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ]
              have h1 : (wordPow [a] n ++ wordPow [b] (m - 1) ++ [b] ++ wordPow [c] n ++ [d]) ++
                    wordPow [d] (m - 1) =
                  (wordPow [a] n ++ wordPow [b] (m - 1) ++ [b] ++ wordPow [c] n ++ [d]) ++ x3 := by
                rw [hb, hd] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
              exact (List.append_cancel_left h1).symm
            refine mem_langIC34_iff.mpr ⟨n, m + 1, hn, by omega, ?_⟩
            rw [hx1_eq, hx3_eq]
            have hb : wordPow [b] (m + 1) = wordPow [b] (m - 1) ++ [b] ++ [b] := by
              rw [show m + 1 = (m - 1) + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right]
            have hd : wordPow [d] (m + 1) = [d] ++ [d] ++ wordPow [d] (m - 1) := by
              rw [show m + 1 = (m - 1) + 1 + 1 by omega, wordPow_succ, wordPow_succ]
              simp
            rw [hb, hd]; simp [List.append_assoc]
      · intro hw
        rcases mem_langIC34_iff.mp hw with ⟨n, m, hn, hm, rfl⟩
        clear hw
        have hstepN : ∀ n : ℕ, 1 ≤ n →
            wordPow [a] n ++ [b] ++ wordPow [c] n ++ [d] ∈ intLanguage G := by
          intro n' hn'
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'
          clear hn'
          induction r with
          | zero => exact axiom_mem_intLanguage (by simp [G])
          | succ r ih =>
            have hsplit : wordPow [a] (1 + r) ++ [b] ++ wordPow [c] (1 + r) ++ [d] =
                wordPow [a] r ++ ([a] ++ wordPow [b] 1 ++ [c]) ++ (wordPow [c] r ++ [d]) := by
              rw [Nat.add_comm 1 r, wordPow_succ_right [a], wordPow_succ [c], wordPow_one]
              simp [List.append_assoc]
            have hrew : wordPow [a] (1 + (r + 1)) ++ [b] ++ wordPow [c] (1 + (r + 1)) ++ [d] =
                wordPow [a] r ++ [a] ++ ([a] ++ wordPow [b] 1 ++ [c]) ++ [c] ++
                  (wordPow [c] r ++ [d]) := by
              rw [show 1 + (r + 1) = r + 1 + 1 by omega, wordPow_succ_right [a],
                wordPow_succ_right [a], wordPow_succ [c], wordPow_succ [c], wordPow_one]
              simp [List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] r,
              [a] ++ wordPow [b] 1 ++ [c], wordPow [c] r ++ [d], hsplit, p1, by simp [G],
              ⟨1, rfl⟩, ([a], [c]), by simp [p1], rfl⟩)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction r with
        | zero => simpa [wordPow_one] using hstepN n hn
        | succ r ih =>
          have hsplit : wordPow [a] n ++ wordPow [b] (1 + r) ++ wordPow [c] n ++
                wordPow [d] (1 + r) =
              (wordPow [a] n ++ wordPow [b] r) ++ ([b] ++ wordPow [c] n ++ [d]) ++
                wordPow [d] r := by
            rw [Nat.add_comm 1 r, wordPow_succ_right [b], wordPow_succ [d]]
            simp [List.append_assoc]
          have hrew : wordPow [a] n ++ wordPow [b] (1 + (r + 1)) ++ wordPow [c] n ++
                wordPow [d] (1 + (r + 1)) =
              (wordPow [a] n ++ wordPow [b] r) ++ [b] ++ ([b] ++ wordPow [c] n ++ [d]) ++ [d] ++
                wordPow [d] r := by
            rw [show 1 + (r + 1) = r + 1 + 1 by omega, wordPow_succ_right [b],
              wordPow_succ_right [b], wordPow_succ [d], wordPow_succ [d]]
            simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] n ++ wordPow [b] r,
            [b] ++ wordPow [c] n ++ [d], wordPow [d] r, hsplit, p2, by simp [G],
            ⟨n, rfl⟩, ([b], [d]), by simp [p2], rfl⟩)
    · exact ic_mono (slt_subset_slt_of_add_two_le (le_refl 1) (by omega)) h1

/-! ## `IC CIRC \ IC COMM ≠ ∅` -/

/-- `{d^n a b c e^n | n ≥ 0} ∪ {e^n a c b d^n | n ≥ 0} ∈ IC CIRC \ IC COMM`
(Figure 3, `main.tex:1150-1156`). -/
theorem ic_circ_not_comm {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ L : Language α, L ∈ IC CIRC ∧ L ∉ IC COMM := by
  classical
  let V : Finset α := {a, b, c, d, e}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have heV : e ∈ V := by simp [V]
  let L : Language α :=
    {w : List α | (∃ n : ℕ, w = wordPow [d] n ++ [a, b, c] ++ wordPow [e] n) ∨
                  (∃ n : ℕ, w = wordPow [e] n ++ [a, c, b] ++ wordPow [d] n)}
  let S1 : Language α := {w : List α | w = [a, b, c] ∨ w = [b, c, a] ∨ w = [c, a, b]}
  let S2 : Language α := {w : List α | w = [a, c, b] ∨ w = [c, b, a] ∨ w = [b, a, c]}
  let p1 : SelectionPair α := ⟨S1, [([d], [e])]⟩
  let p2 : SelectionPair α := ⟨S2, [([e], [d])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b, c], [a, c, b]]⟩
  have hCirc3 : ∀ (x y z : α), x ∈ V → y ∈ V → z ∈ V →
      IsCircularOn V ({w : List α |
        w = [x, y, z] ∨ w = [y, z, x] ∨ w = [z, x, y]} : Language α) := by
    intro x y z hx hy hz
    have hO : OverAlphabet V ({w : List α | w = [x, y, z] ∨ w = [y, z, x] ∨ w = [z, x, y]} :
        Language α) := overAlphabet_iff.mpr (fun w hw ↦ by
      rcases hw with rfl | rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> first | exact hx | exact hy | exact hz))
    have hFin : ({w : List α | w = [x, y, z] ∨ w = [y, z, x] ∨ w = [z, x, y]} :
        Set (List α)).Finite :=
      (Set.finite_singleton [x, y, z]).union
        ((Set.finite_singleton [y, z, x]).union (Set.finite_singleton [z, x, y]))
    refine isCircularOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hO, isRegular_of_finite hFin⟩,
      fun u v huv ↦ ?_⟩
    have h3 : ∀ (p q r : α), u ++ v = [p, q, r] →
        v ++ u = [p, q, r] ∨ v ++ u = [q, r, p] ∨ v ++ u = [r, p, q] := by
      intro p q r hEq
      cases u with
      | nil => exact Or.inl (by simpa using hEq)
      | cons u1 us =>
        cases us with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
        | cons u2 us2 =>
          cases us2 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr rfl)
          | cons u3 us3 =>
            have hlen := congrArg List.length hEq
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hus : us3 = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hus hv; exact Or.inl (by simpa using hEq)
    rcases huv with h | h | h
    · exact h3 x y z h
    · rcases h3 y z x h with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
    · rcases h3 z x y h with h' | h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  have hS1 : IsCircularOn V S1 := hCirc3 a b c haV hbV hcV
  have hS2 : IsCircularOn V S2 := hCirc3 a c b haV hcV hbV
  have hValid : ValidGrammar CIRC G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> first | exact haV | exact hbV | exact hcV)
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨(isRegularOn_iff.mp (isCircularOn_iff.mp hS1).1).1, mem_circ_iff.mpr ⟨V, hS1⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ heV)⟩
      · refine ⟨(isRegularOn_iff.mp (isCircularOn_iff.mp hS2).1).1, mem_circ_iff.mpr ⟨V, hS2⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ heV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
  -- Helper: `[x, y, z]` occurs in `u^n ++ [p, q, r] ++ v^n` only if `[x, y, z] = [p, q, r]`
  -- (when `p, q, r, u, v` are pairwise distinct).
  have hmatch : ∀ (u v p q r x y z : α),
      u ≠ p → u ≠ q → u ≠ r → v ≠ p → v ≠ q → v ≠ r → p ≠ q → p ≠ r → q ≠ r →
      x ∈ ({p, q, r} : Finset α) → y ∈ ({p, q, r} : Finset α) → z ∈ ({p, q, r} : Finset α) →
      ∀ (n : ℕ) (x1 x3 : List α),
        wordPow [u] n ++ [p, q, r] ++ wordPow [v] n = x1 ++ [x, y, z] ++ x3 →
        x1 = wordPow [u] n ∧ x3 = wordPow [v] n ∧ x = p ∧ y = q ∧ z = r := by
    intro u v p q r x y z hup huq hur hvp hvq hvr hpq hpr hqr hx hy hz n x1 x3 hEq
    have hlt0 : x1.length < (wordPow [u] n ++ [p, q, r] ++ wordPow [v] n).length := by
      rw [hEq]; simp
    have hlt1 : x1.length + 1 < (wordPow [u] n ++ [p, q, r] ++ wordPow [v] n).length := by
      rw [hEq]; simp
    have hlt2 : x1.length + 2 < (wordPow [u] n ++ [p, q, r] ++ wordPow [v] n).length := by
      rw [hEq]; simp
    have hget : ∀ k (hk : k < 3) (hlt : x1.length + k <
          (wordPow [u] n ++ [p, q, r] ++ wordPow [v] n).length),
        (wordPow [u] n ++ [p, q, r] ++ wordPow [v] n)[x1.length + k]'hlt =
          ([x, y, z])[k]'(by simp; omega) := by
      intro k hk hlt
      have hg := congrArg (fun l ↦ l[x1.length + k]?)
        (show wordPow [u] n ++ [p, q, r] ++ wordPow [v] n = x1 ++ ([x, y, z] ++ x3) by
          simpa [List.append_assoc] using hEq)
      rw [List.getElem?_eq_getElem hlt, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hg
      exact hg
    have hne_u : x ≠ u ∧ y ≠ u ∧ z ≠ u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      refine ⟨?_, ?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;>
          first | exact hup.symm | exact huq.symm | exact hur.symm
      · rcases hy with rfl | rfl | rfl <;>
          first | exact hup.symm | exact huq.symm | exact hur.symm
      · rcases hz with rfl | rfl | rfl <;>
          first | exact hup.symm | exact huq.symm | exact hur.symm
    have hne_v : x ≠ v ∧ y ≠ v ∧ z ≠ v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      refine ⟨?_, ?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;>
          first | exact hvp.symm | exact hvq.symm | exact hvr.symm
      · rcases hy with rfl | rfl | rfl <;>
          first | exact hvp.symm | exact hvq.symm | exact hvr.symm
      · rcases hz with rfl | rfl | rfl <;>
          first | exact hvp.symm | exact hvq.symm | exact hvr.symm
    have hx1n : x1.length = n := by
      by_contra hne
      rcases Nat.lt_or_gt.mp hne with hlt | hgt
      · have h0 := hget 0 (by omega) (by simpa using hlt0)
        rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
          List.getElem_append_left (by simp [wordPow_singleton]; omega)] at h0
        simp only [wordPow_singleton, List.getElem_replicate] at h0
        exact hne_u.1 h0.symm
      · have h2 := hget 2 (by omega) hlt2
        rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at h2
        simp only [wordPow_singleton, List.getElem_replicate] at h2
        exact hne_v.2.2 h2.symm
    have h1Eq : x1 = wordPow [u] n := by
      have htk := congrArg (List.take n) hEq
      have hlen_u : (wordPow [u] n).length = n := by simp [wordPow_singleton]
      rw [List.append_assoc (wordPow [u] n),
        List.take_append_of_le_length (by omega),
        show (wordPow [u] n).take n = wordPow [u] n by
          nth_rw 1 [← hlen_u]; exact List.take_length,
        List.append_assoc x1, List.take_append_of_le_length (by omega),
        show x1.take n = x1 by rw [← hx1n, List.take_length]] at htk
      exact htk.symm
    have hpx : x = p := by
      have h0 := hget 0 (by omega) (by simpa using hlt0)
      rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_right (by simp [wordPow_singleton]; omega)] at h0
      simpa [hx1n, wordPow_singleton] using h0.symm
    have hqy : y = q := by
      have h1 := hget 1 (by omega) hlt1
      rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_right (by simp [wordPow_singleton]; omega)] at h1
      simpa [hx1n, wordPow_singleton] using h1.symm
    have hrz : z = r := by
      have h2 := hget 2 (by omega) hlt2
      rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_right (by simp [wordPow_singleton]; omega)] at h2
      simpa [hx1n, wordPow_singleton] using h2.symm
    have h3Eq : x3 = wordPow [v] n := by
      rw [h1Eq, hpx, hqy, hrz] at hEq
      exact (List.append_cancel_left hEq).symm
    exact ⟨h1Eq, h3Eq, hpx, hqy, hrz⟩
  refine ⟨L, mem_ic_iff.mpr ⟨G, hValid, ?_⟩, ?_⟩
  · ext w
    constructor
    · apply intLanguage_induction
      · intro x hx
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨0, by simp [wordPow_zero]⟩
        · exact Or.inr ⟨0, by simp [wordPow_zero]⟩
      · intro x y _ hxL hstep
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · rcases hx2S with rfl | rfl | rfl
            · obtain ⟨rfl, rfl, _, _, _⟩ := hmatch d e a b c a b c had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              refine Or.inl ⟨n + 1, ?_⟩
              rw [wordPow_succ_right [d], wordPow_succ [e]]; simp [List.append_assoc]
            · obtain ⟨_, _, hba, _, _⟩ := hmatch d e a b c b c a had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              exact False.elim (hab hba.symm)
            · obtain ⟨_, _, hca, _, _⟩ := hmatch d e a b c c a b had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              exact False.elim (hac hca.symm)
          · rcases hx2S with rfl | rfl | rfl
            · obtain ⟨_, _, _, hbc', _⟩ := hmatch e d a c b a b c hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              exact False.elim (hbc hbc')
            · obtain ⟨_, _, hba, _, _⟩ := hmatch e d a c b b c a hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              exact False.elim (hab hba.symm)
            · obtain ⟨_, _, hca, _, _⟩ := hmatch e d a c b c a b hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              exact False.elim (hac hca.symm)
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · rcases hx2S with rfl | rfl | rfl
            · obtain ⟨_, _, _, hcb', _⟩ := hmatch d e a b c a c b had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              exact False.elim (hbc hcb'.symm)
            · obtain ⟨_, _, hca, _, _⟩ := hmatch d e a b c c b a had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              exact False.elim (hac hca.symm)
            · obtain ⟨_, _, hba, _, _⟩ := hmatch d e a b c b a c had.symm hbd.symm hcd.symm
                hae.symm hbe.symm hce.symm hab hac hbc (by simp) (by simp) (by simp) n x1 x3 hxEq
              exact False.elim (hab hba.symm)
          · rcases hx2S with rfl | rfl | rfl
            · obtain ⟨rfl, rfl, _, _, _⟩ := hmatch e d a c b a c b hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              refine Or.inr ⟨n + 1, ?_⟩
              rw [wordPow_succ_right [e], wordPow_succ [d]]; simp [List.append_assoc]
            · obtain ⟨_, _, hca, _, _⟩ := hmatch e d a c b c b a hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              exact False.elim (hac hca.symm)
            · obtain ⟨_, _, hba, _, _⟩ := hmatch e d a c b b a c hae.symm hce.symm hbe.symm
                had.symm hcd.symm hbd.symm hac hab hbc.symm (by simp) (by simp) (by simp)
                n x1 x3 hxEq
              exact False.elim (hab hba.symm)
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · induction n with
        | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
        | succ n ih =>
          have hrew : wordPow [d] (n + 1) ++ [a, b, c] ++ wordPow [e] (n + 1) =
              wordPow [d] n ++ [d] ++ [a, b, c] ++ [e] ++ wordPow [e] n := by
            rw [wordPow_succ_right [d], wordPow_succ [e]]; simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [d] n, [a, b, c],
            wordPow [e] n, rfl, p1, by simp [G], Or.inl rfl, ([d], [e]), by simp [p1], rfl⟩)
      · induction n with
        | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
        | succ n ih =>
          have hrew : wordPow [e] (n + 1) ++ [a, c, b] ++ wordPow [d] (n + 1) =
              wordPow [e] n ++ [e] ++ [a, c, b] ++ [d] ++ wordPow [d] n := by
            rw [wordPow_succ_right [e], wordPow_succ [d]]; simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [e] n, [a, c, b],
            wordPow [d] n, rfl, p2, by simp [G], Or.inl rfl, ([e], [d]), by simp [p2], rfl⟩)
  · -- `L ∉ IC COMM`
    intro hComm
    rw [mem_ic_iff] at hComm
    rcases hComm with ⟨G', hValid', hEq'⟩
    rw [validGrammar_iff] at hValid'
    let M : ℕ := grammarMaxSize G' + 2
    let w : List α := wordPow [d] M ++ [a, b, c] ++ wordPow [e] M
    have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ Or.inl ⟨M, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hperm := (isCommutativeOn_iff.mp (mem_comm_iff.mp (hValid'.2 p hp).2.1).choose_spec).2
    have hxL : x ∈ L := hEq' ▸ hxG'
    have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
      have h1 := congrArg (List.count z) hwx
      have h2 := congrArg (List.count z) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hca_w : w.count a = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, had.symm, hab.symm, hac.symm, hae.symm]
    have hcb_w : w.count b = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hbd.symm, hab, hbc.symm, hbe.symm]
    have hcc_w : w.count c = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hcd.symm, hac, hbc, hce.symm]
    have hcd_w : w.count d = M := by
      simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd, hde.symm]
    have hce_w : w.count e = M := by
      simp [w, wordPow_singleton, List.count_replicate, hde, hae, hbe, hce]
    have hcnt_x : x.count a = 1 ∧ x.count b = 1 ∧ x.count c = 1 ∧ x.count d = x.count e := by
      rcases hxL with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨by simp [wordPow_singleton, List.count_replicate, had.symm, hab.symm, hac.symm,
            hae.symm],
          by simp [wordPow_singleton, List.count_replicate, hbd.symm, hab, hbc.symm, hbe.symm],
          by simp [wordPow_singleton, List.count_replicate, hcd.symm, hac, hbc, hce.symm],
          by simp [wordPow_singleton, List.count_replicate, had, hbd, hcd, hde.symm, hde, hae, hbe,
            hce]⟩
      · exact ⟨by simp [wordPow_singleton, List.count_replicate, hae.symm, hac.symm, hab.symm,
            had.symm],
          by simp [wordPow_singleton, List.count_replicate, hbe.symm, hab, hbc.symm, hbd.symm],
          by simp [wordPow_singleton, List.count_replicate, hce.symm, hac, hbc, hcd.symm],
          by simp [wordPow_singleton, List.count_replicate, had, hbd, hcd, hde.symm, hde, hae, hbe,
            hce]⟩
    have ha_not : a ∉ ctx.1 ∧ a ∉ ctx.2 :=
      ⟨List.count_eq_zero.mp (by have := hcnt a; omega),
       List.count_eq_zero.mp (by have := hcnt a; omega)⟩
    have hb_not : b ∉ ctx.1 ∧ b ∉ ctx.2 :=
      ⟨List.count_eq_zero.mp (by have := hcnt b; omega),
       List.count_eq_zero.mp (by have := hcnt b; omega)⟩
    have hc_not : c ∉ ctx.1 ∧ c ∉ ctx.2 :=
      ⟨List.count_eq_zero.mp (by have := hcnt c; omega),
       List.count_eq_zero.mp (by have := hcnt c; omega)⟩
    have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
      have h1 := congrArg List.length hwx
      have h2 := congrArg List.length hxEq
      simp only [List.length_append] at h1 h2 ⊢; omega
    have hde_in : d ∈ ctx.1 ++ ctx.2 ∧ e ∈ ctx.1 ++ ctx.2 := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
      have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
      simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        wordPow_singleton, List.mem_replicate] at hzw
      rcases hzw with (⟨_, hzd⟩ | hza | hzb | hzc) | ⟨_, hze⟩
      · rw [hzd] at hz
        exact ⟨hz, List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt d; have := hcnt e; omega)⟩
      · rw [hza] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (ha_not.1 h)
        · exact False.elim (ha_not.2 h)
      · rw [hzb] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (hb_not.1 h)
        · exact False.elim (hb_not.2 h)
      · rw [hzc] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (hc_not.1 h)
        · exact False.elim (hc_not.2 h)
      · rw [hze] at hz
        exact ⟨List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt d; have := hcnt e; omega), hz⟩
    have hw_get : ∀ i (hi : i < w.length),
        w[i]'hi = if i < M then d else if i = M then a else if i = M + 1 then b else
          if i = M + 2 then c else e := by
      intro i hi
      simp only [w, wordPow_singleton]
      by_cases h1 : i < M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [h1]
      · by_cases h2 : i = M
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h2]
        · by_cases h3 : i = M + 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [h3]
          · by_cases h4 : i = M + 2
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp [h4]
            · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3, h4]
    have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → i < M := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · omega
      · exact False.elim (had hwi)
      · exact False.elim (hbd hwi)
      · exact False.elim (hcd hwi)
      · exact False.elim (hde hwi.symm)
    have hloc_e : ∀ i (hi : i < w.length), w[i]'hi = e → M + 3 ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hde hwi)
      · exact False.elim (hae hwi)
      · exact False.elim (hbe hwi)
      · exact False.elim (hce hwi)
      · omega
    have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
    have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
    have hnb1 : ¬ (d ∈ ctx.1 ∧ e ∈ ctx.1) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      have hlt1 : x1.length + i1 < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hlt2 : x1.length + i2 < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hw1 : w[x1.length + i1]'hlt1 = d := by
        have hg := congrArg (fun l ↦ l[x1.length + i1]?) hwx1
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        exact hg.trans hi1Eq
      have hw2 : w[x1.length + i2]'hlt2 = e := by
        have hg := congrArg (fun l ↦ l[x1.length + i2]?) hwx1
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
          Option.some.injEq] at hg
        exact hg.trans hi2Eq
      have := hloc_d _ hlt1 hw1; have := hloc_e _ hlt2 hw2
      have ha_idx : M - x1.length < ctx.1.length := by omega
      have hltM : M < w.length := by simp [w, wordPow_singleton]
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : x1.length ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not.1 (hg ▸ List.getElem_mem ha_idx)
    have hnb2 : ¬ (d ∈ ctx.2 ∧ e ∈ ctx.2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hlt1 : off + i1 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hlt2 : off + i2 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hw1 : w[off + i1]'hlt1 = d := by
        have hg := congrArg (fun l ↦ l[off + i1]?) hwx2
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        exact hg.trans hi1Eq
      have hw2 : w[off + i2]'hlt2 = e := by
        have hg := congrArg (fun l ↦ l[off + i2]?) hwx2
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
          Option.some.injEq] at hg
        exact hg.trans hi2Eq
      have := hloc_d _ hlt1 hw1; have := hloc_e _ hlt2 hw2
      have ha_idx : M - off < ctx.2.length := by omega
      have hltM : M < w.length := by simp [w, wordPow_singleton]
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx2
      rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : off ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not.2 (hg ▸ List.getElem_mem ha_idx)
    have hd1 : d ∈ ctx.1 := by
      rcases List.mem_append.mp hde_in.1 with h1 | h1
      · exact h1
      · rcases List.mem_append.mp hde_in.2 with h2 | h2
        · obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp h2
          obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp h1
          have hltE : x1.length + ie < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hltD : (x1 ++ ctx.1 ++ x2).length + id' < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hwe : w[x1.length + ie]'hltE = e := by
            have hg := congrArg (fun l ↦ l[x1.length + ie]?) hwx1
            rw [List.getElem?_eq_getElem hltE, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hie, List.getElem?_eq_getElem hie,
              Option.some.injEq] at hg
            exact hg.trans hieEq
          have hwd : w[(x1 ++ ctx.1 ++ x2).length + id']'hltD = d := by
            have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + id']?) hwx2
            rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hid',
              List.getElem?_eq_getElem hid', Option.some.injEq] at hg
            exact hg.trans hid'Eq
          have hd_lt := hloc_d _ hltD hwd
          have he_ge := hloc_e _ hltE hwe
          simp only [List.length_append] at hd_lt; omega
        · exact False.elim (hnb2 ⟨h1, h2⟩)
    have he2 : e ∈ ctx.2 := by
      rcases List.mem_append.mp hde_in.2 with h2 | h2
      · exact False.elim (hnb1 ⟨hd1, h2⟩)
      · exact h2
    have h1le : (x1 ++ ctx.1).length ≤ M := by
      obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd1
      have hltd : x1.length + id' < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hwd : w[x1.length + id']'hltd = d := by
        have hg := congrArg (fun l ↦ l[x1.length + id']?) hwx1
        rw [List.getElem?_eq_getElem hltd, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
          Option.some.injEq] at hg
        exact hg.trans hid'Eq
      have := hloc_d _ hltd hwd
      by_contra hgtM
      have ha_idx : M - x1.length < ctx.1.length := by simp only [List.length_append] at hgtM; omega
      have hltM : M < w.length := by simp [w, wordPow_singleton]
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : x1.length ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not.1 (hg ▸ List.getElem_mem ha_idx)
    have h2ge : M + 3 ≤ (x1 ++ ctx.1 ++ x2).length := by
      obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hlte : off + ie < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hwe : w[off + ie]'hlte = e := by
        have hg := congrArg (fun l ↦ l[off + ie]?) hwx2
        rw [List.getElem?_eq_getElem hlte, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hie, List.getElem?_eq_getElem hie,
          Option.some.injEq] at hg
        exact hg.trans hieEq
      have := hloc_e _ hlte hwe
      by_contra hltC
      have hc_idx : M + 2 - off < ctx.2.length := by omega
      have hltC' : M + 2 < w.length := by simp [w, wordPow_singleton]
      have hwc : w[M + 2]'hltC' = c := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M + 2]?) hwx2
      rw [List.getElem?_eq_getElem hltC', hwc, List.getElem?_append_right (by omega : off ≤ M + 2),
        List.getElem?_append_left hc_idx, List.getElem?_eq_getElem hc_idx, Option.some.injEq] at hg
      exact hc_not.2 (hg ▸ List.getElem_mem hc_idx)
    let p0 := M - (x1 ++ ctx.1).length
    let q0 := (x1 ++ ctx.1 ++ x2).length - (M + 3)
    have hp0M : p0 ≤ M := by simp only [p0]; omega
    have hq0M : q0 ≤ M := by
      have hlenAll := congrArg List.length hwx
      have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
      rw [hwl] at hlenAll; simp only [q0, List.length_append] at hlenAll ⊢; omega
    have hx2Eq : x2 = wordPow [d] p0 ++ [a, b, c] ++ wordPow [e] q0 := by
      have hlen2 : x2.length = p0 + 3 + q0 := by
        simp only [p0, q0, List.length_append] at h1le h2ge ⊢; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]; omega
      · intro i hi1 _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
          (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        rw [← hg, hw_get]
        have hMp : x1.length + ctx.1.length + p0 = M := by
          simp only [p0, List.length_append] at h1le ⊢; omega
        simp only [wordPow_singleton, List.length_append]
        by_cases h1 : i < p0
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
          simp only [show x1.length + ctx.1.length + i < M by omega, ↓reduceIte]
        · by_cases h2 : i = p0
          · subst h2
            rw [List.getElem_append_left (by simp),
              List.getElem_append_right (by simp), hMp]
            simp
          · by_cases h3 : i = p0 + 1
            · subst h3
              rw [List.getElem_append_left (by simp),
                List.getElem_append_right (by simp),
                show x1.length + ctx.1.length + (p0 + 1) = M + 1 by omega]
              simp [show p0 + 1 - p0 = 1 by omega]
            · by_cases h4 : i = p0 + 2
              · subst h4
                rw [List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp),
                  show x1.length + ctx.1.length + (p0 + 2) = M + 2 by omega]
                simp [show p0 + 2 - p0 = 2 by omega]
              · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                simp only [show ¬ x1.length + ctx.1.length + i < M by omega,
                  show x1.length + ctx.1.length + i ≠ M by omega,
                  show x1.length + ctx.1.length + i ≠ M + 1 by omega,
                  show x1.length + ctx.1.length + i ≠ M + 2 by omega, ↓reduceIte]
    let y2 : List α := wordPow [e] q0 ++ [a, c, b] ++ wordPow [d] p0
    have hy2Perm : x2.Perm y2 := by
      rw [hx2Eq]
      have hmid : ([a, b, c] : List α).Perm [a, c, b] :=
        List.Perm.cons a (List.Perm.swap c b [])
      have h1 : (wordPow [d] p0 ++ [a, b, c] ++ wordPow [e] q0).Perm
          (wordPow [e] q0 ++ (wordPow [d] p0 ++ [a, b, c])) := List.perm_append_comm
      have h2 : (wordPow [d] p0 ++ [a, b, c]).Perm ([a, b, c] ++ wordPow [d] p0) :=
        List.perm_append_comm
      have h3 : ([a, b, c] ++ wordPow [d] p0).Perm ([a, c, b] ++ wordPow [d] p0) :=
        hmid.append_right _
      have h4 := h1.trans ((h2.trans h3).append_left (wordPow [e] q0))
      simpa [y2, List.append_assoc] using h4
    have hy2S : y2 ∈ p.selection := hperm x2 y2 hy2Perm hx2S
    let z1 := wordPow [e] (M - q0)
    let z3 := wordPow [d] (M - p0)
    have hzG' : z1 ++ y2 ++ z3 ∈ intLanguage G' := by
      rw [hEq']
      refine Or.inr ⟨M, ?_⟩
      have hE : wordPow [e] (M - q0) ++ wordPow [e] q0 = wordPow [e] M := by
        rw [← wordPow_add]; congr 1; omega
      have hD : wordPow [d] p0 ++ wordPow [d] (M - p0) = wordPow [d] M := by
        rw [← wordPow_add]; congr 1; omega
      simp only [z1, y2, z3]
      calc wordPow [e] (M - q0) ++ (wordPow [e] q0 ++ [a, c, b] ++ wordPow [d] p0) ++
              wordPow [d] (M - p0)
          = (wordPow [e] (M - q0) ++ wordPow [e] q0) ++ [a, c, b] ++
              (wordPow [d] p0 ++ wordPow [d] (M - p0)) := by simp [List.append_assoc]
        _ = wordPow [e] M ++ [a, c, b] ++ wordPow [d] M := by rw [hE, hD]
    let bad := z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ z3
    have hbadL : bad ∈ L := by
      rw [← hEq']
      exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, y2, z3, rfl, p, hp, hy2S,
        ctx, hctx, rfl⟩)
    -- `bad` has `c` before `b` AND `d ∈ ctx.1` before `a`, impossible in both branches of `L`!
    rcases hbadL with ⟨r, hbadEq⟩ | ⟨r, hbadEq⟩
    · -- Branch 1: `bad = d^r a b c e^r`, yet `c` precedes `b` in `bad`!
      let posC := (z1 ++ ctx.1 ++ wordPow [e] q0).length + 1
      let posB := (z1 ++ ctx.1 ++ wordPow [e] q0).length + 2
      have hltC : posC < (wordPow [d] r ++ [a, b, c] ++ wordPow [e] r).length := by
        rw [← hbadEq]; simp only [posC, bad, y2, List.length_append, List.length_cons,
          List.length_nil]; omega
      have hltB : posB < (wordPow [d] r ++ [a, b, c] ++ wordPow [e] r).length := by
        rw [← hbadEq]; simp only [posB, bad, y2, List.length_append, List.length_cons,
          List.length_nil]; omega
      have hgetC : (wordPow [d] r ++ [a, b, c] ++ wordPow [e] r)[posC]'hltC = c := by
        have hg := congrArg (fun l ↦ l[posC]?)
          (show wordPow [d] r ++ [a, b, c] ++ wordPow [e] r =
            (z1 ++ ctx.1 ++ wordPow [e] q0) ++ (a :: c :: b :: (wordPow [d] p0 ++ ctx.2 ++ z3)) by
          simpa [bad, y2, List.append_assoc] using hbadEq.symm)
        rw [List.getElem?_eq_getElem hltC, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hg
        exact hg
      have hgetB : (wordPow [d] r ++ [a, b, c] ++ wordPow [e] r)[posB]'hltB = b := by
        have hg := congrArg (fun l ↦ l[posB]?)
          (show wordPow [d] r ++ [a, b, c] ++ wordPow [e] r =
            (z1 ++ ctx.1 ++ wordPow [e] q0) ++ (a :: c :: b :: (wordPow [d] p0 ++ ctx.2 ++ z3)) by
          simpa [bad, y2, List.append_assoc] using hbadEq.symm)
        rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg
      have hposC_eq : posC = r + 2 := by
        by_contra hne
        by_cases h1 : posC < r
        · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
            List.getElem_append_left (by simp [wordPow_singleton]; omega)] at hgetC
          simp only [wordPow_singleton, List.getElem_replicate] at hgetC
          exact hcd hgetC.symm
        · by_cases h2 : posC = r
          · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
              List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetC
            simp only [wordPow_singleton, List.length_replicate, h2, Nat.sub_self,
              List.getElem_cons_zero] at hgetC
            exact hac hgetC
          · by_cases h3 : posC = r + 1
            · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetC
              simp only [wordPow_singleton, List.length_replicate, h3,
                show r + 1 - r = 1 by omega, List.getElem_cons_succ,
                List.getElem_cons_zero] at hgetC
              exact hbc hgetC
            · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetC
              simp only [wordPow_singleton, List.getElem_replicate] at hgetC
              exact hce hgetC.symm
      rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetB
      simp only [wordPow_singleton, List.getElem_replicate] at hgetB
      exact hbe hgetB.symm
    · -- Branch 2: `bad = e^r a c b d^r`, yet `d ∈ ctx.1` precedes `a` in `bad`!
      obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd1
      let posD := z1.length + id'
      let posA := (z1 ++ ctx.1 ++ wordPow [e] q0).length
      have hltD : posD < (wordPow [e] r ++ [a, c, b] ++ wordPow [d] r).length := by
        rw [← hbadEq]; simp only [posD, bad, List.length_append]; omega
      have hltA : posA < (wordPow [e] r ++ [a, c, b] ++ wordPow [d] r).length := by
        rw [← hbadEq]; simp only [posA, bad, y2, List.length_append, List.length_cons,
          List.length_nil]; omega
      have hgetD : (wordPow [e] r ++ [a, c, b] ++ wordPow [d] r)[posD]'hltD = d := by
        have hg := congrArg (fun l ↦ l[posD]?)
          (show wordPow [e] r ++ [a, c, b] ++ wordPow [d] r =
            z1 ++ (ctx.1 ++ (y2 ++ ctx.2 ++ z3)) by
            simpa [bad, List.append_assoc] using hbadEq.symm)
        rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
          Option.some.injEq] at hg
        exact hg.trans hid'Eq
      have hgetA : (wordPow [e] r ++ [a, c, b] ++ wordPow [d] r)[posA]'hltA = a := by
        have hg := congrArg (fun l ↦ l[posA]?)
          (show wordPow [e] r ++ [a, c, b] ++ wordPow [d] r =
            (z1 ++ ctx.1 ++ wordPow [e] q0) ++ (a :: c :: b :: (wordPow [d] p0 ++ ctx.2 ++ z3)) by
          simpa [bad, y2, List.append_assoc] using hbadEq.symm)
        rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg
      have hA_eq : posA = r := by
        by_contra hne
        by_cases h1 : posA < r
        · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
            List.getElem_append_left (by simp [wordPow_singleton]; omega)] at hgetA
          simp only [wordPow_singleton, List.getElem_replicate] at hgetA
          exact hae hgetA.symm
        · by_cases h2 : posA = r + 1
          · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
              List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetA
            simp only [wordPow_singleton, List.length_replicate, h2,
              show r + 1 - r = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero] at hgetA
            exact hac hgetA.symm
          · by_cases h3 : posA = r + 2
            · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetA
              simp only [wordPow_singleton, List.length_replicate, h3,
                show r + 2 - r = 2 by omega, List.getElem_cons_succ,
                List.getElem_cons_zero] at hgetA
              exact hab hgetA.symm
            · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hgetA
              simp only [wordPow_singleton, List.getElem_replicate] at hgetA
              exact had hgetA.symm
      have hDA : posD < r := by simp only [posD, posA, List.length_append] at hA_eq ⊢; omega
      rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
        List.getElem_append_left (by simp [wordPow_singleton]; omega)] at hgetD
      simp only [wordPow_singleton, List.getElem_replicate] at hgetD
      exact hde hgetD.symm


end Papers.arxiv_2208_14725
