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
import Papers.arxiv_2208_14725.SubregularInclusions


/-!
# Internal Contextual Grammars: Lower Hierarchy Separations (Figure 3, Part C)

This module proves lower-hierarchy separations needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1117-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `ic_comb_not_circ`: `∃ L, L ∈ IC COMB ∧ L ∉ IC CIRC`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

private theorem takeWhile_ne_append_of_mem {b : α} [DecidableEq α] :
    ∀ {u v : List α}, b ∈ u → (u ++ v).takeWhile (· ≠ b) = u.takeWhile (· ≠ b)
  | [], _, h => by simp at h
  | x :: xs, v, h => by
    simp only [List.cons_append, List.takeWhile_cons]
    by_cases hxb : x = b
    · simp [hxb]
    · have hb' : b ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxb)
      have hne : decide (x ≠ b) = true := by simp [hxb]
      simp only [hne, ↓reduceIte, takeWhile_ne_append_of_mem hb']

private theorem takeWhile_ne_split {b : α} [DecidableEq α] :
    ∀ w : List α, b ∈ w →
      w = w.takeWhile (· ≠ b) ++ [b] ++ w.drop ((w.takeWhile (· ≠ b)).length + 1)
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hxb : x = b
    · subst hxb; simp
    · have hb' : b ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxb)
      have hne : decide (x ≠ b) = true := by simp [hxb]
      simp only [List.takeWhile_cons, hne, ↓reduceIte, List.length_cons,
        Nat.succ_add, List.drop_succ_cons, List.cons_append]
      congr 1; exact takeWhile_ne_split xs hb'

/-! ## `IC COMB \ IC CIRC ≠ ∅` -/

/-- There exists a language in `IC COMB \ IC CIRC`
(`DasManTru12b`, Figure 3, `main.tex:1033, 1149`). -/
theorem ic_comb_not_circ {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Language α, L ∈ IC COMB ∧ L ∉ IC CIRC := by
  classical
  let V : Finset α := {a, b, c}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  let S : Language α :=
    {w : List α | ∃ u ∈ alphabetStar ({a, b} : Finset α), ∃ x ∈ ({b} : Finset α), w = u ++ [x]}
  let p0 : SelectionPair α := ⟨S, [([c], [c])]⟩
  let G : ContextualGrammar α := ⟨V, [p0], [[a, b], [b, a]]⟩
  have hValid : ValidGrammar COMB G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> first | exact haV | exact hbV)
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
          rcases hw with ⟨u, hu, x, hx, rfl⟩
          exact append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              have := mem_alphabetStar.mp hu z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> first | exact haV | exact hbV),
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz
              rw [hz, Finset.mem_singleton.mp hx]; exact hbV)⟩),
        mem_comb_iff.mpr ⟨{a, b}, isCombinationalOn_iff.mpr ⟨{b}, by simp, rfl⟩⟩,
        fun ctx hctx ↦ ?_⟩
      simp only [p0, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV)⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  -- Invariant: `count a = 1`, `count b = 1`, `count c` before `b` = `count c` after `b`,
  -- and if `b` precedes `a` then `a` is the last element of `w` (`w.getLast? = some a`).
  have hInv : ∀ w ∈ intLanguage G,
      w.count a = 1 ∧ w.count b = 1 ∧
      (w.takeWhile (· ≠ b)).count c = (w.drop ((w.takeWhile (· ≠ b)).length + 1)).count c ∧
      (∀ i j (hi : i < w.length) (hj : j < w.length),
        w[i]'hi = b → w[j]'hj = a → i < j → w.getLast? = some a) := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨by simp [hab.symm], by simp [hab], by simp [hab, hac],
          fun i j hi hj hbi haj hij ↦ ?_⟩
        have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi hj; omega
        subst hi0
        simp only [List.getElem_cons_zero] at hbi
        exact False.elim (hab hbi)
      · exact ⟨by simp [hab.symm], by simp [hab], by simp [hac], fun _ _ _ _ _ _ _ ↦ rfl⟩
    · intro x y _ hxI hstep
      rcases hxI with ⟨hax, hbx, hbal, hlast⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      simp only [p0, List.mem_singleton] at hctx; subst hctx
      rcases hx2S with ⟨u, _, e, he, rfl⟩
      have heb : e = b := Finset.mem_singleton.mp he
      rw [heb] at hxEq ⊢
      clear heb he e
      have hb_not1u : b ∉ x1 ++ u := by
        have h1 := congrArg (List.count b) hxEq
        rw [hbx] at h1; simp only [List.count_append, List.count_singleton, beq_self_eq_true,
          ↓reduceIte] at h1
        exact List.count_eq_zero.mp (by rw [List.count_append]; omega)
      have hb_not3 : b ∉ x3 := by
        have h1 := congrArg (List.count b) hxEq
        rw [hbx] at h1; simp only [List.count_append, List.count_singleton, beq_self_eq_true,
          ↓reduceIte] at h1
        exact List.count_eq_zero.mp (by omega)
      have htw_x : x.takeWhile (· ≠ b) = x1 ++ u := by
        have hrew : x = (x1 ++ u) ++ [b] ++ x3 := by simpa [List.append_assoc] using hxEq
        rw [hrew, List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
          simp only [decide_eq_true_eq]; exact fun h ↦ hb_not1u (h ▸ hz))]
        simp
      have htw_y : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3).takeWhile (· ≠ b) = x1 ++ [c] ++ u := by
        have hrew : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3 =
            (x1 ++ [c] ++ u) ++ ([b] ++ [c] ++ x3) := by simp [List.append_assoc]
        rw [hrew, List.takeWhile_append_of_pos (fun z hz ↦ by
          simp only [decide_eq_true_eq]
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (h | rfl) | h
          · exact fun h' ↦ hb_not1u (List.mem_append_left u (h' ▸ h))
          · exact hbc.symm
          · exact fun h' ↦ hb_not1u (List.mem_append_right x1 (h' ▸ h)))]
        simp
      have hdrop_x : x.drop ((x.takeWhile (· ≠ b)).length + 1) = x3 := by
        have hrew : x = (x1 ++ u ++ [b]) ++ x3 := by simpa [List.append_assoc] using hxEq
        rw [htw_x, hrew, List.drop_append]
        rw [List.drop_eq_nil_of_le (by
            simp only [List.length_append, List.length_singleton]; omega), List.nil_append]
        simp
      have hdrop_y : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3).drop
            (((x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3).takeWhile (· ≠ b)).length + 1) =
          [c] ++ x3 := by
        have hrew : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3 =
            (x1 ++ [c] ++ u ++ [b]) ++ ([c] ++ x3) := by simp [List.append_assoc]
        rw [htw_y, hrew, List.drop_append]
        rw [List.drop_eq_nil_of_le (by
            simp only [List.length_append, List.length_singleton]; omega), List.nil_append]
        simp
      have hcnt : ∀ z : α, (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3).count z =
          x.count z + (if c = z then 2 else 0) := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq
        by_cases hcz : c = z
        · subst hcz; simp only [List.count_append, List.count_singleton, beq_self_eq_true,
            ↓reduceIte] at h1 ⊢; omega
        · simp only [List.count_append, List.count_singleton, beq_iff_eq, hcz, ↓reduceIte] at h1 ⊢
          omega
      refine ⟨by rw [hcnt a]; simpa [hac.symm] using hax,
        by rw [hcnt b]; simpa [hbc.symm] using hbx,
        by rw [hdrop_y, htw_y]; rw [hdrop_x, htw_x] at hbal
           simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
             at hbal ⊢
           omega,
        fun i j hi hj hbi haj hij ↦ ?_⟩
      have hx3ne : x3 ≠ [] := by
        intro h3
        subst h3
        have hlt_b : (x1 ++ [c] ++ u).length <
            (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ []).length := by simp
        have hiEq : i = (x1 ++ [c] ++ u).length := by
          by_contra hne
          have h1 : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [])[i]'hi ≠ b := by
            have hrew : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [] =
                (x1 ++ [c] ++ u) ++ ([b] ++ [c]) := by simp [List.append_assoc]
            rcases Nat.lt_or_gt.mp hne with hlt | hgt
            · have hm : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [])[i]'hi ∈ x1 ++ [c] ++ u := by
                have hg := congrArg (fun l ↦ l[i]?) hrew
                rw [List.getElem?_eq_getElem hi, List.getElem?_append_left hlt,
                  List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
                exact hg ▸ List.getElem_mem hlt
              intro hEq; rw [hEq] at hm
              simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with (h | h) | h
              · exact hb_not1u (List.mem_append_left u h)
              · exact hbc h
              · exact hb_not1u (List.mem_append_right x1 h)
            · have hC : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [])[i]'hi = c := by
                have hiLast : i = (x1 ++ [c] ++ u).length + 1 := by simp at hi hgt ⊢; omega
                have hrew2 : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [] =
                    (x1 ++ [c] ++ u ++ [b]) ++ [c] := by simp [List.append_assoc]
                have hg := congrArg (fun l ↦ l[i]?) hrew2
                rw [List.getElem?_eq_getElem hi,
                  List.getElem?_append_right (by
                    simp only [List.length_append, List.length_singleton] at hiLast ⊢; omega),
                  show i - (x1 ++ [c] ++ u ++ [b]).length = 0 by
                    simp only [List.length_append, List.length_singleton] at hiLast ⊢; omega,
                  List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              intro hEq; exact hbc (hEq.symm.trans hC)
          exact h1 hbi
        have hjC : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [])[j]'hj = c := by
          have hjLast : j = (x1 ++ [c] ++ u).length + 1 := by simp at hj hiEq hij ⊢; omega
          have hrew : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ [] =
              (x1 ++ [c] ++ u ++ [b]) ++ [c] := by simp [List.append_assoc]
          have hg := congrArg (fun l ↦ l[j]?) hrew
          rw [List.getElem?_eq_getElem hj,
            List.getElem?_append_right (by
              simp only [List.length_append, List.length_singleton] at hjLast ⊢; omega),
            show j - (x1 ++ [c] ++ u ++ [b]).length = 0 by
              simp only [List.length_append, List.length_singleton] at hjLast ⊢; omega,
            List.getElem?_cons_zero, Option.some.injEq] at hg
          exact hg
        exact hac (haj.symm.trans hjC)
      -- Since `a ∈ x3`, `b` precedes `a` in `x`, so `x.getLast? = some a`
      -- and `x3.getLast? = some a`.
      have ha_in_x3 : a ∈ x3 := by
        have hrew : x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3 =
            (x1 ++ [c] ++ u) ++ ([b, c] ++ x3) := by simp [List.append_assoc]
        have hiEq : i = (x1 ++ [c] ++ u).length := by
          by_contra hne
          have hnb : (x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3)[i]'hi ≠ b := by
            rcases Nat.lt_or_gt.mp hne with hlt | hgt
            · have hg := congrArg (fun l ↦ l[i]?) hrew
              rw [List.getElem?_eq_getElem hi, List.getElem?_append_left hlt,
                List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
              intro hEq; have hm := hEq ▸ hg ▸ List.getElem_mem hlt
              simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with (h | h) | h
              · exact hb_not1u (List.mem_append_left u h)
              · exact hbc h
              · exact hb_not1u (List.mem_append_right x1 h)
            · by_cases hiC : i = (x1 ++ [c] ++ u).length + 1
              · have hg := congrArg (fun l ↦ l[i]?) hrew
                rw [List.getElem?_eq_getElem hi, List.getElem?_append_right (by omega),
                  show i - (x1 ++ [c] ++ u).length = 1 by omega, List.cons_append, List.cons_append,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
                intro hEq; exact hbc (hEq.symm.trans hg)
              · have hlt3 : i - ((x1 ++ [c] ++ u).length + 2) < x3.length := by
                  simp at hi hgt hiC ⊢; omega
                have hg := congrArg (fun l ↦ l[i]?)
                  (show x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3 =
                    (x1 ++ [c] ++ u ++ [b, c]) ++ x3 by simp [List.append_assoc])
                rw [List.getElem?_eq_getElem hi,
                  List.getElem?_append_right (by
                    simp only [List.length_append, List.length_cons, List.length_nil] at hgt hiC ⊢
                    omega),
                  show i - (x1 ++ [c] ++ u ++ [b, c]).length = i - ((x1 ++ [c] ++ u).length + 2) by
                    simp; omega,
                  List.getElem?_eq_getElem hlt3, Option.some.injEq] at hg
                intro hEq; exact hb_not3 (hEq ▸ hg ▸ List.getElem_mem hlt3)
          exact hnb hbi
        have hjGt : (x1 ++ [c] ++ u).length + 1 < j := by
          by_contra hle
          have hjEq : j = (x1 ++ [c] ++ u).length + 1 := by omega
          have hg := congrArg (fun l ↦ l[j]?) hrew
          rw [List.getElem?_eq_getElem hj, List.getElem?_append_right (by omega),
            show j - (x1 ++ [c] ++ u).length = 1 by omega, List.cons_append, List.cons_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
          exact hac (haj.symm.trans hg)
        have hlt3 : j - ((x1 ++ [c] ++ u).length + 2) < x3.length := by simp at hj hjGt ⊢; omega
        have hg := congrArg (fun l ↦ l[j]?)
          (show x1 ++ [c] ++ (u ++ [b]) ++ [c] ++ x3 =
            (x1 ++ [c] ++ u ++ [b, c]) ++ x3 by simp [List.append_assoc])
        rw [List.getElem?_eq_getElem hj,
          List.getElem?_append_right (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hjGt ⊢; omega),
          show j - (x1 ++ [c] ++ u ++ [b, c]).length = j - ((x1 ++ [c] ++ u).length + 2) by
            simp; omega,
          List.getElem?_eq_getElem hlt3, Option.some.injEq] at hg
        exact haj ▸ hg ▸ List.getElem_mem hlt3
      obtain ⟨j3, hj3, hj3Eq⟩ := List.mem_iff_getElem.mp ha_in_x3
      have hxb : x[(x1 ++ u).length]'(by rw [hxEq]; simp) = b := by
        have hg := congrArg (fun l ↦ l[(x1 ++ u).length]?)
          (show x = (x1 ++ u) ++ ([b] ++ x3) by simpa [List.append_assoc] using hxEq)
        rw [List.getElem?_eq_getElem (by rw [hxEq]; simp), List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg
      have hxa : x[(x1 ++ u ++ [b]).length + j3]'(by rw [hxEq]; simp; omega) = a := by
        have hg := congrArg (fun l ↦ l[(x1 ++ u ++ [b]).length + j3]?)
          (show x = (x1 ++ u ++ [b]) ++ x3 by simpa [List.append_assoc] using hxEq)
        rw [List.getElem?_eq_getElem (by rw [hxEq]; simp; omega),
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj3, Option.some.injEq] at hg
        exact hg.trans hj3Eq
      have hxLast := hlast _ _ (by rw [hxEq]; simp) (by rw [hxEq]; simp; omega) hxb hxa
        (by simp; omega)
      rw [hxEq, List.getLast?_append_of_ne_nil _ hx3ne] at hxLast
      rw [List.getLast?_append_of_ne_nil _ hx3ne]
      exact hxLast
  intro hCirc
  rw [mem_ic_iff] at hCirc
  rcases hCirc with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  let M : ℕ := grammarMaxSize G' + 2
  let w : List α := wordPow [c] M ++ [a, b] ++ wordPow [c] M
  have hgen1 : ∀ n : ℕ, wordPow [c] n ++ [a, b] ++ wordPow [c] n ∈ intLanguage G := by
    intro n
    induction n with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ n ih =>
      have hrew : wordPow [c] (n + 1) ++ [a, b] ++ wordPow [c] (n + 1) =
          wordPow [c] n ++ [c] ++ [a, b] ++ [c] ++ wordPow [c] n := by
        have h1 := wordPow_succ_right [c] n
        have h2 := wordPow_succ [c] n
        calc wordPow [c] (n + 1) ++ [a, b] ++ wordPow [c] (n + 1)
            = (wordPow [c] n ++ [c]) ++ [a, b] ++ ([c] ++ wordPow [c] n) := by
              conv_lhs => arg 1; arg 1; rw [h1]
              conv_lhs => arg 2; rw [h2]
          _ = _ := by simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] n, [a, b], wordPow [c] n, rfl,
        p0, by simp [G], ⟨[a], mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; simp [hz]), b, by simp, rfl⟩,
        ([c], [c]), by simp [p0], rfl⟩)
  have hgen2 : ∀ n : ℕ, wordPow [c] n ++ [b] ++ wordPow [c] n ++ [a] ∈ intLanguage G := by
    intro n
    induction n with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ n ih =>
      have hrew : wordPow [c] (n + 1) ++ [b] ++ wordPow [c] (n + 1) ++ [a] =
          wordPow [c] n ++ [c] ++ [b] ++ [c] ++ (wordPow [c] n ++ [a]) := by
        have h1 := wordPow_succ_right [c] n
        have h2 := wordPow_succ [c] n
        calc wordPow [c] (n + 1) ++ [b] ++ wordPow [c] (n + 1) ++ [a]
            = (wordPow [c] n ++ [c]) ++ [b] ++ ([c] ++ wordPow [c] n) ++ [a] := by
              conv_lhs => arg 1; arg 1; arg 1; rw [h1]
              conv_lhs => arg 1; arg 2; rw [h2]
          _ = _ := by simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] n, [b], wordPow [c] n ++ [a],
        by simp [List.append_assoc], p0, by simp [G], ⟨[], nil_mem_alphabetStar _, b, by simp, rfl⟩,
        ([c], [c]), by simp [p0], rfl⟩)
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hgen1 M
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 2 * M + 2 := by simp [w, wordPow_singleton]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hrot := (isCircularOn_iff.mp (mem_circ_iff.mp (hValid'.2 p hp).2.1).choose_spec).2
  obtain ⟨hax, hbx, hbalx, _⟩ := hInv x (hEq' ▸ hxG')
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hac.symm, hab.symm]
  have hcb_w : w.count b = 1 := by simp [w, wordPow_singleton, List.count_replicate, hbc.symm, hab]
  have ha_not : a ∉ ctx.1 ∧ a ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt a; omega),
     List.count_eq_zero.mp (by have := hcnt a; omega)⟩
  have hb_not : b ∉ ctx.1 ∧ b ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt b; omega),
     List.count_eq_zero.mp (by have := hcnt b; omega)⟩
  have hctx1_c : ctx.1 = wordPow [c] ctx.1.length := by
    rw [wordPow_singleton]
    refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
    have hzw : z ∈ w := by rw [hwx]; simp [hz]
    simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      wordPow_singleton, List.mem_replicate] at hzw
    rcases hzw with (⟨_, rfl⟩ | rfl | rfl) | ⟨_, rfl⟩
    · rfl
    · exact False.elim (ha_not.1 hz)
    · exact False.elim (hb_not.1 hz)
    · rfl
  have hctx2_c : ctx.2 = wordPow [c] ctx.2.length := by
    rw [wordPow_singleton]
    refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
    have hzw : z ∈ w := by rw [hwx]; simp [hz]
    simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      wordPow_singleton, List.mem_replicate] at hzw
    rcases hzw with (⟨_, rfl⟩ | rfl | rfl) | ⟨_, rfl⟩
    · rfl
    · exact False.elim (ha_not.2 hz)
    · exact False.elim (hb_not.2 hz)
    · rfl
  have hpos : 1 ≤ ctx.1.length + ctx.2.length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2; omega
  -- Because `x` and `w` both have equal `c`-count on each side of `b`,
  -- `ctx.1` lies before `a` and `ctx.2` lies after `b` with `ctx.1.length = ctx.2.length ≥ 1`.
  have hb_in_x2 : b ∈ x2 := by
    by_contra hb2
    -- Then `b ∈ x1` or `b ∈ x3`, so both `ctx.1` and `ctx.2` are on the SAME side of `b`!
    have hbalw : (w.takeWhile (· ≠ b)).count c =
        (w.drop ((w.takeWhile (· ≠ b)).length + 1)).count c := (hInv w (hgen1 M)).2.2.1
    have hbx13 : b ∈ x1 ∨ b ∈ x3 := by
      have hm : b ∈ x := List.count_pos_iff.mp (by omega)
      rw [hxEq] at hm
      simp only [List.mem_append] at hm
      rcases hm with (h | h) | h
      · exact Or.inl h
      · exact False.elim (hb2 h)
      · exact Or.inr h
    rcases hbx13 with hb1 | hb3
    · have htw_x : x.takeWhile (· ≠ b) = x1.takeWhile (· ≠ b) := by
        rw [hxEq, List.append_assoc]; exact takeWhile_ne_append_of_mem hb1
      have htw_w : w.takeWhile (· ≠ b) = x1.takeWhile (· ≠ b) := by
        rw [hwx, List.append_assoc x1, List.append_assoc x1, List.append_assoc x1]
        exact takeWhile_ne_append_of_mem hb1
      have htot_w : w.count c = (w.takeWhile (· ≠ b)).count c +
          (w.drop ((w.takeWhile (· ≠ b)).length + 1)).count c := by
        have hsp := takeWhile_ne_split w (List.count_pos_iff.mp (by rw [hcb_w]; omega))
        conv_lhs => rw [hsp]
        simp [hbc]
      have htot_x : x.count c = (x.takeWhile (· ≠ b)).count c +
          (x.drop ((x.takeWhile (· ≠ b)).length + 1)).count c := by
        have hsp := takeWhile_ne_split x (List.count_pos_iff.mp (by rw [hbx]; omega))
        conv_lhs => rw [hsp]
        simp [hbc]
      have hcw' := hcnt c
      rw [hctx1_c, hctx2_c] at hcw'
      simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hcw'
      rw [htw_w] at hbalw htot_w; rw [htw_x] at hbalx htot_x; omega
    · -- Symmetric: `b ∈ x3`, so `ctx.1` and `ctx.2` are both before `b`!
      have hb_not12 : b ∉ x1 ++ x2 := by
        have h1 := congrArg (List.count b) hxEq
        rw [hbx, List.count_append] at h1
        have h3 := List.count_pos_iff.mpr hb3
        exact List.count_eq_zero.mp (by omega)
      have htw_x : x.takeWhile (· ≠ b) = x1 ++ x2 ++ x3.takeWhile (· ≠ b) := by
        rw [hxEq, List.takeWhile_append_of_pos (fun z hz ↦ by
          simp only [decide_eq_true_eq]; exact fun h ↦ hb_not12 (h ▸ hz))]
      have htw_w : w.takeWhile (· ≠ b) =
          x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3.takeWhile (· ≠ b) := by
        rw [hwx, List.takeWhile_append_of_pos (fun z hz ↦ by
          simp only [decide_eq_true_eq]
          simp only [List.mem_append] at hz
          rcases hz with ((h | h) | h) | h
          · exact fun h' ↦ hb_not12 (List.mem_append_left x2 (h' ▸ h))
          · exact fun h' ↦ hb_not.1 (h' ▸ h)
          · exact fun h' ↦ hb_not12 (List.mem_append_right x1 (h' ▸ h))
          · exact fun h' ↦ hb_not.2 (h' ▸ h))]
      have hdrop_x : x.drop ((x.takeWhile (· ≠ b)).length + 1) =
          x3.drop ((x3.takeWhile (· ≠ b)).length + 1) := by
        rw [htw_x, hxEq, List.drop_append]
        have hlen1 : (x1 ++ x2 ++ x3.takeWhile (· ≠ b)).length + 1 - (x1 ++ x2).length =
            (x3.takeWhile (· ≠ b)).length + 1 := by simp only [List.length_append]; omega
        rw [List.drop_eq_nil_of_le (by simp only [List.length_append]; omega), List.nil_append,
          hlen1]
      have hdrop_w : w.drop ((w.takeWhile (· ≠ b)).length + 1) =
          x3.drop ((x3.takeWhile (· ≠ b)).length + 1) := by
        rw [htw_w, hwx, List.drop_append]
        have hlen1 : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3.takeWhile (· ≠ b)).length + 1 -
            (x1 ++ ctx.1 ++ x2 ++ ctx.2).length = (x3.takeWhile (· ≠ b)).length + 1 := by
          simp only [List.length_append]; omega
        rw [List.drop_eq_nil_of_le (by simp only [List.length_append]; omega), List.nil_append,
          hlen1]
      have hbalw : (w.takeWhile (· ≠ b)).count c =
          (w.drop ((w.takeWhile (· ≠ b)).length + 1)).count c := (hInv w (hgen1 M)).2.2.1
      rw [hdrop_w, htw_w] at hbalw; rw [hdrop_x, htw_x] at hbalx
      rw [hctx1_c, hctx2_c] at hbalw
      simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
        ↓reduceIte] at hbalw hbalx
      omega
  -- Now `b ∈ x2` and `w = c^M a b c^M`, so `a` precedes `b` immediately in `w`, hence
  -- `ctx.1` cannot lie between `a` and `b`, and `ctx.1.length = ctx.2.length ≥ 1`.
  have h12_eq : ctx.1.length = ctx.2.length := by
    have hb_not1 : b ∉ x1 := by
      have h1 := congrArg (List.count b) hxEq
      rw [hbx] at h1; simp only [List.count_append] at h1
      have := List.count_pos_iff.mpr hb_in_x2
      exact List.count_eq_zero.mp (by omega)
    have htw_x : x.takeWhile (· ≠ b) = x1 ++ x2.takeWhile (· ≠ b) := by
      rw [hxEq, List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
        simp only [decide_eq_true_eq]; exact fun h ↦ hb_not1 (h ▸ hz))]
      congr 1; exact takeWhile_ne_append_of_mem hb_in_x2
    have htw_w : w.takeWhile (· ≠ b) = x1 ++ ctx.1 ++ x2.takeWhile (· ≠ b) := by
      rw [hwx, show x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3 = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
        simp [List.append_assoc],
        List.takeWhile_append_of_pos (fun z hz ↦ by
          simp only [decide_eq_true_eq]
          rcases List.mem_append.mp hz with h | h
          · exact fun h' ↦ hb_not1 (h' ▸ h)
          · exact fun h' ↦ hb_not.1 (h' ▸ h))]
      congr 1; exact takeWhile_ne_append_of_mem hb_in_x2
    have hcw_tot : w.count c = 2 * (w.takeWhile (· ≠ b)).count c := by
      have htw' : w.takeWhile (· ≠ b) = wordPow [c] M ++ [a] := by
        rw [show w = (wordPow [c] M ++ [a]) ++ ([b] ++ wordPow [c] M) by
              simp [w, List.append_assoc],
          List.takeWhile_append_of_pos (fun z hz ↦ by
            simp only [decide_eq_true_eq, List.mem_append, wordPow_singleton, List.mem_replicate,
              List.mem_singleton] at hz ⊢
            rcases hz with ⟨_, rfl⟩ | rfl
            · exact hbc.symm
            · exact hab)]
        simp
      rw [htw']
      simp only [w, List.count_append, List.count_cons, List.count_nil, wordPow_singleton,
        List.count_replicate, beq_self_eq_true, beq_iff_eq, hac, hbc, ↓reduceIte]
      omega
    have hcx_tot : x.count c = 2 * (x.takeWhile (· ≠ b)).count c := by
      have hsp := takeWhile_ne_split x (List.count_pos_iff.mp (by rw [hbx]; omega))
      have h1 := congrArg (List.count c) hsp
      simp only [List.count_append, List.count_singleton, beq_iff_eq, hbc, ↓reduceIte] at h1
      omega
    have hcw' := hcnt c
    rw [htw_w] at hcw_tot; rw [htw_x] at hcx_tot
    rw [hctx1_c, hctx2_c] at hcw'
    rw [hctx1_c] at hcw_tot
    simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
      ↓reduceIte] at hcw' hcw_tot hcx_tot
    omega
  have hc1pos : 1 ≤ ctx.1.length := by omega
  have hc2pos : 1 ≤ ctx.2.length := by omega
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then c else if i = M then a else if i = M + 1 then b else c := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : i = M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [h2]
      · by_cases h3 : i = M + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h3]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
  have hloc_b : ∀ i (hi : i < w.length), w[i]'hi = b → i = M + 1 := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hbc hwi.symm)
    · exact False.elim (hab hwi)
    · assumption
    · exact False.elim (hbc hwi.symm)
  -- Since `ctx.1` has `≥ 1` `c` and `w = c^M a b c^M`, `(x1 ++ ctx.1).length ≤ M`!
  have h1le : (x1 ++ ctx.1).length ≤ M := by
    by_contra hgtM
    have hltM : M < w.length := by simp [w, wordPow_singleton]
    have hwa : w[M]'hltM = a := by rw [hw_get]; simp
    have hx1lt : x1.length < M := by
      have hlt0 : x1.length < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hwc : w[x1.length]'hlt0 = c := by
        have hg := congrArg (fun l ↦ l[x1.length]?)
          (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hlt0, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left hc1pos, List.getElem?_eq_getElem hc1pos,
          Option.some.injEq] at hg
        have hc0 : ctx.1[0]'hc1pos = c := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem hc1pos, hctx1_c, wordPow_singleton,
            List.getElem?_replicate]
          simp [show 0 < ctx.1.length by omega]
        exact hg.trans hc0
      by_contra hge
      have hltB : x1.length < M + 2 := by
        obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb_in_x2
        have hltw : (x1 ++ ctx.1).length + ib < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hwb : w[(x1 ++ ctx.1).length + ib]'hltw = b := by
          have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + ib]?)
            (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
              simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hib, List.getElem?_eq_getElem hib,
            Option.some.injEq] at hg
          exact hg.trans hibEq
        have hEqB := hloc_b _ hltw hwb
        simp only [List.length_append] at hEqB ⊢; omega
      by_cases hEqM : x1.length = M
      · rw [hw_get] at hwc
        simp only [hEqM, lt_self_iff_false, ↓reduceIte] at hwc
        exact hac hwc
      · have hEqB : x1.length = M + 1 := by omega
        rw [hw_get] at hwc
        simp only [hEqB, show ¬ M + 1 < M by omega, show M + 1 ≠ M by omega, ↓reduceIte] at hwc
        exact hbc hwc
    have ha_idx : M - x1.length < ctx.1.length := by simp only [List.length_append] at hgtM; omega
    have hg := congrArg (fun l ↦ l[M]?)
      (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
    rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : x1.length ≤ M),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not.1 (hg ▸ List.getElem_mem ha_idx)
  have h2ge : M + 2 ≤ (x1 ++ ctx.1 ++ x2).length := by
    obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb_in_x2
    have hltw : (x1 ++ ctx.1).length + ib < w.length := by
      rw [hwx]; simp only [List.length_append]; omega
    have hwb : w[(x1 ++ ctx.1).length + ib]'hltw = b := by
      have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + ib]?)
        (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hib, List.getElem?_eq_getElem hib,
        Option.some.injEq] at hg
      exact hg.trans hibEq
    have hEqB := hloc_b _ hltw hwb
    simp only [List.length_append] at hEqB ⊢; omega
  let p0 := M - (x1 ++ ctx.1).length
  let q0 := (x1 ++ ctx.1 ++ x2).length - (M + 2)
  have hx2Eq : x2 = (wordPow [c] p0 ++ [a]) ++ ([b] ++ wordPow [c] q0) := by
    have hlen2 : x2.length = p0 + 1 + 1 + q0 := by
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
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [show x1.length + ctx.1.length + i = M by omega]
        · by_cases h3 : i = p0 + 1
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp [show x1.length + ctx.1.length + i = M + 1 by omega]
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            simp only [show ¬ x1.length + ctx.1.length + i < M by omega,
              show x1.length + ctx.1.length + i ≠ M by omega,
              show x1.length + ctx.1.length + i ≠ M + 1 by omega, ↓reduceIte]
  have hy2S : [b] ++ wordPow [c] (q0 + p0) ++ [a] ∈ p.selection := by
    rw [hx2Eq] at hx2S
    have hr := hrot (wordPow [c] p0 ++ [a]) ([b] ++ wordPow [c] q0) hx2S
    simpa [wordPow_add, List.append_assoc] using hr
  let z : List α := wordPow [c] (q0 + p0) ++ [b] ++ wordPow [c] (q0 + p0) ++ [a]
  have hzG' : z ∈ intLanguage G' := hEq'.symm ▸ hgen2 (q0 + p0)
  let bad := wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0) ++ [a]) ++
      ctx.2 ++ []
  have hbadG : bad ∈ intLanguage G := by
    rw [← hEq']
    exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨wordPow [c] (q0 + p0),
      [b] ++ wordPow [c] (q0 + p0) ++ [a], [], by simp [z, List.append_assoc],
      p, hp, hy2S, ctx, hctx, rfl⟩)
  have hlast_bad := (hInv _ hbadG).2.2.2
  have hltB : (wordPow [c] (q0 + p0) ++ ctx.1).length < bad.length := by simp [bad]
  have hltA : (wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0))).length <
      bad.length := by simp [bad]
  have hgetB : bad[(wordPow [c] (q0 + p0) ++ ctx.1).length]'hltB = b := by
    have hg := congrArg (fun l ↦ l[(wordPow [c] (q0 + p0) ++ ctx.1).length]?)
      (show bad = (wordPow [c] (q0 + p0) ++ ctx.1) ++ (b :: (wordPow [c] (q0 + p0) ++ [a] ++ ctx.2))
        by simp [bad, List.append_assoc])
    rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hg
    exact hg
  have hgetA : bad[(wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0))).length]'hltA =
      a := by
    have hg := congrArg (fun l ↦
        l[(wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0))).length]?)
      (show bad = (wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0))) ++
          (a :: ctx.2) by simp [bad, List.append_assoc])
    rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hg
    exact hg
  have hL := hlast_bad _ _ hltB hltA hgetB hgetA (by simp)
  have hbad2 : bad = (wordPow [c] (q0 + p0) ++ ctx.1 ++ ([b] ++ wordPow [c] (q0 + p0) ++ [a]) ++
      wordPow [c] (ctx.2.length - 1)) ++ [c] := by
    have hc2 : ctx.2 = wordPow [c] (ctx.2.length - 1) ++ [c] := by
      calc ctx.2 = wordPow [c] ctx.2.length := hctx2_c
        _ = wordPow [c] ((ctx.2.length - 1) + 1) := by congr 1; omega
        _ = wordPow [c] (ctx.2.length - 1) ++ [c] := wordPow_succ_right [c] _
    simp only [bad, List.append_nil]; rw [hc2]; simp [List.append_assoc]
  rw [hbad2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c []), List.getLast?_singleton,
    Option.some.injEq] at hL
  exact hac hL.symm


end Papers.arxiv_2208_14725
