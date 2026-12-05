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
import Papers.arxiv_2208_14725.SubregularInclusions


/-!
# Internal Contextual Grammars: Lower Hierarchy Separations (Figure 3, Part B)

This module proves lower-hierarchy separations needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1117-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `ic_comb_not_nil`: `∃ L, L ∈ IC COMB ∧ L ∉ IC NIL`.
- `ic_suf_not_circ`: `∃ L, L ∈ IC SUF ∧ L ∉ IC CIRC`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-! ## `IC COMB \ IC NIL ≠ ∅` -/

/-- There exists a language in `IC COMB \ IC NIL`
(`DasManTru12b`, Figure 3, `main.tex:1147-1149`). -/
theorem ic_comb_not_nil {a b1 b2 c d e : α}
    (hab1 : a ≠ b1) (hab2 : a ≠ b2) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hb12 : b1 ≠ b2) (hb1c : b1 ≠ c) (hb1d : b1 ≠ d) (hb1e : b1 ≠ e)
    (hb2c : b2 ≠ c) (hb2d : b2 ≠ d) (hb2e : b2 ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ L : Language α, L ∈ IC COMB ∧ L ∉ IC NIL := by
  classical
  let V : Finset α := {a, b1, b2, c, d, e}
  have haV : a ∈ V := by simp [V]
  have hb1V : b1 ∈ V := by simp [V]
  have hb2V : b2 ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have heV : e ∈ V := by simp [V]
  let S1 : Language α :=
    {w : List α | ∃ u ∈ alphabetStar ({a, b1} : Finset α), ∃ x ∈ ({b1} : Finset α), w = u ++ [x]}
  let S2 : Language α :=
    {w : List α | ∃ u ∈ alphabetStar ({b1, d, b2} : Finset α),
      ∃ x ∈ ({b2} : Finset α), w = u ++ [x]}
  let p1 : SelectionPair α := ⟨S1, [([c], [d])]⟩
  let p2 : SelectionPair α := ⟨S2, [([a], [e])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[c, a, b1, d, b2, e]]⟩
  have hValid : ValidGrammar COMB G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_singleton] at hw; subst hw
      exact mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact haV | exact hb1V | exact hb2V | exact hcV | exact hdV | exact heV)
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
            rcases hw with ⟨u, hu, x, hx, rfl⟩
            exact append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦ by
                have := mem_alphabetStar.mp hu z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> first | exact haV | exact hb1V),
              mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_singleton] at hz
                rw [hz, Finset.mem_singleton.mp hx]; exact hb1V)⟩),
          mem_comb_iff.mpr ⟨{a, b1}, isCombinationalOn_iff.mpr ⟨{b1}, by simp, rfl⟩⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
      · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
            rcases hw with ⟨u, hu, x, hx, rfl⟩
            exact append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦ by
                have := mem_alphabetStar.mp hu z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;>
                  first | exact hb1V | exact hdV | exact hb2V),
              mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_singleton] at hz
                rw [hz, Finset.mem_singleton.mp hx]; exact hb2V)⟩),
          mem_comb_iff.mpr ⟨{b1, d, b2}, isCombinationalOn_iff.mpr ⟨{b2}, by simp, rfl⟩⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ haV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ heV)⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  -- Key invariants: unique `b1`, unique `b2`, `count c = count d`, `count a = count e`,
  -- `d` never before `b1`, `e` never before `b2`.
  have hInv : ∀ w ∈ intLanguage G,
      w.count b1 = 1 ∧ w.count b2 = 1 ∧ w.count c = w.count d ∧ w.count a = w.count e ∧
      (∀ i j (hi : i < w.length) (hj : j < w.length), w[i]'hi = b1 → w[j]'hj = d → i < j) ∧
      (∀ i j (hi : i < w.length) (hj : j < w.length), w[i]'hi = b2 → w[j]'hj = e → i < j) := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_singleton] at hx; subst hx
      refine ⟨by simp [hb1c.symm, hab1, hb1d.symm, hb12.symm, hb1e.symm],
        by simp [hb2c.symm, hab2, hb12, hb2d.symm, hb2e.symm],
        by simp [hac, hb1c, hcd.symm, hb2c, hce.symm, hcd, had, hb1d, hb2d, hde.symm],
        by simp [hac.symm, hab1.symm, had.symm, hab2.symm, hae.symm, hce, hae, hb1e, hde, hb2e],
        fun i j hi hj hbi hdj ↦ ?_, fun i j hi hj hbi hej ↦ ?_⟩
      · have hi2 : i = 2 := by
          simp only [List.length_cons, List.length_nil] at hi
          interval_cases i <;>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbi
          · exact False.elim (hb1c hbi.symm)
          · exact False.elim (hab1 hbi)
          · rfl
          · exact False.elim (hb1d hbi.symm)
          · exact False.elim (hb12 hbi.symm)
          · exact False.elim (hb1e hbi.symm)
        have hj3 : j = 3 := by
          simp only [List.length_cons, List.length_nil] at hj
          interval_cases j <;>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdj
          · exact False.elim (hcd hdj)
          · exact False.elim (had hdj)
          · exact False.elim (hb1d hdj)
          · rfl
          · exact False.elim (hb2d hdj)
          · exact False.elim (hde hdj.symm)
        omega
      · have hi4 : i = 4 := by
          simp only [List.length_cons, List.length_nil] at hi
          interval_cases i <;>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbi
          · exact False.elim (hb2c hbi.symm)
          · exact False.elim (hab2 hbi)
          · exact False.elim (hb12 hbi)
          · exact False.elim (hb2d hbi.symm)
          · rfl
          · exact False.elim (hb2e hbi.symm)
        have hj5 : j = 5 := by
          simp only [List.length_cons, List.length_nil] at hj
          interval_cases j <;>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hej
          · exact False.elim (hce hej)
          · exact False.elim (hae hej)
          · exact False.elim (hb1e hej)
          · exact False.elim (hde hej)
          · exact False.elim (hb2e hej)
          · rfl
        omega
    · intro x y _ hxI hstep
      rcases hxI with ⟨hb1x, hb2x, hcdx, haex, hord1, hord2⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      have hcnt : ∀ z : α, (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
          x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq; simp only [List.count_append] at h1 ⊢; omega
      have hmap : ∀ {u1 u2 : α} (idx : ℕ) (hidx : idx < (x1 ++ [u1] ++ x2 ++ [u2] ++ x3).length),
          (x1 ++ [u1] ++ x2 ++ [u2] ++ x3)[idx]'hidx ≠ u1 →
          (x1 ++ [u1] ++ x2 ++ [u2] ++ x3)[idx]'hidx ≠ u2 →
          ∃ idx' : ℕ, ∃ hidx' : idx' < x.length,
            x[idx']'hidx' = (x1 ++ [u1] ++ x2 ++ [u2] ++ x3)[idx]'hidx ∧
            idx' = (if idx < x1.length then idx else if idx < x1.length + 1 + x2.length then
              idx - 1 else idx - 2) ∧
            idx ≠ x1.length ∧ idx ≠ x1.length + 1 + x2.length := by
        intro u1 u2 idx hidx hnu1 hnu2
        by_cases h1 : idx < x1.length
        · refine ⟨idx, by rw [hxEq]; simp only [List.length_append]; omega, ?_, by simp [h1],
            by omega, by omega⟩
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
          have hg := congrArg (fun l ↦ l[idx]?) hxEq
          rw [List.getElem?_eq_getElem (by rw [hxEq]; simp only [List.length_append]; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1,
            List.getElem?_eq_getElem h1, Option.some.injEq] at hg
          exact hg
        · by_cases h2 : idx = x1.length
          · exfalso; apply hnu1
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
            simp [h2]
          · by_cases h3 : idx < x1.length + 1 + x2.length
            · refine ⟨idx - 1, by rw [hxEq]; simp only [List.length_append]; omega, ?_,
                by simp [h1, h3], by omega, by omega⟩
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              have hg := congrArg (fun l ↦ l[idx - 1]?) hxEq
              rw [List.getElem?_eq_getElem (by rw [hxEq]; simp only [List.length_append]; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg
              rw [hg]; congr 1; simp; omega
            · by_cases h4 : idx = x1.length + 1 + x2.length
              · exfalso; apply hnu2
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp [h4]
              · refine ⟨idx - 2, by
                    rw [hxEq]; simp only [List.length_append, List.length_singleton] at hidx ⊢
                    omega, ?_, by simp [h1, h3], by omega, by omega⟩
                rw [List.getElem_append_right (by simp; omega)]
                have hg := congrArg (fun l ↦ l[idx - 2]?) hxEq
                have hlt3 : idx - 2 - (x1 ++ x2).length < x3.length := by
                  simp only [List.length_append, List.length_singleton] at hidx ⊢; omega
                rw [List.getElem?_eq_getElem (by
                    rw [hxEq]; simp only [List.length_append, List.length_singleton] at hidx ⊢
                    omega),
                  List.getElem?_append_right (by simp; omega), List.getElem?_eq_getElem hlt3,
                  Option.some.injEq] at hg
                rw [hg]; congr 1; simp; omega
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [p1, List.mem_singleton] at hctx; subst hctx
        rcases hx2S with ⟨u, _, x0, hx0, rfl⟩
        have hx0b : x0 = b1 := Finset.mem_singleton.mp hx0
        rw [hx0b] at hxEq hcnt hmap ⊢
        refine ⟨by rw [hcnt b1]; simpa [hb1c.symm, hb1d.symm] using hb1x,
          by rw [hcnt b2]; simpa [hb2c.symm, hb2d.symm] using hb2x,
          by rw [hcnt c, hcnt d]; simp [hcd, hcd.symm]; omega,
          by rw [hcnt a, hcnt e]; simpa [hac.symm, had.symm, hce, hde] using haex,
          fun i j hi hj hbi hdj ↦ ?_, fun i j hi hj hbi hej ↦ ?_⟩
        · have hiEq : i = x1.length + 1 + u.length := by
            have hltB : x1.length + 1 + u.length <
                (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).length := by simp; omega
            have hB : (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3)[x1.length + 1 + u.length]'hltB =
                b1 := by
              have hg := congrArg (fun l ↦ l[x1.length + 1 + u.length]?)
                (show x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3 =
                  (x1 ++ [c] ++ u) ++ ([b1] ++ ([d] ++ x3)) by simp [List.append_assoc])
              rw [List.getElem?_eq_getElem hltB,
                List.getElem?_append_right (by simp; omega),
                show x1.length + 1 + u.length - (x1 ++ [c] ++ u).length = 0 by simp; omega,
                List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
              exact hg
            by_contra hne
            have h2b : 2 ≤ (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).count b1 := by
              have hlen : (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).count b1 =
                  ((List.finRange _).filter fun k ↦
                    decide ((x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3)[k.1]'k.2 = b1)).length := by
                rw [List.count_eq_length_filter]
                have hmapF : (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3) =
                    (List.finRange _).map (fun k ↦
                      (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3)[k.1]'k.2) :=
                  (List.map_getElem_finRange _).symm
                conv_lhs => rw [hmapF]
                rw [List.filter_map, List.length_map]; rfl
              rw [hlen]
              let k1 : Fin _ := ⟨i, hi⟩
              let k2 : Fin _ := ⟨x1.length + 1 + u.length, hltB⟩
              have hneK : k1 ≠ k2 := fun h ↦ hne (congrArg Fin.val h)
              have hnd : ((List.finRange (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).length).filter
                  fun k ↦ decide ((x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3)[k.1]'k.2 = b1)).Nodup :=
                (List.nodup_finRange _).filter _
              have hsub : ({k1, k2} : Finset _) ⊆
                  ((List.finRange (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).length).filter
                    fun k ↦ decide
                      ((x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3)[k.1]'k.2 = b1)).toFinset := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hbi⟩)
                · exact List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hB⟩)
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hneK, List.toFinset_card_of_nodup hnd] at hcard
              exact hcard
            have h1b : (x1 ++ [c] ++ (u ++ [b1]) ++ [d] ++ x3).count b1 = 1 := by
              rw [hcnt b1]; simpa [hb1c.symm, hb1d.symm] using hb1x
            omega
          by_cases hjNew : j = x1.length + 1 + (u ++ [b1]).length
          · simp only [List.length_append, List.length_singleton] at hjNew; omega
          · by_cases hj1 : j < x1.length
            · exfalso
              have hjd : x[j]'(by rw [hxEq]; simp only [List.length_append]; omega) = d := by
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_left hj1] at hdj
                have hg := congrArg (fun l ↦ l[j]?) hxEq
                rw [List.getElem?_eq_getElem (by rw [hxEq]; simp only [List.length_append]; omega),
                  List.getElem?_append_left (by simp; omega), List.getElem?_append_left hj1,
                  List.getElem?_eq_getElem hj1, Option.some.injEq] at hg
                exact hg.trans hdj
              have hxb : x[(x1 ++ u).length]'(by rw [hxEq]; simp) = b1 := by
                have hg := congrArg (fun l ↦ l[(x1 ++ u).length]?)
                  (show x = (x1 ++ u) ++ ([b1] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem (by rw [hxEq]; simp),
                  List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
                  List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              have := hord1 _ _ (by rw [hxEq]; simp)
                (by rw [hxEq]; simp only [List.length_append]; omega) hxb hjd
              simp only [List.length_append] at this; omega
            · by_cases hjC : j = x1.length
              · exfalso
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by omega)] at hdj
                simp only [hjC, Nat.sub_self, List.getElem_cons_zero] at hdj
                exact hcd hdj
              · by_cases hjMid : j < x1.length + 1 + (u ++ [b1]).length
                · exfalso
                  simp only [List.length_append, List.length_singleton] at hjMid
                  have hjd : x[j - 1]'(by
                      rw [hxEq]
                      simp only [List.length_append, List.length_singleton]; omega) = d := by
                    rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega)] at hdj
                    have hg := congrArg (fun l ↦ l[j - 1]?) hxEq
                    rw [List.getElem?_eq_getElem (by
                        rw [hxEq]; simp only [List.length_append, List.length_singleton]; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by omega),
                      List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hg
                    rw [hg]; convert hdj using 2; simp; omega
                  have hxb : x[(x1 ++ u).length]'(by rw [hxEq]; simp) = b1 := by
                    have hg := congrArg (fun l ↦ l[(x1 ++ u).length]?)
                      (show x = (x1 ++ u) ++ ([b1] ++ x3) by simpa [List.append_assoc] using hxEq)
                    rw [List.getElem?_eq_getElem (by rw [hxEq]; simp),
                      List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
                      List.getElem?_cons_zero, Option.some.injEq] at hg
                    exact hg
                  have := hord1 _ _ (by rw [hxEq]; simp)
                    (by rw [hxEq]; simp only [List.length_append, List.length_singleton]; omega)
                    hxb hjd
                  simp only [List.length_append] at this; omega
                · simp only [List.length_append, List.length_singleton] at hjMid; omega
        · obtain ⟨i', hi', hbi', hi'Eq, _, _⟩ := hmap i hi (hbi.symm ▸ hb2c) (hbi.symm ▸ hb2d)
          obtain ⟨j', hj', hej', hj'Eq, _, _⟩ :=
            hmap j hj (hej.symm ▸ hce.symm) (hej.symm ▸ hde.symm)
          have hlt' := hord2 i' j' hi' hj' (hbi'.trans hbi) (hej'.trans hej)
          rw [hi'Eq, hj'Eq] at hlt'; split_ifs at hlt' <;> omega
      · simp only [p2, List.mem_singleton] at hctx; subst hctx
        rcases hx2S with ⟨u, _, x0, hx0, rfl⟩
        have hx0b : x0 = b2 := Finset.mem_singleton.mp hx0
        rw [hx0b] at hxEq hcnt hmap ⊢
        refine ⟨by rw [hcnt b1]; simpa [hab1, hb1e.symm] using hb1x,
          by rw [hcnt b2]; simpa [hab2, hb2e.symm] using hb2x,
          by rw [hcnt c, hcnt d]; simpa [hac, hce.symm, had, hde.symm] using hcdx,
          by rw [hcnt a, hcnt e]; simp [hae, hae.symm]; omega,
          fun i j hi hj hbi hdj ↦ ?_, fun i j hi hj hbi hej ↦ ?_⟩
        · obtain ⟨i', hi', hbi', hi'Eq, _, _⟩ := hmap i hi (hbi.symm ▸ hab1.symm) (hbi.symm ▸ hb1e)
          obtain ⟨j', hj', hdj', hj'Eq, _, _⟩ := hmap j hj (hdj.symm ▸ had.symm) (hdj.symm ▸ hde)
          have hlt' := hord1 i' j' hi' hj' (hbi'.trans hbi) (hdj'.trans hdj)
          rw [hi'Eq, hj'Eq] at hlt'; split_ifs at hlt' <;> omega
        · -- `b2` is at `x1.length + 1 + u.length`, and any `e` is either the new `e` at
          -- `x1.length + 1 + u.length + 1` or an old `e` in `x`!
          have hiEq : i = x1.length + 1 + u.length := by
            have hltB : x1.length + 1 + u.length <
                (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).length := by simp; omega
            have hB : (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3)[x1.length + 1 + u.length]'hltB =
                b2 := by
              have hg := congrArg (fun l ↦ l[x1.length + 1 + u.length]?)
                (show x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3 =
                  (x1 ++ [a] ++ u) ++ ([b2] ++ ([e] ++ x3)) by simp [List.append_assoc])
              rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (by simp; omega),
                show x1.length + 1 + u.length - (x1 ++ [a] ++ u).length = 0 by simp; omega,
                List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
              exact hg
            by_contra hne
            have h1b : (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).count b2 = 1 := by
              rw [hcnt b2]; simpa [hab2, hb2e.symm] using hb2x
            have h2b : 2 ≤ (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).count b2 := by
              have hlen : (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).count b2 =
                  ((List.finRange _).filter fun k ↦
                    decide ((x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3)[k.1]'k.2 = b2)).length := by
                rw [List.count_eq_length_filter]
                have hmapF : (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3) =
                    (List.finRange _).map (fun k ↦
                      (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3)[k.1]'k.2) :=
                  (List.map_getElem_finRange _).symm
                conv_lhs => rw [hmapF]
                rw [List.filter_map, List.length_map]; rfl
              rw [hlen]
              let k1 : Fin _ := ⟨i, hi⟩
              let k2 : Fin _ := ⟨x1.length + 1 + u.length, hltB⟩
              have hneK : k1 ≠ k2 := fun h ↦ hne (congrArg Fin.val h)
              have hnd : ((List.finRange (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).length).filter
                  fun k ↦ decide ((x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3)[k.1]'k.2 = b2)).Nodup :=
                (List.nodup_finRange _).filter _
              have hsub : ({k1, k2} : Finset _) ⊆
                  ((List.finRange (x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3).length).filter
                    fun k ↦ decide
                      ((x1 ++ [a] ++ (u ++ [b2]) ++ [e] ++ x3)[k.1]'k.2 = b2)).toFinset := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hbi⟩)
                · exact List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hB⟩)
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hneK, List.toFinset_card_of_nodup hnd] at hcard; exact hcard
            omega
          by_cases hjNew : j = x1.length + 1 + (u ++ [b2]).length
          · simp only [List.length_append, List.length_singleton] at hjNew; omega
          · by_cases hj1 : j < x1.length
            · exfalso
              have hje : x[j]'(by rw [hxEq]; simp only [List.length_append]; omega) = e := by
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_left hj1] at hej
                have hg := congrArg (fun l ↦ l[j]?) hxEq
                rw [List.getElem?_eq_getElem (by rw [hxEq]; simp only [List.length_append]; omega),
                  List.getElem?_append_left (by simp; omega), List.getElem?_append_left hj1,
                  List.getElem?_eq_getElem hj1, Option.some.injEq] at hg
                exact hg.trans hej
              have hxb : x[(x1 ++ u).length]'(by rw [hxEq]; simp) = b2 := by
                have hg := congrArg (fun l ↦ l[(x1 ++ u).length]?)
                  (show x = (x1 ++ u) ++ ([b2] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem (by rw [hxEq]; simp),
                  List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
                  List.getElem?_cons_zero, Option.some.injEq] at hg
                exact hg
              have := hord2 _ _ (by rw [hxEq]; simp)
                (by rw [hxEq]; simp only [List.length_append]; omega) hxb hje
              simp only [List.length_append] at this; omega
            · by_cases hjA : j = x1.length
              · exfalso
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by omega)] at hej
                simp only [hjA, Nat.sub_self, List.getElem_cons_zero] at hej
                exact hae hej
              · by_cases hjMid : j < x1.length + 1 + (u ++ [b2]).length
                · exfalso
                  simp only [List.length_append, List.length_singleton] at hjMid
                  have hje : x[j - 1]'(by
                      rw [hxEq]
                      simp only [List.length_append, List.length_singleton]; omega) = e := by
                    rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega)] at hej
                    have hg := congrArg (fun l ↦ l[j - 1]?) hxEq
                    rw [List.getElem?_eq_getElem (by
                        rw [hxEq]; simp only [List.length_append, List.length_singleton]; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by omega),
                      List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hg
                    rw [hg]; convert hej using 2; simp; omega
                  have hxb : x[(x1 ++ u).length]'(by rw [hxEq]; simp) = b2 := by
                    have hg := congrArg (fun l ↦ l[(x1 ++ u).length]?)
                      (show x = (x1 ++ u) ++ ([b2] ++ x3) by simpa [List.append_assoc] using hxEq)
                    rw [List.getElem?_eq_getElem (by rw [hxEq]; simp),
                      List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
                      List.getElem?_cons_zero, Option.some.injEq] at hg
                    exact hg
                  have := hord2 _ _ (by rw [hxEq]; simp)
                    (by rw [hxEq]; simp only [List.length_append, List.length_singleton]; omega)
                    hxb hje
                  simp only [List.length_append] at this; omega
                · simp only [List.length_append, List.length_singleton] at hjMid; omega
  intro hNil
  rw [mem_ic_iff] at hNil
  rcases hNil with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  have hK : ∀ p : SelectionPair α, ∃ k : ℕ, ∃ U : Finset α,
      p ∈ G'.rules → (∀ u ∈ p.selection, u.length < k) ∨
        (OverAlphabet U p.selection ∧ ∀ u ∈ alphabetStar U, k ≤ u.length → u ∈ p.selection) := by
    intro p
    by_cases hp : p ∈ G'.rules
    · obtain ⟨U, hOn⟩ := mem_nil_iff.mp (hValid'.2 p hp).2.1
      rcases isNilpotentOn_iff.mp hOn with ⟨hO, hfin | hcofin⟩
      · let F := hfin.toFinset
        exact ⟨F.sup List.length + 1, U, fun _ ↦ Or.inl (fun u hu ↦
          Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu)))⟩
      · let F := hcofin.toFinset
        refine ⟨F.sup List.length + 1, U, fun _ ↦ Or.inr ⟨hO, fun u hu hlen ↦ ?_⟩⟩
        by_contra hnot
        have hmem : u ∈ F := hcofin.mem_toFinset.mpr ⟨hu, hnot⟩
        have hle := Finset.le_sup (f := List.length) hmem
        omega
    · exact ⟨1, ∅, fun h ↦ False.elim (hp h)⟩
  choose kFn UFn hkFn using hK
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
  let M : ℕ := 2 * grammarMaxSize G' + K + 5
  let w : List α :=
    wordPow [c] M ++ wordPow [a] M ++ [b1] ++ wordPow [d] M ++ [b2] ++ wordPow [e] M
  have hwG : w ∈ intLanguage G := by
    have h1 : ∀ n : ℕ, 1 ≤ n →
        wordPow [c] n ++ [a, b1] ++ wordPow [d] n ++ [b2, e] ∈ intLanguage G := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction r with
      | zero => exact axiom_mem_intLanguage (by simp [G])
      | succ r ih =>
        have hrew : wordPow [c] (1 + (r + 1)) ++ [a, b1] ++ wordPow [d] (1 + (r + 1)) ++ [b2, e] =
            wordPow [c] (1 + r) ++ [c] ++ [a, b1] ++ [d] ++ (wordPow [d] (1 + r) ++ [b2, e]) := by
          rw [show 1 + (r + 1) = (1 + r) + 1 by omega, wordPow_succ_right [c], wordPow_succ [d]]
          simp [List.append_assoc]
        rw [hrew]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] (1 + r), [a, b1],
          wordPow [d] (1 + r) ++ [b2, e], by simp [List.append_assoc], p1, by simp [G],
          ⟨[a], mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; simp [hz]), b1, by simp, rfl⟩,
          ([c], [d]), by simp [p1], rfl⟩)
    have h2 : ∀ n : ℕ, 1 ≤ n →
        wordPow [c] M ++ wordPow [a] n ++ [b1] ++ wordPow [d] M ++ [b2] ++ wordPow [e] n ∈
          intLanguage G := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction r with
      | zero =>
        simpa [wordPow_one, List.append_assoc] using h1 M (by omega)
      | succ r ih =>
        have hrew : wordPow [c] M ++ wordPow [a] (1 + (r + 1)) ++ [b1] ++ wordPow [d] M ++ [b2] ++
              wordPow [e] (1 + (r + 1)) =
            (wordPow [c] M ++ wordPow [a] (1 + r)) ++ [a] ++ ([b1] ++ wordPow [d] M ++ [b2]) ++
              [e] ++ wordPow [e] (1 + r) := by
          rw [show 1 + (r + 1) = (1 + r) + 1 by omega, wordPow_succ_right [a], wordPow_succ [e]]
          simp [List.append_assoc]
        rw [hrew]
        refine intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] M ++ wordPow [a] (1 + r),
          [b1] ++ wordPow [d] M ++ [b2], wordPow [e] (1 + r), by simp [List.append_assoc],
          p2, by simp [G], ?_, ([a], [e]), by simp [p2], rfl⟩)
        refine ⟨[b1] ++ wordPow [d] M, append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦
            by simp only [List.mem_singleton] at hz; simp [hz]),
          wordPow_singleton_mem_alphabetStar (by simp) M⟩, b2, by simp, rfl⟩
    exact h2 M (by omega)
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hwG
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 4 * M + 2 := by
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hctxLen := context_length_le_grammarMaxSize hp hctx
  obtain ⟨hb1x, hb2x, hcdx, haex, _, _⟩ := hInv x (hEq' ▸ hxG')
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hcc_w : w.count c = M := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hb1c, hcd.symm, hb2c, hce.symm]
  have hca_w : w.count a = M := by
    simp [w, wordPow_singleton, List.count_replicate, hac.symm, hab1.symm, had.symm, hab2.symm,
      hae.symm]
  have hcb1_w : w.count b1 = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hb1c.symm, hab1, hb1d.symm, hb12.symm,
      hb1e.symm]
  have hcd_w : w.count d = M := by
    simp [w, wordPow_singleton, List.count_replicate, hcd, had, hb1d, hb2d, hde.symm]
  have hcb2_w : w.count b2 = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hb2c.symm, hab2, hb12, hb2d.symm, hb2e.symm]
  have hce_w : w.count e = M := by
    simp [w, wordPow_singleton, List.count_replicate, hce, hae, hb1e, hde, hb2e]
  have hb1_not : b1 ∉ ctx.1 ∧ b1 ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt b1; omega),
     List.count_eq_zero.mp (by have := hcnt b1; omega)⟩
  have hb2_not : b2 ∉ ctx.1 ∧ b2 ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt b2; omega),
     List.count_eq_zero.mp (by have := hcnt b2; omega)⟩
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then c else if i < 2 * M then a else if i = 2 * M then b1 else
        if i < 3 * M + 1 then d else if i = 3 * M + 1 then b2 else e := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i < 2 * M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; simp [h1, h2]
      · by_cases h3 : i = 2 * M
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [h3, show ¬ 2 * M < M by omega, show ¬ 2 * M < 2 * M by omega, ↓reduceIte,
            List.length_append, List.length_replicate, show 2 * M - (M + M) = 0 by omega,
            List.getElem_cons_zero]
        · by_cases h4 : i < 3 * M + 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3, h4]
          · by_cases h5 : i = 3 * M + 1
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [h5, show ¬ 3 * M + 1 < M by omega, show ¬ 3 * M + 1 < 2 * M by omega,
                show 3 * M + 1 ≠ 2 * M by omega, show ¬ 3 * M + 1 < 3 * M + 1 by omega, ↓reduceIte,
                List.length_append, List.length_replicate, List.length_singleton,
                show 3 * M + 1 - (M + M + 1 + M) = 0 by omega, List.getElem_cons_zero]
            · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3, h4, h5]
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hidx_ctx : ∀ {z : α}, z ∈ ctx.1 ++ ctx.2 →
      (∃ i : ℕ, ∃ hi : i < ctx.1.length, ctx.1[i]'hi = z ∧
        w[x1.length + i]'(by rw [hwx]; simp only [List.length_append]; omega) = z) ∨
      (∃ i : ℕ, ∃ hi : i < ctx.2.length, ctx.2[i]'hi = z ∧
        w[(x1 ++ ctx.1 ++ x2).length + i]'(by
          rw [hwx]; simp only [List.length_append]; omega) = z) := by
    intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h1
      left; refine ⟨i, hi, hiEq, ?_⟩
      have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hg := congrArg (fun l ↦ l[x1.length + i]?)
        (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        Option.some.injEq] at hg
      exact hg.trans hiEq
    · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h2
      right; refine ⟨i, hi, hiEq, ?_⟩
      have hltw : (x1 ++ ctx.1 ++ x2).length + i < w.length := by
        rw [hwx]; simp only [List.length_append]; omega
      have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + i]?)
        (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        Option.some.injEq] at hg
      exact hg.trans hiEq
  -- Either `c, d ∈ ctx.1 ++ ctx.2` (giving `a ∈ x2` and `x2.length ≥ M`) or
  -- `a, e ∈ ctx.1 ++ ctx.2` (giving `d ∈ x2` and `x2.length ≥ M`).
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
  have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
  simp only [w, List.mem_append, List.mem_singleton, wordPow_singleton, List.mem_replicate] at hzw
  have hCaseCD : c ∈ ctx.1 ++ ctx.2 → d ∈ ctx.1 ++ ctx.2 → False := fun hcIn hdIn ↦ by
    have hlocC : ∀ i (hi : i < w.length), w[i]'hi = c → i < M := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · omega
      · exact False.elim (hac hwi)
      · exact False.elim (hb1c hwi)
      · exact False.elim (hcd hwi.symm)
      · exact False.elim (hb2c hwi)
      · exact False.elim (hce hwi.symm)
    have hlocD : ∀ i (hi : i < w.length), w[i]'hi = d → 2 * M + 1 ≤ i ∧ i < 3 * M + 1 :=
      fun i hi hwi ↦ by
        rw [hw_get] at hwi; split_ifs at hwi
        · exact False.elim (hcd hwi)
        · exact False.elim (had hwi)
        · exact False.elim (hb1d hwi)
        · omega
        · exact False.elim (hb2d hwi)
        · exact False.elim (hde hwi.symm)
    have hc1 : c ∈ ctx.1 := by
      rcases hidx_ctx hcIn with ⟨i, hi, hiEq, hwi⟩ | ⟨i, hi, hiEq, hwi⟩
      · exact hiEq ▸ List.getElem_mem hi
      · exfalso
        have hltC := hlocC _ _ hwi
        rcases hidx_ctx hdIn with ⟨j, hj, _, hwj⟩ | ⟨j, hj, _, hwj⟩
        · have := (hlocD _ _ hwj).1; simp only [List.length_append] at hltC; omega
        · have := (hlocD _ _ hwj).1; omega
    have hd2 : d ∈ ctx.2 := by
      rcases hidx_ctx hdIn with ⟨j, hj, _, hwj⟩ | ⟨j, hj, hjEq, _⟩
      · exfalso
        have hD := (hlocD _ _ hwj).1
        obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hc1
        have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hwi : w[x1.length + i]'hltw = c := by
          have hg := congrArg (fun l ↦ l[x1.length + i]?)
            (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.some.injEq] at hg
          exact hg.trans hiEq
        have := hlocC _ _ hwi; omega
      · exact hjEq ▸ List.getElem_mem hj
    obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
    obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
    have hltC : x1.length + ic < M := hlocC _ (by rw [hwx]; simp only [List.length_append]; omega)
      (by
        have hltw : x1.length + ic < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[x1.length + ic]?)
          (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
          Option.some.injEq] at hg
        exact hg.trans hicEq)
    have hgeD : 2 * M + 1 ≤ (x1 ++ ctx.1 ++ x2).length + id' :=
      (hlocD _ (by rw [hwx]; simp only [List.length_append]; omega) (by
        have hltw : (x1 ++ ctx.1 ++ x2).length + id' < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + id']?)
          (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
          Option.some.injEq] at hg
        exact hg.trans hid'Eq)).1
    have hx2len : K ≤ x2.length := by
      simp only [M, List.length_append] at hltC hgeD hctxLen ⊢; omega
    have ha_in_x2 : a ∈ x2 := by
      let idx := M + grammarMaxSize G'
      have hidx_gt : (x1 ++ ctx.1).length ≤ idx := by
        simp only [idx, M, List.length_append] at hltC hctxLen ⊢; omega
      have hidx_lt : idx - (x1 ++ ctx.1).length < x2.length := by
        simp only [idx, M, List.length_append] at hltC hgeD hctxLen ⊢; omega
      have hltw : idx < w.length := by
        simp only [w, idx, M, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[idx]'hltw = a := by
        rw [hw_get]
        simp only [idx, show ¬ M + grammarMaxSize G' < M by simp only [M]; omega,
          show M + grammarMaxSize G' < 2 * M by simp only [M]; omega, ↓reduceIte]
      have hg := congrArg (fun l ↦ l[idx]?)
        (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, hwa, List.getElem?_append_right hidx_gt,
        List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt,
        Option.some.injEq] at hg
      exact hg ▸ List.getElem_mem hidx_lt
    have hkp := hleK p hp
    rcases hkFn p hp with hfin | ⟨hO, hcofin⟩
    · exact absurd (hfin x2 hx2S) (by omega)
    · have haU : a ∈ UFn p := mem_alphabetStar.mp (overAlphabet_iff.mp hO x2 hx2S) a ha_in_x2
      have haKS : wordPow [a] K ∈ p.selection :=
        hcofin (wordPow [a] K) (wordPow_singleton_mem_alphabetStar haU K)
          (by simp [wordPow_singleton]; omega)
      -- Embed `wordPow [a] K` inside `w` strictly before `b1`!
      let w1 := wordPow [c] M
      let w3 := wordPow [a] (M - K) ++ [b1] ++ wordPow [d] M ++ [b2] ++ wordPow [e] M
      have hwSplit : w = w1 ++ wordPow [a] K ++ w3 := by
        have hA : wordPow [a] K ++ wordPow [a] (M - K) = wordPow [a] M := by
          rw [← wordPow_add]; congr 1; omega
        simp only [w, w1, w3]
        calc wordPow [c] M ++ wordPow [a] M ++ [b1] ++ wordPow [d] M ++ [b2] ++ wordPow [e] M
            = wordPow [c] M ++ (wordPow [a] K ++ wordPow [a] (M - K)) ++ [b1] ++ wordPow [d] M ++
                [b2] ++ wordPow [e] M := by rw [hA]
          _ = _ := by simp [List.append_assoc]
      have hbadG : w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3 ∈ intLanguage G := by
        rw [← hEq']
        exact intStep_mem_intLanguage hwG' (intStep_iff.mpr ⟨w1, wordPow [a] K, w3, hwSplit, p, hp,
          haKS, ctx, hctx, rfl⟩)
      have hord := (hInv _ hbadG).2.2.2.2.1
      let posD := (w1 ++ ctx.1 ++ wordPow [a] K).length + id'
      let posB := (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ wordPow [a] (M - K)).length
      have hltD : posD < (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3).length := by
        simp only [posD, List.length_append]; omega
      have hltB : posB < (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3).length := by
        simp only [posB, w3, List.length_append, List.length_singleton]; omega
      have hgetD : (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3)[posD]'hltD = d := by
        have hg := congrArg (fun l ↦ l[posD]?)
          (show w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3 =
            (w1 ++ ctx.1 ++ wordPow [a] K) ++ (ctx.2 ++ w3) by simp [List.append_assoc])
        rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
          Option.some.injEq] at hg
        exact hg.trans hid'Eq
      have hgetB : (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3)[posB]'hltB = b1 := by
        have hg := congrArg (fun l ↦ l[posB]?)
          (show w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ w3 =
            (w1 ++ ctx.1 ++ wordPow [a] K ++ ctx.2 ++ wordPow [a] (M - K)) ++
              ([b1] ++ (wordPow [d] M ++ [b2] ++ wordPow [e] M)) by simp [w3, List.append_assoc])
        rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg
      have := hord posB posD hltB hltD hgetB hgetD
      simp only [posB, posD, List.length_append] at this; omega
  have hCaseAE : a ∈ ctx.1 ++ ctx.2 → e ∈ ctx.1 ++ ctx.2 → False := fun haIn heIn ↦ by
    have hlocA : ∀ i (hi : i < w.length), w[i]'hi = a → M ≤ i ∧ i < 2 * M := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hac hwi.symm)
      · omega
      · exact False.elim (hab1 hwi.symm)
      · exact False.elim (had hwi.symm)
      · exact False.elim (hab2 hwi.symm)
      · exact False.elim (hae hwi.symm)
    have hlocE : ∀ i (hi : i < w.length), w[i]'hi = e → 3 * M + 2 ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hce hwi)
      · exact False.elim (hae hwi)
      · exact False.elim (hb1e hwi)
      · exact False.elim (hde hwi)
      · exact False.elim (hb2e hwi)
      · omega
    have ha1 : a ∈ ctx.1 := by
      rcases hidx_ctx haIn with ⟨i, hi, hiEq, _⟩ | ⟨i, _, _, hwi⟩
      · exact hiEq ▸ List.getElem_mem hi
      · exfalso
        have hltA := (hlocA _ _ hwi).2
        rcases hidx_ctx heIn with ⟨j, _, _, hwj⟩ | ⟨j, _, _, hwj⟩
        · have := hlocE _ _ hwj; simp only [List.length_append] at hltA; omega
        · have := hlocE _ _ hwj; omega
    have he2 : e ∈ ctx.2 := by
      rcases hidx_ctx heIn with ⟨j, _, _, hwj⟩ | ⟨j, hj, hjEq, _⟩
      · exfalso
        have hE := hlocE _ _ hwj
        obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp ha1
        have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hwi : w[x1.length + i]'hltw = a := by
          have hg := congrArg (fun l ↦ l[x1.length + i]?)
            (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.some.injEq] at hg
          exact hg.trans hiEq
        have := (hlocA _ _ hwi).2; omega
      · exact hjEq ▸ List.getElem_mem hj
    obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
    obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he2
    have hltA : x1.length + ia < 2 * M :=
      (hlocA _ (by rw [hwx]; simp only [List.length_append]; omega) (by
        have hltw : x1.length + ia < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[x1.length + ia]?)
          (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hia, List.getElem?_eq_getElem hia,
          Option.some.injEq] at hg
        exact hg.trans hiaEq)).2
    have hgeE : 3 * M + 2 ≤ (x1 ++ ctx.1 ++ x2).length + ie :=
      hlocE _ (by rw [hwx]; simp only [List.length_append]; omega) (by
        have hltw : (x1 ++ ctx.1 ++ x2).length + ie < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ie]?)
          (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hie, List.getElem?_eq_getElem hie,
          Option.some.injEq] at hg
        exact hg.trans hieEq)
    have hx2len : K ≤ x2.length := by
      simp only [M, List.length_append] at hltA hgeE hctxLen ⊢; omega
    have hd_in_x2 : d ∈ x2 := by
      let idx := 2 * M + 1 + grammarMaxSize G'
      have hidx_gt : (x1 ++ ctx.1).length ≤ idx := by
        simp only [idx, M, List.length_append] at hltA hctxLen ⊢; omega
      have hidx_lt : idx - (x1 ++ ctx.1).length < x2.length := by
        simp only [idx, M, List.length_append] at hltA hgeE hctxLen ⊢; omega
      have hltw : idx < w.length := by
        simp only [w, idx, M, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwd : w[idx]'hltw = d := by
        rw [hw_get]
        simp only [idx, show ¬ 2 * M + 1 + grammarMaxSize G' < M by simp only [M]; omega,
          show ¬ 2 * M + 1 + grammarMaxSize G' < 2 * M by simp only [M]; omega,
          show 2 * M + 1 + grammarMaxSize G' ≠ 2 * M by simp only [M]; omega,
          show 2 * M + 1 + grammarMaxSize G' < 3 * M + 1 by simp only [M]; omega, ↓reduceIte]
      have hg := congrArg (fun l ↦ l[idx]?)
        (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, hwd, List.getElem?_append_right hidx_gt,
        List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt,
        Option.some.injEq] at hg
      exact hg ▸ List.getElem_mem hidx_lt
    have hkp := hleK p hp
    rcases hkFn p hp with hfin | ⟨hO, hcofin⟩
    · exact absurd (hfin x2 hx2S) (by omega)
    · have hdU : d ∈ UFn p := mem_alphabetStar.mp (overAlphabet_iff.mp hO x2 hx2S) d hd_in_x2
      have hdKS : wordPow [d] K ∈ p.selection :=
        hcofin (wordPow [d] K) (wordPow_singleton_mem_alphabetStar hdU K)
          (by simp [wordPow_singleton]; omega)
      let w1 := wordPow [c] M ++ wordPow [a] M ++ [b1]
      let w3 := wordPow [d] (M - K) ++ [b2] ++ wordPow [e] M
      have hwSplit : w = w1 ++ wordPow [d] K ++ w3 := by
        have hD : wordPow [d] K ++ wordPow [d] (M - K) = wordPow [d] M := by
          rw [← wordPow_add]; congr 1; omega
        simp only [w, w1, w3]
        calc wordPow [c] M ++ wordPow [a] M ++ [b1] ++ wordPow [d] M ++ [b2] ++ wordPow [e] M
            = wordPow [c] M ++ wordPow [a] M ++ [b1] ++ (wordPow [d] K ++ wordPow [d] (M - K)) ++
                [b2] ++ wordPow [e] M := by rw [hD]
          _ = _ := by simp [List.append_assoc]
      have hbadG : w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3 ∈ intLanguage G := by
        rw [← hEq']
        exact intStep_mem_intLanguage hwG' (intStep_iff.mpr ⟨w1, wordPow [d] K, w3, hwSplit, p, hp,
          hdKS, ctx, hctx, rfl⟩)
      have hord := (hInv _ hbadG).2.2.2.2.2
      let posE := (w1 ++ ctx.1 ++ wordPow [d] K).length + ie
      let posB := (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ wordPow [d] (M - K)).length
      have hltE : posE < (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3).length := by
        simp only [posE, List.length_append]; omega
      have hltB : posB < (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3).length := by
        simp only [posB, w3, List.length_append, List.length_singleton]; omega
      have hgetE : (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3)[posE]'hltE = e := by
        have hg := congrArg (fun l ↦ l[posE]?)
          (show w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3 =
            (w1 ++ ctx.1 ++ wordPow [d] K) ++ (ctx.2 ++ w3) by simp [List.append_assoc])
        rw [List.getElem?_eq_getElem hltE, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hie, List.getElem?_eq_getElem hie,
          Option.some.injEq] at hg
        exact hg.trans hieEq
      have hgetB : (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3)[posB]'hltB = b2 := by
        have hg := congrArg (fun l ↦ l[posB]?)
          (show w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ w3 =
            (w1 ++ ctx.1 ++ wordPow [d] K ++ ctx.2 ++ wordPow [d] (M - K)) ++
              ([b2] ++ wordPow [e] M) by simp [w3, List.append_assoc])
        rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hg
      have := hord posB posE hltB hltE hgetB hgetE
      simp only [posB, posE, List.length_append] at this; omega
  rcases hzw with ((((⟨_, hzc⟩ | ⟨_, hza⟩) | hzb1) | ⟨_, hzd⟩) | hzb2) | ⟨_, hze⟩
  · rw [hzc] at hz
    have hdIn : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt c; have := hcnt d; omega)
    exact hCaseCD hz hdIn
  · rw [hza] at hz
    have heIn : e ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt e; omega)
    exact hCaseAE hz heIn
  · rw [hzb1] at hz
    rcases List.mem_append.mp hz with h | h
    · exact hb1_not.1 h
    · exact hb1_not.2 h
  · rw [hzd] at hz
    have hcIn : c ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt c; have := hcnt d; omega)
    exact hCaseCD hcIn hz
  · rw [hzb2] at hz
    rcases List.mem_append.mp hz with h | h
    · exact hb2_not.1 h
    · exact hb2_not.2 h
  · rw [hze] at hz
    have haIn : a ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt e; omega)
    exact hCaseAE haIn hz


/-! ## `IC SUF \ IC CIRC ≠ ∅` -/

/-- There exists a language in `IC SUF \ IC CIRC` (Figure 3, `main.tex:1146, 1155-1156`). -/
theorem ic_suf_not_circ {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ L : Language α, L ∈ IC SUF ∧ L ∉ IC CIRC := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  let S1 : Language α := {w : List α | w = [a, b] ∨ w = [b] ∨ w = []}
  let S2 : Language α := {w : List α | w = [b] ∨ w = []}
  let p1 : SelectionPair α := ⟨S1, [([c], [d])]⟩
  let p2 : SelectionPair α := ⟨S2, [([d], [c])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b], [b, a]]⟩
  have hS1Suf : S1 ∈ SUF := by
    have hO : OverAlphabet V S1 := overAlphabet_iff.mpr (fun w hw ↦ by
      rcases hw with rfl | rfl | rfl
      · exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [V])
      · exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hbV)
      · exact nil_mem_alphabetStar V)
    have hFin : (S1 : Set (List α)).Finite :=
      (Set.finite_singleton [a, b]).union
        ((Set.finite_singleton [b]).union (Set.finite_singleton []))
    refine mem_suf_iff.mpr ⟨V, isSuffixClosedOn_iff.mpr ⟨isRegularOn_iff.mpr
      ⟨hO, isRegular_of_finite hFin⟩, fun x y hxy ↦ ?_⟩⟩
    rcases hxy with h | h | h
    · cases x with
      | nil => exact Or.inl (by simpa using h)
      | cons u xs =>
        cases xs with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact Or.inr (Or.inl h.2)
        | cons v ys =>
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          exact Or.inr (Or.inr (List.eq_nil_of_length_eq_zero (by omega)))
    · cases x with
      | nil => exact Or.inr (Or.inl (by simpa using h))
      | cons _ _ =>
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        exact Or.inr (Or.inr (List.eq_nil_of_length_eq_zero (by omega)))
    · exact Or.inr (Or.inr (List.append_eq_nil_iff.mp h).2)
  have hS2Suf : S2 ∈ SUF := by
    have hO : OverAlphabet V S2 := overAlphabet_iff.mpr (fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hbV)
      · exact nil_mem_alphabetStar V)
    have hFin : (S2 : Set (List α)).Finite :=
      (Set.finite_singleton [b]).union (Set.finite_singleton [])
    refine mem_suf_iff.mpr ⟨V, isSuffixClosedOn_iff.mpr ⟨isRegularOn_iff.mpr
      ⟨hO, isRegular_of_finite hFin⟩, fun x y hxy ↦ ?_⟩⟩
    rcases hxy with h | h
    · cases x with
      | nil => exact Or.inl (by simpa using h)
      | cons _ _ =>
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        exact Or.inr (List.eq_nil_of_length_eq_zero (by omega))
    · exact Or.inr (List.append_eq_nil_iff.mp h).2
  have hValid : ValidGrammar SUF G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> first | exact haV | exact hbV)
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨(isRegularOn_iff.mp (isSuffixClosedOn_iff.mp
            (mem_suf_iff.mp hS1Suf).choose_spec).1).1 |> fun _ ↦ overAlphabet_iff.mpr (fun w hw ↦ by
            rcases hw with rfl | rfl | rfl
            · exact mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl <;> first | exact haV | exact hbV)
            · exact mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_singleton] at hz; exact hz ▸ hbV)
            · exact nil_mem_alphabetStar V),
          hS1Suf, fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
      · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
            rcases hw with rfl | rfl
            · exact mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_singleton] at hz; exact hz ▸ hbV)
            · exact nil_mem_alphabetStar V),
          hS2Suf, fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hcV)⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  have htw_app : ∀ {u v : List α}, a ∈ u → (u ++ v).takeWhile (· ≠ a) = u.takeWhile (· ≠ a) := by
    intro u v ha
    induction u with
    | nil => simp at ha
    | cons x xs ih =>
      simp only [List.cons_append, List.takeWhile_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hne : decide (x ≠ a) = true := by simp [hxa]
        simp only [hne, ↓reduceIte, ih ha']
  have hInv : ∀ w ∈ intLanguage G,
      w.count a = 1 ∧ w.count b = 1 ∧ w.count c = w.count d ∧
      (b ∈ w.takeWhile (· ≠ a) →
        (w.takeWhile (· ≠ a)).count c = (w.takeWhile (· ≠ a)).count d) := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by simp [hab.symm], by simp [hab], by simp [hac, had, hbc, hbd],
          fun hb ↦ by simp at hb⟩
      · exact ⟨by simp [hab.symm], by simp [hab], by simp [hac, had, hbc, hbd],
          fun _ ↦ by simp [hab.symm, hbc, hbd]⟩
    · intro x y _ hxI hstep
      rcases hxI with ⟨hax, hbx, hcdx, hprex⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      have hcnt : ∀ z : α, (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
          x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq; simp only [List.count_append] at h1 ⊢; omega
      have hstep_same : ∀ {u1 u2 : α}, (u1 = c ∧ u2 = d ∨ u1 = d ∧ u2 = c) →
          (x2 = [b] ∨ x2 = []) →
          b ∈ (x1 ++ [u1] ++ x2 ++ [u2] ++ x3).takeWhile (· ≠ a) →
          ((x1 ++ [u1] ++ x2 ++ [u2] ++ x3).takeWhile (· ≠ a)).count c =
            ((x1 ++ [u1] ++ x2 ++ [u2] ++ x3).takeWhile (· ≠ a)).count d := by
        intro u1 u2 hu12 hx2b hby
        have hu_ne_a : u1 ≠ a ∧ u2 ≠ a := by
          rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hac.symm, had.symm⟩
          · exact ⟨had.symm, hac.symm⟩
        by_cases ha1 : a ∈ x1
        · have htw_x : x.takeWhile (· ≠ a) = x1.takeWhile (· ≠ a) := by
            rw [hxEq, List.append_assoc]; exact htw_app ha1
          have htw_y : (x1 ++ [u1] ++ x2 ++ [u2] ++ x3).takeWhile (· ≠ a) =
              x1.takeWhile (· ≠ a) := by
            rw [List.append_assoc x1, List.append_assoc x1, List.append_assoc x1]
            exact htw_app ha1
          rw [htw_y] at hby ⊢; rw [← htw_x] at hby ⊢; exact hprex hby
        · have ha_not2 : a ∉ x2 := by
            rcases hx2b with rfl | rfl
            · simp [hab]
            · simp
          have htw_x : x.takeWhile (· ≠ a) = x1 ++ x2 ++ x3.takeWhile (· ≠ a) := by
            rw [hxEq, List.takeWhile_append_of_pos (fun z hz ↦ by
              simp only [decide_eq_true_eq]
              rcases List.mem_append.mp hz with h | h
              · exact fun h' ↦ ha1 (h' ▸ h)
              · exact fun h' ↦ ha_not2 (h' ▸ h))]
          have htw_y : (x1 ++ [u1] ++ x2 ++ [u2] ++ x3).takeWhile (· ≠ a) =
              x1 ++ [u1] ++ x2 ++ [u2] ++ x3.takeWhile (· ≠ a) := by
            rw [List.takeWhile_append_of_pos (fun z hz ↦ by
              simp only [decide_eq_true_eq]
              simp only [List.mem_append, List.mem_singleton] at hz
              rcases hz with ((h | rfl) | h) | rfl
              · exact fun h' ↦ ha1 (h' ▸ h)
              · exact hu_ne_a.1
              · exact fun h' ↦ ha_not2 (h' ▸ h)
              · exact hu_ne_a.2)]
          rw [htw_y] at hby ⊢
          have hbx_tw : b ∈ x.takeWhile (· ≠ a) := by
            rw [htw_x]
            simp only [List.mem_append, List.mem_singleton] at hby ⊢
            rcases hby with (((h | h) | h) | h) | h
            · exact Or.inl (Or.inl h)
            · exfalso; rcases hu12 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hbc h; exact hbd h]
            · exact Or.inl (Or.inr h)
            · exfalso; rcases hu12 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hbd h; exact hbc h]
            · exact Or.inr h
          have hp := hprex hbx_tw
          rw [htw_x] at hp
          rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
              hcd, hcd.symm, ↓reduceIte] at hp ⊢ <;> omega
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [p1, List.mem_singleton] at hctx; subst hctx
        refine ⟨by rw [hcnt a]; simpa [hac.symm, had.symm] using hax,
          by rw [hcnt b]; simpa [hbc.symm, hbd.symm] using hbx,
          by rw [hcnt c, hcnt d]; simp [hcd, hcd.symm]; omega, fun hby ↦ ?_⟩
        rcases hx2S with rfl | rfl | rfl
        · -- `x2 = [a, b]`: `b` is strictly AFTER `a`, so `b ∉ y.takeWhile (· ≠ a)`!
          exfalso
          have ha1 : a ∉ x1 := by
            have h1 := congrArg (List.count a) hxEq
            rw [hax] at h1; simp [hab.symm] at h1; exact List.count_eq_zero.mp (by omega)
          have hb1 : b ∉ x1 := by
            have h1 := congrArg (List.count b) hxEq
            rw [hbx] at h1; simp [hab] at h1; exact List.count_eq_zero.mp (by omega)
          have htw_y : (x1 ++ [c] ++ [a, b] ++ [d] ++ x3).takeWhile (· ≠ a) = x1 ++ [c] := by
            rw [show x1 ++ [c] ++ [a, b] ++ [d] ++ x3 = (x1 ++ [c]) ++ (a :: ([b, d] ++ x3)) by
                simp [List.append_assoc],
              List.takeWhile_append_of_pos (fun z hz ↦ by
                simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton] at hz ⊢
                rcases hz with h | rfl
                · exact fun h' ↦ ha1 (h' ▸ h)
                · exact hac.symm)]
            simp
          rw [htw_y, List.mem_append, List.mem_singleton] at hby
          rcases hby with h | h
          · exact hb1 h
          · exact hbc h
        · exact hstep_same (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) hby
        · exact hstep_same (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) hby
      · simp only [p2, List.mem_singleton] at hctx; subst hctx
        refine ⟨by rw [hcnt a]; simpa [hac.symm, had.symm] using hax,
          by rw [hcnt b]; simpa [hbc.symm, hbd.symm] using hbx,
          by rw [hcnt c, hcnt d]; simp [hcd, hcd.symm]; omega, fun hby ↦ ?_⟩
        exact hstep_same (Or.inr ⟨rfl, rfl⟩) hx2S hby
  -- Witness words in `intLanguage G`:
  have hgen1 : ∀ n : ℕ, wordPow [c] n ++ [a, b] ++ wordPow [d] n ∈ intLanguage G := by
    intro n
    induction n with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ n ih =>
      have hrew : wordPow [c] (n + 1) ++ [a, b] ++ wordPow [d] (n + 1) =
          wordPow [c] n ++ [c] ++ [a, b] ++ [d] ++ wordPow [d] n := by
        rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] n, [a, b], wordPow [d] n, rfl,
        p1, by simp [G], Or.inl rfl, ([c], [d]), by simp [p1], rfl⟩)
  have hgen2 : ∀ p0 q0 : ℕ,
      wordPow [d] p0 ++ wordPow [c] q0 ++ [b] ++ wordPow [d] q0 ++ wordPow [c] p0 ++ [a] ∈
        intLanguage G := by
    intro p0 q0
    have hp_part : ∀ p0 : ℕ, wordPow [d] p0 ++ [b] ++ wordPow [c] p0 ++ [a] ∈ intLanguage G := by
      intro p0
      induction p0 with
      | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
      | succ p0 ih =>
        have hrew : wordPow [d] (p0 + 1) ++ [b] ++ wordPow [c] (p0 + 1) ++ [a] =
            wordPow [d] p0 ++ [d] ++ [b] ++ [c] ++ (wordPow [c] p0 ++ [a]) := by
          rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
        rw [hrew]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [d] p0, [b],
          wordPow [c] p0 ++ [a], by simp [List.append_assoc], p2, by simp [G], Or.inl rfl,
          ([d], [c]), by simp [p2], rfl⟩)
    induction q0 with
    | zero => simpa [wordPow_zero, List.append_assoc] using hp_part p0
    | succ q0 ih =>
      have hrew : wordPow [d] p0 ++ wordPow [c] (q0 + 1) ++ [b] ++ wordPow [d] (q0 + 1) ++
            wordPow [c] p0 ++ [a] =
          (wordPow [d] p0 ++ wordPow [c] q0) ++ [c] ++ [b] ++ [d] ++
            (wordPow [d] q0 ++ wordPow [c] p0 ++ [a]) := by
        rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [d] p0 ++ wordPow [c] q0, [b],
        wordPow [d] q0 ++ wordPow [c] p0 ++ [a], by simp [List.append_assoc], p1, by simp [G],
        Or.inr (Or.inl rfl), ([c], [d]), by simp [p1], rfl⟩)
  intro hCirc
  rw [mem_ic_iff] at hCirc
  rcases hCirc with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  let M : ℕ := grammarMaxSize G' + 2
  let w : List α := wordPow [c] M ++ [a, b] ++ wordPow [d] M
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hgen1 M
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 2 * M + 2 := by simp [w, wordPow_singleton]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hrot := (isCircularOn_iff.mp (mem_circ_iff.mp (hValid'.2 p hp).2.1).choose_spec).2
  obtain ⟨hax, hbx, hcdx, _⟩ := hInv x (hEq' ▸ hxG')
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hac.symm, hab.symm, had.symm]
  have hcb_w : w.count b = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hbc.symm, hab, hbd.symm]
  have hcc_w : w.count c = M := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
  have hcd_w : w.count d = M := by
    simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have ha_not : a ∉ ctx.1 ∧ a ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt a; omega),
     List.count_eq_zero.mp (by have := hcnt a; omega)⟩
  have hb_not : b ∉ ctx.1 ∧ b ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt b; omega),
     List.count_eq_zero.mp (by have := hcnt b; omega)⟩
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hcd_in : c ∈ ctx.1 ++ ctx.2 ∧ d ∈ ctx.1 ++ ctx.2 := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
    have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
    simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      wordPow_singleton, List.mem_replicate] at hzw
    rcases hzw with (⟨_, hzc⟩ | hza | hzb) | ⟨_, hzd⟩
    · rw [hzc] at hz
      exact ⟨hz, List.count_pos_iff.mp (by
        have h1 := List.count_pos_iff.mpr hz
        rw [List.count_append] at h1 ⊢; have := hcnt c; have := hcnt d; omega)⟩
    · rw [hza] at hz
      rcases List.mem_append.mp hz with h | h
      · exact False.elim (ha_not.1 h)
      · exact False.elim (ha_not.2 h)
    · rw [hzb] at hz
      rcases List.mem_append.mp hz with h | h
      · exact False.elim (hb_not.1 h)
      · exact False.elim (hb_not.2 h)
    · rw [hzd] at hz
      exact ⟨List.count_pos_iff.mp (by
        have h1 := List.count_pos_iff.mpr hz
        rw [List.count_append] at h1 ⊢; have := hcnt c; have := hcnt d; omega), hz⟩
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then c else if i = M then a else if i = M + 1 then b else d := by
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
  have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → i < M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · omega
    · exact False.elim (hac hwi)
    · exact False.elim (hbc hwi)
    · exact False.elim (hcd hwi.symm)
  have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → M + 2 ≤ i := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hcd hwi)
    · exact False.elim (had hwi)
    · exact False.elim (hbd hwi)
    · omega
  have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
  have hnb1 : ¬ (c ∈ ctx.1 ∧ d ∈ ctx.1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
    have hlt1 : x1.length + i1 < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hlt2 : x1.length + i2 < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hw1 : w[x1.length + i1]'hlt1 = c := by
      have hg := congrArg (fun l ↦ l[x1.length + i1]?) hwx1
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
        Option.some.injEq] at hg
      exact hg.trans hi1Eq
    have hw2 : w[x1.length + i2]'hlt2 = d := by
      have hg := congrArg (fun l ↦ l[x1.length + i2]?) hwx1
      rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
        Option.some.injEq] at hg
      exact hg.trans hi2Eq
    have := hloc_c _ hlt1 hw1; have := hloc_d _ hlt2 hw2
    have ha_idx : M - x1.length < ctx.1.length := by omega
    have hltM : M < w.length := by simp [w, wordPow_singleton]
    have hwa : w[M]'hltM = a := by rw [hw_get]; simp
    have hg := congrArg (fun l ↦ l[M]?) hwx1
    rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : x1.length ≤ M),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not.1 (hg ▸ List.getElem_mem ha_idx)
  have hnb2 : ¬ (c ∈ ctx.2 ∧ d ∈ ctx.2) := by
    rintro ⟨h1, h2⟩
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
    let off := (x1 ++ ctx.1 ++ x2).length
    have hlt1 : off + i1 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
    have hlt2 : off + i2 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
    have hw1 : w[off + i1]'hlt1 = c := by
      have hg := congrArg (fun l ↦ l[off + i1]?) hwx2
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
        Option.some.injEq] at hg
      exact hg.trans hi1Eq
    have hw2 : w[off + i2]'hlt2 = d := by
      have hg := congrArg (fun l ↦ l[off + i2]?) hwx2
      rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
        Option.some.injEq] at hg
      exact hg.trans hi2Eq
    have := hloc_c _ hlt1 hw1; have := hloc_d _ hlt2 hw2
    have ha_idx : M - off < ctx.2.length := by omega
    have hltM : M < w.length := by simp [w, wordPow_singleton]
    have hwa : w[M]'hltM = a := by rw [hw_get]; simp
    have hg := congrArg (fun l ↦ l[M]?) hwx2
    rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : off ≤ M),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not.2 (hg ▸ List.getElem_mem ha_idx)
  have hc1 : c ∈ ctx.1 := by
    rcases List.mem_append.mp hcd_in.1 with h1 | h1
    · exact h1
    · rcases List.mem_append.mp hcd_in.2 with h2 | h2
      · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp h2
        obtain ⟨ic', hic', hic'Eq⟩ := List.mem_iff_getElem.mp h1
        have hltD : x1.length + id' < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hltC : (x1 ++ ctx.1 ++ x2).length + ic' < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hwd : w[x1.length + id']'hltD = d := by
          have hg := congrArg (fun l ↦ l[x1.length + id']?) hwx1
          rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
            Option.some.injEq] at hg
          exact hg.trans hid'Eq
        have hwc : w[(x1 ++ ctx.1 ++ x2).length + ic']'hltC = c := by
          have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ic']?) hwx2
          rw [List.getElem?_eq_getElem hltC, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hic', List.getElem?_eq_getElem hic',
            Option.some.injEq] at hg
          exact hg.trans hic'Eq
        have hc_lt := hloc_c _ hltC hwc
        have hd_ge := hloc_d _ hltD hwd
        simp only [List.length_append] at hc_lt; omega
      · exact False.elim (hnb2 ⟨h1, h2⟩)
  have hd2 : d ∈ ctx.2 := by
    rcases List.mem_append.mp hcd_in.2 with h2 | h2
    · exact False.elim (hnb1 ⟨hc1, h2⟩)
    · exact h2
  have hd_not1 : d ∉ ctx.1 := fun h ↦ hnb1 ⟨hc1, h⟩
  have h1le : (x1 ++ ctx.1).length ≤ M := by
    obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
    have hltc : x1.length + ic < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hwc : w[x1.length + ic]'hltc = c := by
      have hg := congrArg (fun l ↦ l[x1.length + ic]?) hwx1
      rw [List.getElem?_eq_getElem hltc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
        Option.some.injEq] at hg
      exact hg.trans hicEq
    have := hloc_c _ hltc hwc
    by_contra hgtM
    have ha_idx : M - x1.length < ctx.1.length := by simp only [List.length_append] at hgtM; omega
    have hltM : M < w.length := by simp [w, wordPow_singleton]
    have hwa : w[M]'hltM = a := by rw [hw_get]; simp
    have hg := congrArg (fun l ↦ l[M]?) hwx1
    rw [List.getElem?_eq_getElem hltM, hwa, List.getElem?_append_right (by omega : x1.length ≤ M),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not.1 (hg ▸ List.getElem_mem ha_idx)
  have h2ge : M + 2 ≤ (x1 ++ ctx.1 ++ x2).length := by
    obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp hd2
    let off := (x1 ++ ctx.1 ++ x2).length
    have hltd : off + id' < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
    have hwd : w[off + id']'hltd = d := by
      have hg := congrArg (fun l ↦ l[off + id']?) hwx2
      rw [List.getElem?_eq_getElem hltd, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hid', List.getElem?_eq_getElem hid',
        Option.some.injEq] at hg
      exact hg.trans hid'Eq
    have := hloc_d _ hltd hwd
    by_contra hltB
    have hb_idx : M + 1 - off < ctx.2.length := by omega
    have hltB' : M + 1 < w.length := by simp [w, wordPow_singleton]
    have hwb : w[M + 1]'hltB' = b := by rw [hw_get]; simp
    have hg := congrArg (fun l ↦ l[M + 1]?) hwx2
    rw [List.getElem?_eq_getElem hltB', hwb, List.getElem?_append_right (by omega : off ≤ M + 1),
      List.getElem?_append_left hb_idx, List.getElem?_eq_getElem hb_idx, Option.some.injEq] at hg
    exact hb_not.2 (hg ▸ List.getElem_mem hb_idx)
  let p0 := M - (x1 ++ ctx.1).length
  let q0 := (x1 ++ ctx.1 ++ x2).length - (M + 2)
  have hx2Eq : x2 = (wordPow [c] p0 ++ [a]) ++ ([b] ++ wordPow [d] q0) := by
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
  have hy2S : [b] ++ wordPow [d] q0 ++ wordPow [c] p0 ++ [a] ∈ p.selection := by
    rw [hx2Eq] at hx2S
    simpa [List.append_assoc] using hrot (wordPow [c] p0 ++ [a]) ([b] ++ wordPow [d] q0) hx2S
  let z1 := wordPow [d] p0 ++ wordPow [c] q0
  let y2 := [b] ++ wordPow [d] q0 ++ wordPow [c] p0 ++ [a]
  have hzG' : z1 ++ y2 ++ [] ∈ intLanguage G' := by
    rw [hEq']; simpa [z1, y2, List.append_assoc] using hgen2 p0 q0
  have hbadG : z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ [] ∈ intLanguage G := by
    rw [← hEq']
    exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, y2, [], rfl, p, hp, hy2S,
      ctx, hctx, rfl⟩)
  have htw_bad : (z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ []).takeWhile (· ≠ a) =
      z1 ++ ctx.1 ++ [b] ++ wordPow [d] q0 ++ wordPow [c] p0 := by
    have hrew : z1 ++ ctx.1 ++ y2 ++ ctx.2 ++ [] =
        (z1 ++ ctx.1 ++ [b] ++ wordPow [d] q0 ++ wordPow [c] p0) ++ (a :: ctx.2) := by
      simp [y2, List.append_assoc]
    rw [hrew, List.takeWhile_append_of_pos (fun z hz ↦ by
      simp only [decide_eq_true_eq, z1, List.mem_append, wordPow_singleton, List.mem_replicate,
        List.mem_singleton] at hz ⊢
      rcases hz with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | h) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact had.symm
      · exact hac.symm
      · exact fun h' ↦ ha_not.1 (h' ▸ h)
      · exact hab.symm
      · exact had.symm
      · exact hac.symm)]
    simp
  have hpre := (hInv _ hbadG).2.2.2 (by rw [htw_bad]; simp)
  rw [htw_bad] at hpre
  have hcc1 : 1 ≤ ctx.1.count c := List.count_pos_iff.mpr hc1
  have hcd1 : ctx.1.count d = 0 := List.count_eq_zero.mpr hd_not1
  simp only [z1, List.count_append, hcd1, wordPow_singleton, List.count_replicate,
    beq_self_eq_true, beq_iff_eq, hcd, hcd.symm, hbc, hbd, ↓reduceIte, List.count_singleton]
    at hpre
  omega


end Papers.arxiv_2208_14725
