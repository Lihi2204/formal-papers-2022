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
# Internal Contextual Grammars: Suffix-Closed vs. Definite Separation (Figure 3, Part E)

This module proves `ic_suf_not_def` (`∃ L, L ∈ IC SUF ∧ L ∉ IC DEF`), needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1146, 1155-1156`) of Dassow and Truthe (`arXiv:2208.14725`).
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-! ## `IC SUF \ IC DEF ≠ ∅` -/

/-- Helper: splitting a list at its unique occurrence of `b` when `count b = 1`. -/
private theorem exists_split_one_b {b : α} [DecidableEq α] :
    ∀ w : List α, w.count b = 1 →
      ∃ u0 u1 : List α, b ∉ u0 ∧ b ∉ u1 ∧ w = u0 ++ [b] ++ u1 := by
  intro w
  induction w with
  | nil => simp
  | cons x xs ih =>
    intro hc
    by_cases hxb : x = b
    · subst hxb
      have hxs0 : xs.count x = 0 := by simp at hc; omega
      exact ⟨[], xs, by simp, List.count_eq_zero.mp hxs0, by simp⟩
    · have hxs1 : xs.count b = 1 := by
        rw [List.count_cons_of_ne hxb] at hc; exact hc
      obtain ⟨u0, u1, hu0, hu1, rfl⟩ := ih hxs1
      exact ⟨x :: u0, u1, fun h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact hxb rfl
        · exact hu0 h', hu1, by simp [List.cons_append]⟩

/-- Helper: splitting a list at its two occurrences of `b` when `count b = 2`. -/
private theorem exists_split_two_b {b : α} [DecidableEq α] :
    ∀ w : List α, w.count b = 2 →
      ∃ u0 u1 u2 : List α, b ∉ u0 ∧ b ∉ u1 ∧ b ∉ u2 ∧ w = u0 ++ [b] ++ u1 ++ [b] ++ u2 := by
  intro w
  induction w with
  | nil => simp
  | cons x xs ih =>
    intro hc
    by_cases hxb : x = b
    · subst hxb
      have hxs1 : xs.count x = 1 := by simp at hc; omega
      obtain ⟨u1, u2, hu1, hu2, rfl⟩ := exists_split_one_b xs hxs1
      exact ⟨[], u1, u2, by simp, hu1, hu2, by simp⟩
    · have hxs2 : xs.count b = 2 := by
        rw [List.count_cons_of_ne hxb] at hc; exact hc
      obtain ⟨u0, u1, u2, hu0, hu1, hu2, rfl⟩ := ih hxs2
      exact ⟨x :: u0, u1, u2, fun h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact hxb rfl
        · exact hu0 h', hu1, hu2, by simp [List.cons_append]⟩

/-- Helper: uniqueness of the two-`b` decomposition of a list. -/
private theorem split_two_b_unique {b : α} {u0 u1 u2 v0 v1 v2 : List α}
    (hu0 : b ∉ u0) (hu1 : b ∉ u1) (hv0 : b ∉ v0) (hv1 : b ∉ v1)
    (hEq : u0 ++ [b] ++ u1 ++ [b] ++ u2 = v0 ++ [b] ++ v1 ++ [b] ++ v2) :
    u0 = v0 ∧ u1 = v1 ∧ u2 = v2 := by
  classical
  have h1 : ∀ {p0 p1 q0 q1 : List α}, b ∉ p0 → b ∉ q0 →
      p0 ++ [b] ++ p1 = q0 ++ [b] ++ q1 → p0 = q0 ∧ p1 = q1 := by
    intro p0 p1 q0 q1 hp0 hq0 h
    have htw := congrArg (List.takeWhile (· ≠ b)) h
    have hL : List.takeWhile (· ≠ b) (p0 ++ [b] ++ p1) = p0 := by
      rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
        simp only [decide_eq_true_eq]; exact fun h' ↦ hp0 (h' ▸ hz))]
      simp
    have hR : List.takeWhile (· ≠ b) (q0 ++ [b] ++ q1) = q0 := by
      rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
        simp only [decide_eq_true_eq]; exact fun h' ↦ hq0 (h' ▸ hz))]
      simp
    rw [hL, hR] at htw
    subst htw
    exact ⟨rfl, List.append_cancel_left h⟩
  have hA := h1 hu0 hv0 (show u0 ++ [b] ++ (u1 ++ [b] ++ u2) = v0 ++ [b] ++ (v1 ++ [b] ++ v2) by
    simpa [List.append_assoc] using hEq)
  have hB := h1 hu1 hv1 hA.2
  exact ⟨hA.1, hB.1, hB.2⟩

/-- There exists a language in `IC SUF \ IC DEF` (Figure 3, `main.tex:1146, 1155-1156`). -/
theorem ic_suf_not_def {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ L : Language α, L ∈ IC SUF ∧ L ∉ IC DEF := by
  classical
  let V : Finset α := {a, b, c, d}
  let Vnb : Finset α := {a, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  let S : Language α := {w : List α | w ∈ alphabetStar V ∧ w.count b ≤ 1}
  let p0 : SelectionPair α := ⟨S, [([a], [c]), ([c], [d])]⟩
  let G : ContextualGrammar α := ⟨V, [p0], [[b, b]]⟩
  have hS_eq : S = alphabetStar Vnb + (alphabetStar Vnb * ({[b]} : Language α) *
      alphabetStar Vnb) := by
    ext w
    simp only [Language.mem_add, Language.mem_mul]
    constructor
    · rintro ⟨hwV, hcnt⟩
      by_cases hb0 : w.count b = 0
      · left
        refine mem_alphabetStar.mpr (fun z hz ↦ ?_)
        have hzv := mem_alphabetStar.mp hwV z hz
        have hzb : z ≠ b := fun h ↦ List.count_eq_zero.mp hb0 (h ▸ hz)
        simp only [V, Vnb, Finset.mem_insert, Finset.mem_singleton] at hzv ⊢
        rcases hzv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hzb rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · right
        have hb1 : w.count b = 1 := by omega
        obtain ⟨u0, u1, hu0, hu1, rfl⟩ := exists_split_one_b w hb1
        have hmem_nb : ∀ {u : List α}, u ∈ alphabetStar V → b ∉ u → u ∈ alphabetStar Vnb := by
          intro u huV hbu
          refine mem_alphabetStar.mpr (fun z hz ↦ ?_)
          have hzv := mem_alphabetStar.mp huV z hz
          simp only [V, Vnb, Finset.mem_insert, Finset.mem_singleton] at hzv ⊢
          rcases hzv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hbu hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hparts := append_mem_alphabetStar.mp hwV
        have hparts1 := append_mem_alphabetStar.mp hparts.1
        exact ⟨u0 ++ [b], ⟨u0, hmem_nb hparts1.1 hu0, [b], rfl, rfl⟩,
          u1, hmem_nb hparts.2 hu1, rfl⟩
    · rintro (hw | ⟨_, ⟨u0, hu0, _, rfl, rfl⟩, u1, hu1, rfl⟩)
      · have hnb : b ∉ w := fun hb ↦ by
          have := mem_alphabetStar.mp hw b hb
          simp only [Vnb, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact hab h.symm
          · exact hbc h
          · exact hbd h
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            have := mem_alphabetStar.mp hw z hz
            simp only [Vnb, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> first | exact haV | exact hcV | exact hdV),
          by rw [List.count_eq_zero.mpr hnb]; omega⟩
      · have hnb : ∀ {u : List α}, u ∈ alphabetStar Vnb → b ∉ u := fun hu hb ↦ by
          have := mem_alphabetStar.mp hu b hb
          simp only [Vnb, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact hab h.symm
          · exact hbc h
          · exact hbd h
        have hsub : ∀ {u : List α}, u ∈ alphabetStar Vnb → u ∈ alphabetStar V := fun hu ↦
          mem_alphabetStar.mpr (fun z hz ↦ by
            have := mem_alphabetStar.mp hu z hz
            simp only [Vnb, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> first | exact haV | exact hcV | exact hdV)
        refine ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨hsub hu0,
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩, hsub hu1⟩, ?_⟩
        simp [List.count_eq_zero.mpr (hnb hu0), List.count_eq_zero.mpr (hnb hu1)]
  have hS_reg : S.IsRegular := by
    rw [hS_eq]
    exact Cslib.Language.IsRegular.add (isRegular_alphabetStar Vnb)
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (isRegular_alphabetStar Vnb)
          (Cslib.Language.IsRegular.char b))
        (isRegular_alphabetStar Vnb))
  have hS_suf : S ∈ SUF := by
    refine mem_suf_iff.mpr ⟨V, isSuffixClosedOn_iff.mpr ⟨isRegularOn_iff.mpr
      ⟨overAlphabet_iff.mpr (fun w hw ↦ hw.1), hS_reg⟩, fun x y hxy ↦ ?_⟩⟩
    exact ⟨(append_mem_alphabetStar.mp hxy.1).2, by
      have := hxy.2; simp only [List.count_append] at this; omega⟩
  have hValid : ValidGrammar SUF G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ by
        simp only [G, List.mem_singleton] at hw; subst hw
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> exact hbV),
      fun q hq ↦ ?_⟩
    simp only [G, List.mem_singleton] at hq; subst hq
    refine ⟨overAlphabet_iff.mpr (fun w hw ↦ hw.1), hS_suf, fun ctx hctx ↦ ?_⟩
    simp only [p0, List.mem_cons, List.not_mem_nil, or_false] at hctx
    rcases hctx with rfl | rfl
    · exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ haV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV)⟩
    · exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  -- Core invariant on `intLanguage G`
  have hInv : ∀ w ∈ intLanguage G,
      w.count b = 2 ∧ w.count c = w.count a + w.count d ∧
      ∀ u0 u1 u2 : List α, b ∉ u0 → b ∉ u1 → b ∉ u2 →
        w = u0 ++ [b] ++ u1 ++ [b] ++ u2 →
        u0.count a + u0.count d + u1.count d ≤ u0.count c + u1.count c := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_singleton] at hx; subst hx
      refine ⟨by simp, by simp [hab.symm, hbc, hbd], fun u0 u1 u2 hu0 hu1 hu2 hEq ↦ ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := split_two_b_unique hu0 hu1 (by simp) (by simp)
        (by simpa using hEq.symm : u0 ++ [b] ++ u1 ++ [b] ++ u2 = [] ++ [b] ++ [] ++ [b] ++ [])
      simp
    · intro x y _ hxI hstep
      rcases hxI with ⟨hbx, hcx, hbal⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      have hxb2 : x2.count b ≤ 1 := hx2S.2
      have hcnt : ∀ z : α, (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
          x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq; simp only [List.count_append] at h1 ⊢; omega
      have hstep_bal : ∀ {z1 z2 : α}, (z1 = a ∧ z2 = c ∨ z1 = c ∧ z2 = d) →
          ∀ u0 u1 u2 : List α, b ∉ u0 → b ∉ u1 → b ∉ u2 →
            x1 ++ [z1] ++ x2 ++ [z2] ++ x3 = u0 ++ [b] ++ u1 ++ [b] ++ u2 →
            u0.count a + u0.count d + u1.count d ≤ u0.count c + u1.count c := by
        intro z1 z2 hz12 u0 u1 u2 hu0 hu1 hu2 hEq
        have hz_nb : z1 ≠ b ∧ z2 ≠ b := by
          rcases hz12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, hbc.symm⟩
          · exact ⟨hbc.symm, hbd.symm⟩
        have hsum_b : x1.count b + x2.count b + x3.count b = 2 := by
          have := congrArg (List.count b) hxEq; simp only [List.count_append] at this; omega
        have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
          (List.mem_append.mp h).elim hp hq
        have hnot_z1 : b ∉ ([z1] : List α) := by simp [hz_nb.1.symm]
        have hnot_z2 : b ∉ ([z2] : List α) := by simp [hz_nb.2.symm]
        -- Case split on `(x1.count b, x2.count b)`:
        have hcb : (x1.count b = 2 ∧ x2.count b = 0 ∧ x3.count b = 0) ∨
            (x1.count b = 1 ∧ x2.count b = 1 ∧ x3.count b = 0) ∨
            (x1.count b = 1 ∧ x2.count b = 0 ∧ x3.count b = 1) ∨
            (x1.count b = 0 ∧ x2.count b = 1 ∧ x3.count b = 1) ∨
            (x1.count b = 0 ∧ x2.count b = 0 ∧ x3.count b = 2) := by omega
        rcases hcb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · -- `(2, 0, 0)`: both `z1, z2` land in `u2`!
          obtain ⟨p0, p1, p2, hp0, hp1, hp2, rfl⟩ := exists_split_two_b x1 h1
          have hb2 : b ∉ x2 := List.count_eq_zero.mp h2
          have hb3 : b ∉ x3 := List.count_eq_zero.mp h3
          have hxbal := hbal p0 p1 (p2 ++ x2 ++ x3) hp0 hp1 (hnot_app (hnot_app hp2 hb2) hb3)
            (by simpa [List.append_assoc] using hxEq)
          obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0 hu1 hp0 hp1
            (by simpa [List.append_assoc] using hEq.symm :
              u0 ++ [b] ++ u1 ++ [b] ++ u2 =
                p0 ++ [b] ++ p1 ++ [b] ++ (p2 ++ [z1] ++ x2 ++ [z2] ++ x3))
          exact hxbal
        · -- `(1, 1, 0)`: `z1` lands in `u1`, `z2` lands in `u2`!
          obtain ⟨p0, p1, hp0, hp1, rfl⟩ := exists_split_one_b x1 h1
          obtain ⟨q0, q1, hq0, hq1, rfl⟩ := exists_split_one_b x2 h2
          have hb3 : b ∉ x3 := List.count_eq_zero.mp h3
          have hxbal := hbal p0 (p1 ++ q0) (q1 ++ x3) hp0 (hnot_app hp1 hq0) (hnot_app hq1 hb3)
            (by simpa [List.append_assoc] using hxEq)
          obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0 hu1 hp0
            (hnot_app (hnot_app hp1 hnot_z1) hq0)
            (by simpa [List.append_assoc] using hEq.symm :
              u0 ++ [b] ++ u1 ++ [b] ++ u2 =
                p0 ++ [b] ++ (p1 ++ [z1] ++ q0) ++ [b] ++ (q1 ++ [z2] ++ x3))
          rcases hz12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
              hac, had, hcd, ↓reduceIte] at hxbal ⊢ <;> omega
        · -- `(1, 0, 1)`: both `z1, z2` land in `u1`!
          obtain ⟨p0, p1, hp0, hp1, rfl⟩ := exists_split_one_b x1 h1
          have hb2 : b ∉ x2 := List.count_eq_zero.mp h2
          obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exists_split_one_b x3 h3
          have hxbal := hbal p0 (p1 ++ x2 ++ r0) r1 hp0 (hnot_app (hnot_app hp1 hb2) hr0) hr1
            (by simpa [List.append_assoc] using hxEq)
          obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0 hu1 hp0
            (hnot_app (hnot_app (hnot_app (hnot_app hp1 hnot_z1) hb2) hnot_z2) hr0)
            (by simpa [List.append_assoc] using hEq.symm :
              u0 ++ [b] ++ u1 ++ [b] ++ u2 =
                p0 ++ [b] ++ (p1 ++ [z1] ++ x2 ++ [z2] ++ r0) ++ [b] ++ r1)
          rcases hz12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
              hac, had, hcd, hcd.symm, ↓reduceIte] at hxbal ⊢ <;> omega
        · -- `(0, 1, 1)`: `z1` lands in `u0`, `z2` lands in `u1`!
          have hb1 : b ∉ x1 := List.count_eq_zero.mp h1
          obtain ⟨q0, q1, hq0, hq1, rfl⟩ := exists_split_one_b x2 h2
          obtain ⟨r0, r1, hr0, hr1, rfl⟩ := exists_split_one_b x3 h3
          have hxbal := hbal (x1 ++ q0) (q1 ++ r0) r1 (hnot_app hb1 hq0) (hnot_app hq1 hr0) hr1
            (by simpa [List.append_assoc] using hxEq)
          obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0 hu1
            (hnot_app (hnot_app hb1 hnot_z1) hq0) (hnot_app (hnot_app hq1 hnot_z2) hr0)
            (by simpa [List.append_assoc] using hEq.symm :
              u0 ++ [b] ++ u1 ++ [b] ++ u2 =
                (x1 ++ [z1] ++ q0) ++ [b] ++ (q1 ++ [z2] ++ r0) ++ [b] ++ r1)
          rcases hz12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
              hac, had, hcd, hac.symm, hcd.symm, ↓reduceIte] at hxbal ⊢ <;> omega
        · -- `(0, 0, 2)`: both `z1, z2` land in `u0`!
          have hb1 : b ∉ x1 := List.count_eq_zero.mp h1
          have hb2 : b ∉ x2 := List.count_eq_zero.mp h2
          obtain ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩ := exists_split_two_b x3 h3
          have hxbal := hbal (x1 ++ x2 ++ r0) r1 r2 (hnot_app (hnot_app hb1 hb2) hr0) hr1 hr2
            (by simpa [List.append_assoc] using hxEq)
          obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0 hu1
            (hnot_app (hnot_app (hnot_app (hnot_app hb1 hnot_z1) hb2) hnot_z2) hr0) hr1
            (by simpa [List.append_assoc] using hEq.symm :
              u0 ++ [b] ++ u1 ++ [b] ++ u2 =
                (x1 ++ [z1] ++ x2 ++ [z2] ++ r0) ++ [b] ++ r1 ++ [b] ++ r2)
          rcases hz12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
              hac, had, hcd, hac.symm, had.symm, hcd.symm, ↓reduceIte] at hxbal ⊢ <;> omega
      simp only [p0, List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl
      · refine ⟨by rw [hcnt b]; simpa [hab, hbc.symm] using hbx,
          by rw [hcnt c, hcnt a, hcnt d]; simp [hac, hac.symm, had, hcd]; omega,
          hstep_bal (Or.inl ⟨rfl, rfl⟩)⟩
      · refine ⟨by rw [hcnt b]; simpa [hbc.symm, hbd.symm] using hbx,
          by rw [hcnt c, hcnt a, hcnt d]; simp [hac.symm, had.symm, hcd, hcd.symm]; omega,
          hstep_bal (Or.inr ⟨rfl, rfl⟩)⟩
  -- Witness generators in `intLanguage G`:
  have hgen1 : ∀ m : ℕ, wordPow [a] m ++ [b] ++ wordPow [c] m ++ [b] ∈ intLanguage G := by
    intro m
    induction m with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ m ih =>
      have hrew : wordPow [a] (m + 1) ++ [b] ++ wordPow [c] (m + 1) ++ [b] =
          wordPow [a] m ++ [a] ++ [b] ++ [c] ++ (wordPow [c] m ++ [b]) := by
        rw [wordPow_succ_right [a], wordPow_succ [c]]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] m, [b],
        wordPow [c] m ++ [b], by simp [List.append_assoc], p0, by simp [G],
        ⟨mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
          by simp⟩, ([a], [c]), by simp [p0], rfl⟩)
  have hgen2 : ∀ m n : ℕ,
      wordPow [a] m ++ [b] ++ wordPow [a] n ++ wordPow [c] m ++ [b] ++ wordPow [c] n ∈
        intLanguage G := by
    intro m n
    induction n with
    | zero => simpa [wordPow_zero, List.append_assoc] using hgen1 m
    | succ n ih =>
      have hrew : wordPow [a] m ++ [b] ++ wordPow [a] (n + 1) ++ wordPow [c] m ++ [b] ++
            wordPow [c] (n + 1) =
          (wordPow [a] m ++ [b] ++ wordPow [a] n) ++ [a] ++ (wordPow [c] m ++ [b]) ++ [c] ++
            wordPow [c] n := by
        rw [wordPow_succ_right [a], wordPow_succ [c]]; simp [List.append_assoc]
      rw [hrew]
      refine intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] m ++ [b] ++ wordPow [a] n,
        wordPow [c] m ++ [b], wordPow [c] n, by simp [List.append_assoc], p0, by simp [G],
        ⟨append_mem_alphabetStar.mpr ⟨wordPow_singleton_mem_alphabetStar hcV m,
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩,
          by simp [wordPow_singleton, List.count_replicate, hbc.symm]⟩,
        ([a], [c]), by simp [p0], rfl⟩)
  have hgen3 : ∀ m : ℕ, [b, b] ++ wordPow [a] m ++ wordPow [c] m ∈ intLanguage G := by
    intro m
    induction m with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ m ih =>
      have hrew : [b, b] ++ wordPow [a] (m + 1) ++ wordPow [c] (m + 1) =
          ([b, b] ++ wordPow [a] m) ++ [a] ++ [] ++ [c] ++ wordPow [c] m := by
        rw [wordPow_succ_right [a], wordPow_succ [c]]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨[b, b] ++ wordPow [a] m, [],
        wordPow [c] m, by simp, p0, by simp [G],
        ⟨nil_mem_alphabetStar V, by simp⟩, ([a], [c]), by simp [p0], rfl⟩)
  have hgen4 : ∀ m q : ℕ,
      wordPow [a] m ++ [b] ++ wordPow [c] m ++ [b] ++ wordPow [c] q ++ wordPow [d] q ∈
        intLanguage G := by
    intro m q
    induction q with
    | zero => simpa [wordPow_zero, List.append_assoc] using hgen1 m
    | succ q ih =>
      have hrew : wordPow [a] m ++ [b] ++ wordPow [c] m ++ [b] ++ wordPow [c] (q + 1) ++
            wordPow [d] (q + 1) =
          (wordPow [a] m ++ [b] ++ wordPow [c] m ++ [b] ++ wordPow [c] q) ++ [c] ++ [] ++ [d] ++
            wordPow [d] q := by
        rw [wordPow_succ_right [c], wordPow_succ [d]]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr
        ⟨wordPow [a] m ++ [b] ++ wordPow [c] m ++ [b] ++ wordPow [c] q, [], wordPow [d] q,
          by simp [List.append_assoc], p0, by simp [G],
          ⟨nil_mem_alphabetStar V, by simp⟩, ([c], [d]), by simp [p0], rfl⟩)
  -- `intLanguage G ∉ IC DEF`
  intro hDef
  rw [mem_ic_iff] at hDef
  rcases hDef with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  have hDefK : ∀ p : SelectionPair α, ∃ k : ℕ, ∃ U : Finset α,
      p ∈ G'.rules → OverAlphabet U p.selection ∧
        ∀ u v1 v2 : List α, v1 ∈ alphabetStar U → v2 ∈ alphabetStar U →
          k ≤ u.length → (v1 ++ u ∈ p.selection ↔ v2 ++ u ∈ p.selection) := by
    intro p
    by_cases hp : p ∈ G'.rules
    · obtain ⟨U, hOn⟩ := mem_def_iff.mp (hValid'.2 p hp).2.1
      obtain ⟨A, B, hAU, hBU, hEqS⟩ := isDefiniteOn_iff.mp hOn
      let k := max (A.sup List.length) (B.sup List.length) + 1
      have hO : OverAlphabet U p.selection := isDefiniteOn_overAlphabet hOn
      refine ⟨k, U, fun _ ↦ ⟨hO, fun u v1 v2 hv1 hv2 hku ↦ ?_⟩⟩
      have hdir : ∀ w1 w2 : List α, w1 ∈ alphabetStar U → w2 ∈ alphabetStar U →
          w1 ++ u ∈ p.selection → w2 ++ u ∈ p.selection := by
        intro w1 w2 hw1 hw2 hmem
        rw [hEqS] at hmem ⊢
        rcases hmem with hA | ⟨s, hsU, t, htB, hst⟩
        · exfalso
          have hle := Finset.le_sup (f := List.length) hA
          simp only [List.length_append] at hle; omega
        · right
          have htle : t.length ≤ u.length := by
            have := Finset.le_sup (f := List.length) htB; omega
          have ht_suf : u = u.take (u.length - t.length) ++ t := by
            have h1 := congrArg (List.drop (w1.length + (u.length - t.length))) hst
            have hlen := congrArg List.length hst
            simp only [List.length_append] at hlen
            have hL : (w1 ++ u).drop (w1.length + (u.length - t.length)) =
                u.drop (u.length - t.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                Nat.add_sub_cancel_left]
            have hR : (s ++ t).drop (w1.length + (u.length - t.length)) = t := by
              rw [show w1.length + (u.length - t.length) = s.length by omega, List.drop_left]
            rw [hL, hR] at h1
            conv_lhs => rw [← List.take_append_drop (u.length - t.length) u, h1]
          have hu_U : u ∈ alphabetStar U :=
            (append_mem_alphabetStar.mp (overAlphabet_iff.mp hO (w1 ++ u)
              (hEqS.symm ▸ Or.inr ⟨s, hsU, t, htB, hst⟩))).2
          have htk_U : u.take (u.length - t.length) ∈ alphabetStar U :=
            mem_alphabetStar.mpr (fun z hz ↦ mem_alphabetStar.mp hu_U z (List.mem_of_mem_take hz))
          exact ⟨w2 ++ u.take (u.length - t.length),
            append_mem_alphabetStar.mpr ⟨hw2, htk_U⟩, t, htB, by
              conv_lhs => rw [ht_suf]
              simp [List.append_assoc]⟩
      exact ⟨hdir v1 v2 hv1 hv2, hdir v2 v1 hv2 hv1⟩
    · exact ⟨1, ∅, fun h ↦ False.elim (hp h)⟩
  choose kFn UFn hkFn using hDefK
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
    wordPow [a] M ++ [b] ++ wordPow [a] M ++ wordPow [c] M ++ [b] ++ wordPow [c] M
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hgen2 M M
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
  obtain ⟨hbx, hcx, hbalx⟩ := hInv x (hEq' ▸ hxG')
  obtain ⟨hOp, hdefp⟩ := hkFn p hp
  have hkp := hleK p hp
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm]; omega
  have hcb_w : w.count b = 2 := by
    simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm]
  have hcc_w : w.count c = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hbc]; omega
  have hcd_w : w.count d = 0 := by
    simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have hb_not : b ∉ ctx.1 ∧ b ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt b; omega),
     List.count_eq_zero.mp (by have := hcnt b; omega)⟩
  have hd_not : d ∉ ctx.1 ∧ d ∉ ctx.2 :=
    ⟨List.count_eq_zero.mp (by have := hcnt d; omega),
     List.count_eq_zero.mp (by have := hcnt d; omega)⟩
  have hdx0 : x.count d = 0 := by have := hcnt d; omega
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hac_eq : ctx.1.count a + ctx.2.count a = ctx.1.count c + ctx.2.count c := by
    have := hcnt a; have := hcnt c; omega
  have hw_ac : ∀ z ∈ ctx.1 ++ ctx.2, z = a ∨ z = c := fun z hz ↦ by
    have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
    simp only [w, List.mem_append, List.mem_singleton, wordPow_singleton, List.mem_replicate] at hzw
    rcases hzw with ((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact False.elim ((List.mem_append.mp hz).elim hb_not.1 hb_not.2)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((List.mem_append.mp hz).elim hb_not.1 hb_not.2)
    · exact Or.inr rfl
  have hac_pos : 1 ≤ ctx.1.count a + ctx.2.count a := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
    rcases hw_ac z hz with rfl | rfl
    · have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
    · have := List.count_pos_iff.mpr hz; rw [List.count_append] at this; omega
  -- Helper for `w[i]`
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then a else if i = M then b else if i < 2 * M + 1 then a else
        if i < 3 * M + 1 then c else if i = 3 * M + 1 then b else c := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i = M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [h2, lt_self_iff_false, ↓reduceIte, List.length_replicate, Nat.sub_self,
          List.getElem_cons_zero]
      · by_cases h3 : i < 2 * M + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · by_cases h4 : i < 3 * M + 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [h1, h2, h3, h4]
          · by_cases h5 : i = 3 * M + 1
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [h5, show ¬ 3 * M + 1 < M by omega, show 3 * M + 1 ≠ M by omega,
                show ¬ 3 * M + 1 < 2 * M + 1 by omega, show ¬ 3 * M + 1 < 3 * M + 1 by omega,
                ↓reduceIte, List.length_append, List.length_replicate, List.length_singleton,
                show 3 * M + 1 - (M + 1 + M + M) = 0 by omega, List.getElem_cons_zero]
            · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3, h4, h5]
  -- Locate `a` and `c` in `w`: all `a` have index `< 2 * M + 1`, all `c` have index `≥ 2 * M + 1`.
  have hloc_a : ∀ i (hi : i < w.length), w[i]'hi = a → i < 2 * M + 1 := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · omega
    · exact False.elim (hab hwi.symm)
    · omega
    · exact False.elim (hac hwi.symm)
    · exact False.elim (hab hwi.symm)
    · exact False.elim (hac hwi.symm)
  have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → 2 * M + 1 ≤ i := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hac hwi)
    · exact False.elim (hbc hwi)
    · exact False.elim (hac hwi)
    · omega
    · exact False.elim (hbc hwi)
    · omega
  -- Because `ctx.1` and `ctx.2` have length `≤ grammarMaxSize G' < M`, and `b ∉ ctx.1, ctx.2`:
  -- `ctx.1` cannot contain `c` if `ctx.2` contains `a` (since every `a` precedes every `c`).
  -- Moreover, each of `ctx.1` and `ctx.2` lies strictly inside one of the 3 `b`-separated blocks
  -- `u0 = [0, M)`, `u1 = (M, 3*M+1)`, `u2 = (3*M+1, 4*M+2)`.
  have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
  -- Neither `ctx.1` nor `ctx.2` can cross index `M` or `3 * M + 1` (since `w[M] = w[3*M+1] = b`).
  have hctx1_noB : ∀ j, x1.length ≤ j → j < (x1 ++ ctx.1).length → j ≠ M ∧ j ≠ 3 * M + 1 := by
    intro j hj1 hj2
    have hltj : j < w.length := by
      have := congrArg List.length hwx; simp only [List.length_append] at hj2 this ⊢; omega
    have hidx : j - x1.length < ctx.1.length := by
      simp only [List.length_append] at hj2; omega
    have hmem : w[j]'hltj ∈ ctx.1 := by
      have hg := congrArg (fun l ↦ l[j]?) hwx1
      rw [List.getElem?_eq_getElem hltj, List.getElem?_append_right hj1,
        List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, Option.some.injEq] at hg
      exact hg ▸ List.getElem_mem hidx
    constructor
    · intro hEq; subst hEq; rw [hw_get] at hmem
      simp only [lt_self_iff_false, ↓reduceIte] at hmem
      exact hb_not.1 hmem
    · intro hEq; subst hEq; rw [hw_get] at hmem
      simp only [show ¬ 3 * M + 1 < M by omega, show 3 * M + 1 ≠ M by omega,
        show ¬ 3 * M + 1 < 2 * M + 1 by omega, show ¬ 3 * M + 1 < 3 * M + 1 by omega,
        ↓reduceIte] at hmem
      exact hb_not.1 hmem
  have hctx2_noB : ∀ j, (x1 ++ ctx.1 ++ x2).length ≤ j →
      j < (x1 ++ ctx.1 ++ x2 ++ ctx.2).length → j ≠ M ∧ j ≠ 3 * M + 1 := by
    intro j hj1 hj2
    have hltj : j < w.length := by
      have := congrArg List.length hwx; simp only [List.length_append] at hj2 this ⊢; omega
    have hidx : j - (x1 ++ ctx.1 ++ x2).length < ctx.2.length := by
      simp only [List.length_append] at hj1 hj2 ⊢; omega
    have hmem : w[j]'hltj ∈ ctx.2 := by
      have hg := congrArg (fun l ↦ l[j]?) hwx2
      rw [List.getElem?_eq_getElem hltj, List.getElem?_append_right hj1,
        List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, Option.some.injEq] at hg
      exact hg ▸ List.getElem_mem hidx
    constructor
    · intro hEq; subst hEq; rw [hw_get] at hmem
      simp only [lt_self_iff_false, ↓reduceIte] at hmem
      exact hb_not.2 hmem
    · intro hEq; subst hEq; rw [hw_get] at hmem
      simp only [show ¬ 3 * M + 1 < M by omega, show 3 * M + 1 ≠ M by omega,
        show ¬ 3 * M + 1 < 2 * M + 1 by omega, show ¬ 3 * M + 1 < 3 * M + 1 by omega,
        ↓reduceIte] at hmem
      exact hb_not.2 hmem
  -- Thus `(x1 ++ ctx.1)` lies entirely in `[0, M]`, `[M+1, 3*M+1]`, or `[3*M+2, 4*M+2]`,
  -- and similarly for `ctx.2`.
  have hc1_blk : (x1 ++ ctx.1).length ≤ M ∨
      (M + 1 ≤ x1.length ∧ (x1 ++ ctx.1).length ≤ 3 * M + 1) ∨
      3 * M + 2 ≤ x1.length := by
    by_cases h1 : (x1 ++ ctx.1).length ≤ M
    · exact Or.inl h1
    · by_cases h2 : x1.length ≤ M
      · exact False.elim ((hctx1_noB M h2 (by omega)).1 rfl)
      · by_cases h3 : (x1 ++ ctx.1).length ≤ 3 * M + 1
        · exact Or.inr (Or.inl ⟨by omega, h3⟩)
        · by_cases h4 : x1.length ≤ 3 * M + 1
          · exact False.elim ((hctx1_noB (3 * M + 1) h4 (by omega)).2 rfl)
          · exact Or.inr (Or.inr (by omega))
  have hc2_blk : (x1 ++ ctx.1 ++ x2 ++ ctx.2).length ≤ M ∨
      (M + 1 ≤ (x1 ++ ctx.1 ++ x2).length ∧ (x1 ++ ctx.1 ++ x2 ++ ctx.2).length ≤ 3 * M + 1) ∨
      3 * M + 2 ≤ (x1 ++ ctx.1 ++ x2).length := by
    by_cases h1 : (x1 ++ ctx.1 ++ x2 ++ ctx.2).length ≤ M
    · exact Or.inl h1
    · by_cases h2 : (x1 ++ ctx.1 ++ x2).length ≤ M
      · exact False.elim ((hctx2_noB M h2 (by omega)).1 rfl)
      · by_cases h3 : (x1 ++ ctx.1 ++ x2 ++ ctx.2).length ≤ 3 * M + 1
        · exact Or.inr (Or.inl ⟨by omega, h3⟩)
        · by_cases h4 : (x1 ++ ctx.1 ++ x2).length ≤ 3 * M + 1
          · exact False.elim ((hctx2_noB (3 * M + 1) h4 (by omega)).2 rfl)
          · exact Or.inr (Or.inr (by omega))
  -- Count `a` and `c` inside each block:
  -- Any slice of `w` inside `[0, M]` has only `a`; inside `[3*M+2, 4*M+2]` has only `c`.
  have hblk0_noC : ∀ (l : List α) (off : ℕ) (hle : off + l.length ≤ M),
      (∀ i (hi : i < l.length),
        w[off + i]'(by simp [w, wordPow_singleton]; omega) = l[i]'hi) →
      l.count c = 0 := by
    intro l off hle hget
    refine List.count_eq_zero.mpr (fun hc ↦ ?_)
    obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hc
    have hwi := hget i hi
    rw [hiEq] at hwi
    have := hloc_c (off + i) (by simp [w, wordPow_singleton]; omega) hwi
    omega
  have hblk2_noA : ∀ (l : List α) (off : ℕ), 3 * M + 2 ≤ off →
      ∀ (hle : off + l.length ≤ w.length),
      (∀ i (hi : i < l.length), w[off + i]'(by omega) = l[i]'hi) →
      l.count a = 0 := by
    intro l off hge hle hget
    refine List.count_eq_zero.mpr (fun ha ↦ ?_)
    obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp ha
    have hwi := hget i hi
    rw [hiEq] at hwi
    have := hloc_a (off + i) (by omega) hwi
    omega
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
  -- Now split on `(hc1_blk, hc2_blk)`!
  rcases hc1_blk with h10 | ⟨h11L, h11R⟩ | h12
  · rcases hc2_blk with h20 | ⟨h21L, h21R⟩ | h22
    · -- `(u0, u0)`: neither `ctx.1` nor `ctx.2` contains `c`, contradicting `hac_pos`!
      have hc10 := hblk0_noC ctx.1 x1.length (by simp only [List.length_append] at h10; omega)
        (fun i hi ↦ hget1 i hi)
      have hc20 := hblk0_noC ctx.2 (x1 ++ ctx.1 ++ x2).length
        (by simp only [List.length_append] at h20 ⊢; omega) (fun i hi ↦ hget2 i hi)
      omega
    · -- `(u0, u1)`: `ctx.1` in `[0, M]`, `ctx.2` in `[M+1, 3*M+1]`.
      -- Rule out `ctx.1.count a = 0` (then `ctx.1 = []`, reducing to `(u1, u1)`).
      by_cases ha1 : ctx.1.count a = 0
      · -- `ctx.1 = []`, so `x` loses `≥ 1` `c`s from `u1` and `0` `a`s from `u0`.
        have hc10 := hblk0_noC ctx.1 x1.length (by simp only [List.length_append] at h10; omega)
          (fun i hi ↦ hget1 i hi)
        have hlen10 : ctx.1 = [] := List.eq_nil_of_length_eq_zero (by
          by_contra hne
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil ctx.1 (List.ne_nil_of_length_pos (by omega))
          rcases hw_ac z (List.mem_append_left ctx.2 hz) with rfl | rfl
          · have := List.count_pos_iff.mpr hz; omega
          · have := List.count_pos_iff.mpr hz; omega)
        -- Split `x` at its two `b`s: `u0_x = a^M` and `u1_x` has `M - ctx.2.count c` `c`s.
        obtain ⟨u0x, u1x, u2x, hu0x, hu1x, hu2x, hxSplit⟩ := exists_split_two_b x hbx
        have hbx_sum := hbalx u0x u1x u2x hu0x hu1x hu2x hxSplit
        -- In `w = x1 ++ x2 ++ ctx.2 ++ x3`, `x1 ++ x2` has length `≥ M + 1`.
        have hb_not_x12 : (x1 ++ x2).count b = 1 := by
          have h1 := congrArg (List.take (x1 ++ x2).length) hwx
          rw [hlen10, List.append_nil] at h1
          have hR : (x1 ++ x2 ++ ctx.2 ++ x3).take (x1 ++ x2).length = x1 ++ x2 := by
            rw [List.append_assoc (x1 ++ x2), List.take_left]
          rw [hR] at h1
          have hMlt : M + 1 ≤ (x1 ++ x2).length := by
            simp only [hlen10, List.append_nil, List.length_append] at h21L ⊢; omega
          have hle3 : (x1 ++ x2).length ≤ 3 * M + 1 := by
            simp only [hlen10, List.append_nil, List.length_append] at h21R ⊢; omega
          have htk : w.take (x1 ++ x2).length =
              wordPow [a] M ++ [b] ++
                (wordPow [a] M ++ wordPow [c] M).take ((x1 ++ x2).length - (M + 1)) := by
            have hrew : w = (wordPow [a] M ++ [b]) ++
                ((wordPow [a] M ++ wordPow [c] M) ++ ([b] ++ wordPow [c] M)) := by
              simp [w, List.append_assoc]
            rw [hrew, List.take_append,
              List.take_of_length_le (by
                simp only [List.length_append, List.length_singleton, wordPow_singleton,
                  List.length_replicate] at hMlt ⊢; omega),
              show (wordPow [a] M ++ [b]).length = M + 1 by simp [wordPow_singleton],
              List.take_append_of_le_length (by
                simp only [List.length_append, wordPow_singleton, List.length_replicate]
                  at hle3 ⊢; omega)]
          rw [htk] at h1
          rw [← h1]
          have hnb_mid : b ∉
              (wordPow [a] M ++ wordPow [c] M).take ((x1 ++ x2).length - (M + 1)) := by
            intro hb
            have hm := List.mem_of_mem_take hb
            simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hm
            rcases hm with ⟨_, h⟩ | ⟨_, h⟩
            · exact hab h.symm
            · exact hbc h
          rw [List.count_append, List.count_append, List.count_eq_zero.mpr hnb_mid]
          simp [wordPow_singleton, List.count_replicate, hab]
        have hbx3 : x3.count b = 1 := by
          have := congrArg (List.count b) hxEq
          simp only [List.count_append] at this hb_not_x12; omega
        obtain ⟨r0, r1, hr0, hr1, h12Eq⟩ := exists_split_one_b (x1 ++ x2) hb_not_x12
        obtain ⟨q0, q1, hq0, hq1, h3Eq⟩ := exists_split_one_b x3 hbx3
        have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
          (List.mem_append.mp h).elim hp hq
        have hxEq2 : x = r0 ++ [b] ++ (r1 ++ q0) ++ [b] ++ q1 := by
          rw [hxEq, h12Eq, h3Eq]; simp [List.append_assoc]
        obtain ⟨rfl, rfl, _⟩ := split_two_b_unique hu0x hu1x hr0 (hnot_app hr1 hq0)
          (hxSplit.symm.trans hxEq2)
        have hwEq2 : w = u0x ++ [b] ++ (r1 ++ ctx.2 ++ q0) ++ [b] ++ q1 := by
          rw [hwx, hlen10, List.append_nil, h12Eq, h3Eq]; simp [List.append_assoc]
        have hnbW0 : b ∉ wordPow [a] M := by
          simp [wordPow_singleton, List.mem_replicate, hab.symm]
        have hnbW1 : b ∉ wordPow [a] M ++ wordPow [c] M := by
          simp [wordPow_singleton, List.mem_replicate, hab.symm, hbc]
        obtain ⟨hp0W, hp1W, _⟩ := split_two_b_unique hr0
          (hnot_app (hnot_app hr1 hb_not.2) hq0) hnbW0 hnbW1
          (by simpa [w, List.append_assoc] using hwEq2.symm)
        have hca0 : u0x.count a = M := by rw [hp0W]; simp [wordPow_singleton]
        have hcc0 : u0x.count c = 0 := by
          rw [hp0W]; simp [wordPow_singleton, List.count_replicate, hac]
        have hcc1 : (r1 ++ ctx.2 ++ q0).count c = M := by
          rw [hp1W]; simp [wordPow_singleton, List.count_replicate, hac]
        simp only [List.count_append] at hbx_sum hcc1
        omega
      · -- `1 ≤ ctx.1.count a`, AND `ctx.2` lies in `[M+1, 3*M+1]`:
        -- `x2` ends inside `[M+1, 3*M+1]` and starts at `≤ M`, so `x2` contains `b` at index `M`
        -- AND has suffix `w[(M+1) .. (x1++ctx.1++x2).length)`!
        -- Wait: `ctx.2` must contain `c` (since `ctx.1` has `0` `c`'s and `hac_eq`),
        -- so `2 * M + 1 ≤ (x1 ++ ctx.1 ++ x2).length + ctx.2.length`, whence
        -- `(x1 ++ ctx.1 ++ x2).length ≥ 2 * M + 1 - grammarMaxSize G' ≥ M + 1 + K`!
        have hc10 := hblk0_noC ctx.1 x1.length (by simp only [List.length_append] at h10; omega)
          (fun i hi ↦ hget1 i hi)
        have hc2_pos : 1 ≤ ctx.2.count c := by omega
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hc2_pos)
        have hgeC := hloc_c ((x1 ++ ctx.1 ++ x2).length + ic)
          (by rw [hwx]; simp only [List.length_append]; omega) ((hget2 ic hic).trans hicEq)
        -- Split `x2 = v1 ++ u` where `v1` ends right after `b` at index `M`
        -- and `u` starts at `M + 1`.
        let preLen := M + 1 - (x1 ++ ctx.1).length
        let u := x2.drop preLen
        let v1 := x2.take preLen
        have hx2_vu : x2 = v1 ++ u := (List.take_append_drop preLen x2).symm
        have hulen : K ≤ u.length := by
          simp only [u, preLen, List.length_drop, M, List.length_append] at h10 hgeC hctxLen ⊢
          omega
        have hb_in_x2 : b ∈ x2 := by
          have hidx : M - (x1 ++ ctx.1).length < x2.length := by
            simp only [M, List.length_append] at h10 hgeC hctxLen ⊢; omega
          have hltM : M < w.length := by simp [w, wordPow_singleton]
          have hwb : w[M]'hltM = b := by rw [hw_get]; simp
          have hg := congrArg (fun l ↦ l[M]?)
            (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
              simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltM, hwb, List.getElem?_append_right h10,
            List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, Option.some.injEq] at hg
          exact hg ▸ List.getElem_mem hidx
        have hbU : b ∈ UFn p := mem_alphabetStar.mp (overAlphabet_iff.mp hOp x2 hx2S) b hb_in_x2
        have hv1U : v1 ∈ alphabetStar (UFn p) :=
          (append_mem_alphabetStar.mp (hx2_vu ▸ overAlphabet_iff.mp hOp x2 hx2S)).1
        have hbbU : ([b, b] : List α) ∈ alphabetStar (UFn p) :=
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> exact hbU)
        have hy2S : [b, b] ++ u ∈ p.selection :=
          (hdefp u v1 [b, b] hv1U hbbU (le_trans hkp hulen)).mp (hx2_vu ▸ hx2S)
        -- `u` is a prefix of `a^M ++ c^M` (starts at `M + 1`, ends at `≤ 3 * M + 1`)!
        have hu_pref : ∃ rem : List α, wordPow [a] M ++ wordPow [c] M = u ++ rem := by
          refine ⟨(wordPow [a] M ++ wordPow [c] M).drop u.length, ?_⟩
          have hule : u.length ≤ 2 * M := by
            simp only [u, preLen, List.length_drop, List.length_append] at h10 h21R ⊢; omega
          have hu_eq : u = (wordPow [a] M ++ wordPow [c] M).take u.length := by
            apply List.ext_getElem
            · simp [wordPow_singleton]; omega
            · intro i hi _
              have hltw : M + 1 + i < w.length := by simp [w, wordPow_singleton]; omega
              have hiu : preLen + i < x2.length := by
                simp only [u, List.length_drop] at hi; omega
              have hgu : w[M + 1 + i]'hltw = u[i]'hi := by
                have hg := congrArg (fun l ↦ l[M + 1 + i]?)
                  (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
                    simpa [List.append_assoc] using hwx)
                rw [List.getElem?_eq_getElem hltw,
                  List.getElem?_append_right (by omega : (x1 ++ ctx.1).length ≤ M + 1 + i),
                  show M + 1 + i - (x1 ++ ctx.1).length = preLen + i by
                    simp only [preLen]; omega,
                  List.getElem?_append_left hiu, List.getElem?_eq_getElem hiu,
                  Option.some.injEq] at hg
                simpa [u, List.getElem_drop] using hg
              rw [← hgu, List.getElem_take]
              have hg2 := congrArg (fun l ↦ l[M + 1 + i]?)
                (show w = (wordPow [a] M ++ [b]) ++
                    ((wordPow [a] M ++ wordPow [c] M) ++ ([b] ++ wordPow [c] M)) by
                  simp [w, List.append_assoc])
              rw [List.getElem?_eq_getElem hltw,
                List.getElem?_append_right (by simp [wordPow_singleton]),
                show M + 1 + i - (wordPow [a] M ++ [b]).length = i by simp [wordPow_singleton],
                List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                List.getElem?_eq_getElem (by simp [wordPow_singleton]; omega),
                Option.some.injEq] at hg2
              exact hg2
          nth_rw 1 [hu_eq]
          exact (List.take_append_drop u.length _).symm
        obtain ⟨rem, hrem⟩ := hu_pref
        have hzG' : [] ++ ([b, b] ++ u) ++ rem ∈ intLanguage G' := by
          rw [hEq']
          have := hgen3 M
          rw [List.append_assoc [b, b], hrem] at this
          simpa [List.append_assoc] using this
        have hbadG : [] ++ ctx.1 ++ ([b, b] ++ u) ++ ctx.2 ++ rem ∈ intLanguage G := by
          rw [← hEq']
          exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨[], [b, b] ++ u, rem, rfl,
            p, hp, hy2S, ctx, hctx, rfl⟩)
        have hnb_u : b ∉ u := fun hb ↦ by
          have hm : b ∈ wordPow [a] M ++ wordPow [c] M := by rw [hrem]; simp [hb]
          simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hm
          rcases hm with ⟨_, h⟩ | ⟨_, h⟩
          · exact hab h.symm
          · exact hbc h
        have hnb_rem : b ∉ rem := fun hb ↦ by
          have hm : b ∈ wordPow [a] M ++ wordPow [c] M := by rw [hrem]; simp [hb]
          simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hm
          rcases hm with ⟨_, h⟩ | ⟨_, h⟩
          · exact hab h.symm
          · exact hbc h
        have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
          (List.mem_append.mp h).elim hp hq
        have hbal_bad := (hInv _ hbadG).2.2 ctx.1 [] (u ++ ctx.2 ++ rem) hb_not.1 (by simp)
          (hnot_app (hnot_app hnb_u hb_not.2) hnb_rem) (by simp [List.append_assoc])
        simp only [List.count_nil, add_zero, hc10] at hbal_bad
        omega
    · -- `(u0, u2)`: apply `(p, ctx)` directly to `x2` inside `w` itself!
      have hc10 := hblk0_noC ctx.1 x1.length (by simp only [List.length_append] at h10; omega)
        (fun i hi ↦ hget1 i hi)
      have ha20 := hblk2_noA ctx.2 (x1 ++ ctx.1 ++ x2).length h22
        (by rw [hwx]; simp only [List.length_append]; omega) (fun i hi ↦ hget2 i hi)
      have ha1_pos : 1 ≤ ctx.1.count a := by omega
      have hbadG : (x1 ++ ctx.1) ++ ctx.1 ++ x2 ++ ctx.2 ++ (ctx.2 ++ x3) ∈ intLanguage G := by
        rw [← hEq']
        exact intStep_mem_intLanguage hwG' (intStep_iff.mpr ⟨x1 ++ ctx.1, x2, ctx.2 ++ x3,
          by simpa [List.append_assoc] using hwx, p, hp, hx2S, ctx, hctx, rfl⟩)
      -- Split `w` as `u0 ++ [b] ++ u1 ++ [b] ++ u2`: `ctx.1` is in `u0` and `ctx.2` is in `u2`.
      have hx2_2b : x2.count b = 2 := by
        have hx1_0 : x1.count b = 0 := by
          refine List.count_eq_zero.mpr (fun hb ↦ ?_)
          obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb
          have hlti : i < w.length := by rw [hwx]; simp only [List.length_append]; omega
          have hwi : w[i]'hlti = b := by
            have hg := congrArg (fun l ↦ l[i]?) hwx1
            rw [List.getElem?_eq_getElem hlti, List.getElem?_append_left hi,
              List.getElem?_eq_getElem hi, Option.some.injEq] at hg
            exact hg.trans hiEq
          rw [hw_get] at hwi
          have : i < M := by simp only [List.length_append] at h10; omega
          simp only [this, ↓reduceIte] at hwi; exact hab hwi
        have hx3_0 : x3.count b = 0 := by
          refine List.count_eq_zero.mpr (fun hb ↦ ?_)
          obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb
          let off := (x1 ++ ctx.1 ++ x2 ++ ctx.2).length
          have hlti : off + i < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
          have hwi : w[off + i]'hlti = b := by
            have hg := congrArg (fun l ↦ l[off + i]?) hwx
            rw [List.getElem?_eq_getElem hlti, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.some.injEq] at hg
            exact hg.trans hiEq
          rw [hw_get] at hwi
          have hge : 3 * M + 2 ≤ off + i := by simp only [off, List.length_append] at h22 ⊢; omega
          simp only [show ¬ off + i < M by omega, show off + i ≠ M by omega,
            show ¬ off + i < 2 * M + 1 by omega, show ¬ off + i < 3 * M + 1 by omega,
            show off + i ≠ 3 * M + 1 by omega, ↓reduceIte] at hwi
          exact hbc hwi.symm
        have := congrArg (List.count b) hxEq; simp only [List.count_append] at this; omega
      obtain ⟨q0, q1, q2, hq0, hq1, hq2, hqEq⟩ := exists_split_two_b x2 hx2_2b
      have hnb_x1 : b ∉ x1 := by
        intro hb; obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb
        have hlti : i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hwi : w[i]'hlti = b := by
          have hg := congrArg (fun l ↦ l[i]?) hwx1
          rw [List.getElem?_eq_getElem hlti, List.getElem?_append_left hi,
            List.getElem?_eq_getElem hi, Option.some.injEq] at hg
          exact hg.trans hiEq
        rw [hw_get] at hwi
        have : i < M := by simp only [List.length_append] at h10; omega
        simp only [this, ↓reduceIte] at hwi; exact hab hwi
      have hnb_x3 : b ∉ x3 := by
        intro hb; obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb
        let off := (x1 ++ ctx.1 ++ x2 ++ ctx.2).length
        have hlti : off + i < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
        have hwi : w[off + i]'hlti = b := by
          have hg := congrArg (fun l ↦ l[off + i]?) hwx
          rw [List.getElem?_eq_getElem hlti, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.some.injEq] at hg
          exact hg.trans hiEq
        rw [hw_get] at hwi
        have hge : 3 * M + 2 ≤ off + i := by simp only [off, List.length_append] at h22 ⊢; omega
        simp only [show ¬ off + i < M by omega, show off + i ≠ M by omega,
          show ¬ off + i < 2 * M + 1 by omega, show ¬ off + i < 3 * M + 1 by omega,
          show off + i ≠ 3 * M + 1 by omega, ↓reduceIte] at hwi
        exact hbc hwi.symm
      have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
        (List.mem_append.mp h).elim hp hq
      have hnbW0 : b ∉ wordPow [a] M := by simp [wordPow_singleton, List.mem_replicate, hab.symm]
      have hnbW1 : b ∉ wordPow [a] M ++ wordPow [c] M := by
        simp [wordPow_singleton, List.mem_replicate, hab.symm, hbc]
      obtain ⟨hU0, hU1, _⟩ := split_two_b_unique (hnot_app (hnot_app hnb_x1 hb_not.1) hq0) hq1
        hnbW0 hnbW1 (by
          have h1 := hwx; rw [hqEq] at h1; simpa [w, List.append_assoc] using h1.symm)
      have hbal_bad := (hInv _ hbadG).2.2 (x1 ++ ctx.1 ++ ctx.1 ++ q0) q1
        (q2 ++ ctx.2 ++ ctx.2 ++ x3)
        (hnot_app (hnot_app (hnot_app hnb_x1 hb_not.1) hb_not.1) hq0) hq1
        (hnot_app (hnot_app (hnot_app hq2 hb_not.2) hb_not.2) hnb_x3)
        (by rw [hqEq]; simp [List.append_assoc])
      have hca0 : (x1 ++ ctx.1 ++ q0).count a = M := by rw [hU0]; simp [wordPow_singleton]
      have hcc0 : (x1 ++ ctx.1 ++ q0).count c = 0 := by
        rw [hU0]; simp [wordPow_singleton, List.count_replicate, hac]
      have hcc1 : q1.count c = M := by rw [hU1]; simp [wordPow_singleton, List.count_replicate, hac]
      simp only [List.count_append] at hca0 hcc0 hbal_bad
      omega
  · rcases hc2_blk with h20 | ⟨h21L, h21R⟩ | h22
    · -- Impossible: `M + 1 ≤ x1.length ≤ (x1 ++ ctx.1 ++ x2 ++ ctx.2).length ≤ M`!
      simp only [List.length_append] at h20; omega
    · -- `(u1, u1)`: BOTH `ctx.1` and `ctx.2` lie in `u1` (`(M, 3*M+1)`), violating Inv (3) on `x`!
      have hb_x1 : x1.count b = 1 := by
        have h1 := congrArg (List.take x1.length) hwx
        have hR : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).take x1.length = x1 := by
          rw [List.append_assoc x1, List.append_assoc x1, List.append_assoc x1, List.take_left]
        rw [hR] at h1
        have htk : w.take x1.length =
            wordPow [a] M ++ [b] ++
              (wordPow [a] M ++ wordPow [c] M).take (x1.length - (M + 1)) := by
          have hrew : w = (wordPow [a] M ++ [b]) ++
              ((wordPow [a] M ++ wordPow [c] M) ++ ([b] ++ wordPow [c] M)) := by
            simp [w, List.append_assoc]
          rw [hrew, List.take_append,
            List.take_of_length_le (by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate]; omega),
            show (wordPow [a] M ++ [b]).length = M + 1 by simp [wordPow_singleton],
            List.take_append_of_le_length (by
              simp only [List.length_append] at h11R
              simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega)]
        rw [htk] at h1; rw [← h1]
        have hnb_mid : b ∉ (wordPow [a] M ++ wordPow [c] M).take (x1.length - (M + 1)) := by
          intro hb
          have hm := List.mem_of_mem_take hb
          simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hm
          rcases hm with ⟨_, h⟩ | ⟨_, h⟩
          · exact hab h.symm
          · exact hbc h
        rw [List.count_append, List.count_append, List.count_eq_zero.mpr hnb_mid]
        simp [wordPow_singleton, List.count_replicate, hab]
      have hb_x2 : x2.count b = 0 := by
        refine List.count_eq_zero.mpr (fun hb ↦ ?_)
        obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hwi : w[(x1 ++ ctx.1).length + i]'hltw = b := by
          have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
            (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
              simpa [List.append_assoc] using hwx)
          rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
            Option.some.injEq] at hg
          exact hg.trans hiEq
        rw [hw_get] at hwi
        have hlo : M + 1 ≤ (x1 ++ ctx.1).length + i := by simp only [List.length_append]; omega
        have hhi : (x1 ++ ctx.1).length + i < 3 * M + 1 := by
          simp only [List.length_append] at h21R ⊢; omega
        simp only [show ¬ (x1 ++ ctx.1).length + i < M by omega,
          show (x1 ++ ctx.1).length + i ≠ M by omega, ↓reduceIte] at hwi
        split_ifs at hwi
        · exact hab hwi
        · exact hbc hwi.symm
      have hb_x3 : x3.count b = 1 := by
        have := congrArg (List.count b) hxEq; simp only [List.count_append] at this; omega
      obtain ⟨r0, r1, hr0, hr1, hx1Eq⟩ := exists_split_one_b x1 hb_x1
      obtain ⟨q0, q1, hq0, hq1, hx3Eq⟩ := exists_split_one_b x3 hb_x3
      have hnb_x2 : b ∉ x2 := List.count_eq_zero.mp hb_x2
      have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
        (List.mem_append.mp h).elim hp hq
      have hbal_x := hbalx r0 (r1 ++ x2 ++ q0) q1 hr0 (hnot_app (hnot_app hr1 hnb_x2) hq0) hq1
        (by rw [hxEq, hx1Eq, hx3Eq]; simp [List.append_assoc])
      have hnbW0 : b ∉ wordPow [a] M := by simp [wordPow_singleton, List.mem_replicate, hab.symm]
      have hnbW1 : b ∉ wordPow [a] M ++ wordPow [c] M := by
        simp [wordPow_singleton, List.mem_replicate, hab.symm, hbc]
      obtain ⟨hp0W, hp1W, _⟩ := split_two_b_unique hr0
        (hnot_app (hnot_app (hnot_app (hnot_app hr1 hb_not.1) hnb_x2) hb_not.2) hq0) hnbW0 hnbW1
        (by
          have h1 := hwx; rw [hx1Eq, hx3Eq] at h1; simpa [w, List.append_assoc] using h1.symm)
      have hca0 : r0.count a = M := by rw [hp0W]; simp [wordPow_singleton]
      have hcc0 : r0.count c = 0 := by
        rw [hp0W]; simp [wordPow_singleton, List.count_replicate, hac]
      have hcc1 : (r1 ++ ctx.1 ++ x2 ++ ctx.2 ++ q0).count c = M := by
        rw [hp1W]; simp [wordPow_singleton, List.count_replicate, hac]
      simp only [List.count_append] at hbal_x hcc1
      omega
    · -- `(u1, u2)`: `ctx.1` in `(M, 3*M+1)`, `ctx.2` in `(3*M+1, 4*M+2)`.
      have ha20 := hblk2_noA ctx.2 (x1 ++ ctx.1 ++ x2).length h22
        (by rw [hwx]; simp only [List.length_append]; omega) (fun i hi ↦ hget2 i hi)
      have ha1_pos : 1 ≤ ctx.1.count a := by omega
      -- If `ctx.2.count c = 0`, then `ctx.2 = []`, so `a` and `c` are in `ctx.1` (inside `u1`),
      -- contradicting Inv (3) on `x`.
      by_cases hc2 : ctx.2.count c = 0
      · have hlen20 : ctx.2 = [] := List.eq_nil_of_length_eq_zero (by
          by_contra hne
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil ctx.2 (List.ne_nil_of_length_pos (by omega))
          rcases hw_ac z (List.mem_append_right ctx.1 hz) with rfl | rfl
          · have := List.count_pos_iff.mpr hz; omega
          · have := List.count_pos_iff.mpr hz; omega)
        -- Split `x = r0 ++ [b] ++ (r1 ++ q0) ++ [b] ++ q1` where `x1 = r0 ++ [b] ++ r1` and
        -- `x2 ++ x3 = q0 ++ [b] ++ q1` (since `ctx.1` is in `u1` and `ctx.2 = []`).
        have hb_x1 : x1.count b = 1 := by
          have h1 := congrArg (List.take x1.length) hwx
          have hR : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).take x1.length = x1 := by
            rw [List.append_assoc x1, List.append_assoc x1, List.append_assoc x1, List.take_left]
          rw [hR] at h1
          have htk : w.take x1.length =
              wordPow [a] M ++ [b] ++
                (wordPow [a] M ++ wordPow [c] M).take (x1.length - (M + 1)) := by
            have hrew : w = (wordPow [a] M ++ [b]) ++
                ((wordPow [a] M ++ wordPow [c] M) ++ ([b] ++ wordPow [c] M)) := by
              simp [w, List.append_assoc]
            rw [hrew, List.take_append,
              List.take_of_length_le (by
                simp only [List.length_append, List.length_singleton, wordPow_singleton,
                  List.length_replicate]; omega),
              show (wordPow [a] M ++ [b]).length = M + 1 by simp [wordPow_singleton],
              List.take_append_of_le_length (by
                simp only [List.length_append] at h11R
                simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega)]
          rw [htk] at h1; rw [← h1]
          have hnb_mid : b ∉ (wordPow [a] M ++ wordPow [c] M).take (x1.length - (M + 1)) := by
            intro hb
            have hm := List.mem_of_mem_take hb
            simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hm
            rcases hm with ⟨_, h⟩ | ⟨_, h⟩
            · exact hab h.symm
            · exact hbc h
          rw [List.count_append, List.count_append, List.count_eq_zero.mpr hnb_mid]
          simp [wordPow_singleton, List.count_replicate, hab]
        have hb_23 : (x2 ++ x3).count b = 1 := by
          have := congrArg (List.count b) hxEq; simp only [List.count_append] at this ⊢; omega
        obtain ⟨r0, r1, hr0, hr1, hx1Eq⟩ := exists_split_one_b x1 hb_x1
        obtain ⟨q0, q1, hq0, hq1, hx23Eq⟩ := exists_split_one_b (x2 ++ x3) hb_23
        have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
          (List.mem_append.mp h).elim hp hq
        have hbal_x := hbalx r0 (r1 ++ q0) q1 hr0 (hnot_app hr1 hq0) hq1
          (by rw [hxEq, List.append_assoc x1, hx1Eq, hx23Eq]; simp [List.append_assoc])
        have hnbW0 : b ∉ wordPow [a] M := by simp [wordPow_singleton, List.mem_replicate, hab.symm]
        have hnbW1 : b ∉ wordPow [a] M ++ wordPow [c] M := by
          simp [wordPow_singleton, List.mem_replicate, hab.symm, hbc]
        obtain ⟨hp0W, hp1W, _⟩ := split_two_b_unique hr0
          (hnot_app (hnot_app hr1 hb_not.1) hq0) hnbW0 hnbW1
          (by
            have h1 := hwx
            rw [hlen20, List.append_nil, List.append_assoc (x1 ++ ctx.1), hx1Eq, hx23Eq] at h1
            simpa [w, List.append_assoc] using h1.symm)
        have hca0 : r0.count a = M := by rw [hp0W]; simp [wordPow_singleton]
        have hcc0 : r0.count c = 0 := by
          rw [hp0W]; simp [wordPow_singleton, List.count_replicate, hac]
        have hcc1 : (r1 ++ ctx.1 ++ q0).count c = M := by
          rw [hp1W]; simp [wordPow_singleton, List.count_replicate, hac]
        simp only [List.count_append] at hbal_x hcc1
        omega
      · -- `1 ≤ ctx.1.count a` (in `u1`) and `1 ≤ ctx.2.count c` (in `u2`):
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp ha1_pos)
        have hltA := hloc_a (x1.length + ia)
          (by rw [hwx]; simp only [List.length_append]; omega) ((hget1 ia hia).trans hiaEq)
        let start := max (2 * M + 1) (x1 ++ ctx.1).length
        let s := start - (2 * M + 1)
        let q0 := (x1 ++ ctx.1 ++ x2).length - (3 * M + 2)
        have hstart_le : start ≤ 2 * M + grammarMaxSize G' := by
          simp only [start, List.length_append] at hltA hctxLen ⊢; omega
        have hs_le : s ≤ grammarMaxSize G' := by simp only [s]; omega
        have hq0_le : q0 ≤ M := by
          have hlenAll := congrArg List.length hwx
          have hwl : w.length = 4 * M + 2 := by
            simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate]; omega
          rw [hwl] at hlenAll; simp only [q0, List.length_append] at hlenAll ⊢; omega
        let preLen := start - (x1 ++ ctx.1).length
        let v1 := x2.take preLen
        let u := x2.drop preLen
        have hx2_vu : x2 = v1 ++ u := (List.take_append_drop preLen x2).symm
        have hulen : K ≤ u.length := by
          simp only [u, preLen, List.length_drop, M, List.length_append] at hstart_le h22 ⊢; omega
        have hu_eq : u = wordPow [c] (M - s) ++ [b] ++ wordPow [c] q0 := by
          have hlen_u : u.length = (M - s) + 1 + q0 := by
            simp only [u, preLen, s, q0, start, M, List.length_drop, List.length_append]
              at hstart_le h22 ⊢
            omega
          apply List.ext_getElem
          · simp [wordPow_singleton, hlen_u]; omega
          · intro i hi _
            have hltw : start + i < w.length := by
              have := congrArg List.length hwx
              simp only [u, preLen, List.length_drop, List.length_append] at hi this
              simp only [start, List.length_append] at hi ⊢; omega
            have hiu : preLen + i < x2.length := by
              simp only [u, List.length_drop] at hi; omega
            have hgu : w[start + i]'hltw = u[i]'hi := by
              have hg := congrArg (fun l ↦ l[start + i]?)
                (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by
                  simpa [List.append_assoc] using hwx)
              rw [List.getElem?_eq_getElem hltw,
                List.getElem?_append_right (by simp only [start]; omega),
                show start + i - (x1 ++ ctx.1).length = preLen + i by
                  simp only [preLen, start]; omega,
                List.getElem?_append_left hiu, List.getElem?_eq_getElem hiu,
                Option.some.injEq] at hg
              simpa [u, List.getElem_drop] using hg
            rw [← hgu, hw_get]
            have hst_ge : 2 * M + 1 ≤ start := le_max_left _ _
            have hst_eq : start = 2 * M + 1 + s := by simp only [s]; omega
            simp only [wordPow_singleton]
            by_cases h1 : i < M - s
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_replicate]
              simp only [show ¬ start + i < M by omega, show start + i ≠ M by omega,
                show ¬ start + i < 2 * M + 1 by omega,
                show start + i < 3 * M + 1 by simp only [M] at hstart_le ⊢; omega, ↓reduceIte]
            · by_cases h2 : i = M - s
              · subst h2
                rw [List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp),
                  show start + (M - s) = 3 * M + 1 by simp only [M] at hstart_le ⊢; omega]
                simp [show ¬ 3 * M + 1 < M by omega, show 3 * M + 1 ≠ M by omega,
                  show ¬ 3 * M + 1 < 2 * M + 1 by omega]
              · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                simp only [show ¬ start + i < M by omega, show start + i ≠ M by omega,
                  show ¬ start + i < 2 * M + 1 by omega,
                  show ¬ start + i < 3 * M + 1 by simp only [M] at hstart_le ⊢; omega,
                  show start + i ≠ 3 * M + 1 by simp only [M] at hstart_le ⊢; omega, ↓reduceIte]
        have hb_in_x2 : b ∈ x2 := by
          rw [hx2_vu, hu_eq]; simp
        have hc_in_x2 : c ∈ x2 := by
          rw [hx2_vu, hu_eq]
          have : 1 ≤ M - s := by simp only [M]; omega
          rw [show M - s = (M - s - 1) + 1 by omega, wordPow_succ]; simp
        have hbU : b ∈ UFn p := mem_alphabetStar.mp (overAlphabet_iff.mp hOp x2 hx2S) b hb_in_x2
        have hcU : c ∈ UFn p := mem_alphabetStar.mp (overAlphabet_iff.mp hOp x2 hx2S) c hc_in_x2
        have hv1U : v1 ∈ alphabetStar (UFn p) :=
          (append_mem_alphabetStar.mp (hx2_vu ▸ overAlphabet_iff.mp hOp x2 hx2S)).1
        let v2 : List α := [b] ++ wordPow [c] s
        have hv2U : v2 ∈ alphabetStar (UFn p) :=
          append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbU),
            wordPow_singleton_mem_alphabetStar hcU s⟩
        have hy2S : v2 ++ u ∈ p.selection :=
          (hdefp u v1 v2 hv1U hv2U (le_trans hkp hulen)).mp (hx2_vu ▸ hx2S)
        have hy2_eq : v2 ++ u = [b] ++ wordPow [c] M ++ [b] ++ wordPow [c] q0 := by
          have hC : wordPow [c] s ++ wordPow [c] (M - s) = wordPow [c] M := by
            rw [← wordPow_add]; congr 1; simp only [M]; omega
          simp only [v2, hu_eq]
          calc [b] ++ wordPow [c] s ++ (wordPow [c] (M - s) ++ [b] ++ wordPow [c] q0)
              = [b] ++ (wordPow [c] s ++ wordPow [c] (M - s)) ++ [b] ++ wordPow [c] q0 := by
                simp [List.append_assoc]
            _ = _ := by rw [hC]
        have hzG' : wordPow [a] M ++ (v2 ++ u) ++ wordPow [d] q0 ∈ intLanguage G' := by
          rw [hEq', hy2_eq]
          simpa [List.append_assoc] using hgen4 M q0
        have hbadG : wordPow [a] M ++ ctx.1 ++ (v2 ++ u) ++ ctx.2 ++ wordPow [d] q0 ∈
            intLanguage G := by
          rw [← hEq']
          exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨wordPow [a] M, v2 ++ u,
            wordPow [d] q0, rfl, p, hp, hy2S, ctx, hctx, rfl⟩)
        have hnot_app : ∀ {p q : List α}, b ∉ p → b ∉ q → b ∉ p ++ q := fun hp hq h ↦
          (List.mem_append.mp h).elim hp hq
        have hnbA : b ∉ wordPow [a] M := by simp [wordPow_singleton, List.mem_replicate, hab.symm]
        have hnbC : b ∉ wordPow [c] M := by simp [wordPow_singleton, List.mem_replicate, hbc]
        have hnbCq : b ∉ wordPow [c] q0 := by simp [wordPow_singleton, List.mem_replicate, hbc]
        have hnbDq : b ∉ wordPow [d] q0 := by simp [wordPow_singleton, List.mem_replicate, hbd]
        have hbal_bad := (hInv _ hbadG).2.2 (wordPow [a] M ++ ctx.1) (wordPow [c] M)
          (wordPow [c] q0 ++ ctx.2 ++ wordPow [d] q0)
          (hnot_app hnbA hb_not.1) hnbC (hnot_app (hnot_app hnbCq hb_not.2) hnbDq)
          (by rw [hy2_eq]; simp [List.append_assoc])
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
          beq_iff_eq, hac, had, hcd, ↓reduceIte] at hbal_bad
        omega
  · -- `3 * M + 2 ≤ x1.length`: both `ctx.1` and `ctx.2` lie in `u2`, so `count a = 0`.
    have ha10 := hblk2_noA ctx.1 x1.length h12
      (by rw [hwx]; simp only [List.length_append]; omega) (fun i hi ↦ hget1 i hi)
    have ha20 := hblk2_noA ctx.2 (x1 ++ ctx.1 ++ x2).length
      (by simp only [List.length_append]; omega)
      (by rw [hwx]; simp only [List.length_append]; omega) (fun i hi ↦ hget2 i hi)
    omega

end Papers.arxiv_2208_14725
