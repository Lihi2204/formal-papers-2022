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
public import Papers.arxiv_2208_14725.InternalDyck

import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.SubregularInclusions

/-!
# Internal Contextual Grammars: Separation `IC SUF \ IC (SLT k)` (Section 4, `main.tex:1054-1076`)

This module proves the unnamed lemma of Section 4 (`main.tex:1054-1076`) of Dassow and Truthe
(`arXiv:2208.14725`):

- `lemma_ic_Kk`: for all `k ≥ 1` and pairwise distinct `a, b, c, d`,
  `langICKk a b c d k ∈ IC SUF ∧ langICKk a b c d k ∉ IC (SLT k)`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

private theorem takeWhile_ne_append_of_mem [DecidableEq α] {a : α} {u v : List α} (ha : a ∈ u) :
    (u ++ v).takeWhile (· ≠ a) = u.takeWhile (· ≠ a) := by
  induction u with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (hxa h.symm)
        · exact h
      have hne : decide (x ≠ a) = true := by simp [hxa]
      simp only [hne, ↓reduceIte, ih ha']

/-- Clamping and pumping `c^t a^{k+1} b d^s` to `c^{min k t} a^{3k} b d^{min k s}` in `SLT k`. -/
private theorem slt_pump_Kk {a b c d : α} {k t s : ℕ} {B I E F : Set (List α)} (hk : 1 ≤ k)
    (hmem : wordPow [c] t ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] s ∈
      sltLanguage k B I E F) :
    wordPow [c] (min k t) ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] (min k s) ∈
      sltLanguage k B I E F := by
  let x2 := wordPow [c] t ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] s
  let t' := min k t
  let s' := min k s
  let y2 := wordPow [c] t' ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] s'
  have hx2_len : x2.length = t + (k + 1) + 1 + s := by
    simp only [x2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hy2_len : y2.length = t' + 3 * k + 1 + s' := by
    simp only [y2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hx2_get : ∀ i (hi : i < x2.length),
      x2[i]'hi = if i < t then c else if i < t + (k + 1) then a else
        if i = t + (k + 1) then b else d := by
    intro i hi
    simp only [x2, wordPow_singleton]
    by_cases h1 : i < t
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i < t + (k + 1)
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; simp [h1, h2]
      · by_cases h3 : i = t + (k + 1)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h3]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
  have hy2_get : ∀ i (hi : i < y2.length),
      y2[i]'hi = if i < t' then c else if i < t' + 3 * k then a else
        if i = t' + 3 * k then b else d := by
    intro i hi
    simp only [y2, wordPow_singleton]
    by_cases h1 : i < t'
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i < t' + 3 * k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; simp [h1, h2]
      · by_cases h3 : i = t' + 3 * k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h3]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
  rw [mem_sltLanguage_of_ge (by omega : k ≤ x2.length)] at hmem
  rw [mem_sltLanguage_of_ge (by omega : k ≤ y2.length)]
  refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
  · have hEq : y2.take k = x2.take k := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 _
        have hik : i < k := by simp [hy2_len] at hi1; omega
        rw [List.getElem_take, List.getElem_take, hy2_get, hx2_get]
        have ht' : t' = min k t := rfl
        split_ifs <;> first | rfl | omega
    rw [hEq]; exact hmem.1
  · by_cases h1 : j ≤ t'
    · let j' := j + (t - t')
      have hEq : (y2.drop j).take k = (x2.drop j').take k := by
        apply List.ext_getElem
        · simp [hx2_len, hy2_len]; omega
        · intro i hi1 _
          have hik : i < k := by simp [hy2_len] at hi1; omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
            hy2_get, hx2_get]
          have ht' : t' ≤ t := Nat.min_le_right k t
          simp only [j']
          split_ifs <;> first | rfl | omega
      rw [hEq]; exact hmem.2.1 j' (by simp only [j']; omega) (by simp only [j', t']; omega)
    · by_cases h2 : j + k ≤ t' + 3 * k
      · let j' := t + 1
        have hEq : (y2.drop j).take k = (x2.drop j').take k := by
          apply List.ext_getElem
          · simp [hx2_len, hy2_len]; omega
          · intro i hi1 _
            have hik : i < k := by simp [hy2_len] at hi1; omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
              hy2_get, hx2_get]
            simp only [j']
            split_ifs <;> first | rfl | omega
        rw [hEq]; exact hmem.2.1 j' (by simp only [j']; omega) (by simp only [j']; omega)
      · let j' := j + t + (k + 1) - (t' + 3 * k)
        have hEq : (y2.drop j).take k = (x2.drop j').take k := by
          apply List.ext_getElem
          · simp [hx2_len, hy2_len]; omega
          · intro i hi1 _
            have hik : i < k := by simp [hy2_len] at hi1; omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
              hy2_get, hx2_get]
            have ht' : t' ≤ t := Nat.min_le_right k t
            have hs' : s' ≤ s := Nat.min_le_right k s
            simp only [j']
            split_ifs <;> first | rfl | omega
        rw [hEq]
        exact hmem.2.1 j' (by simp only [j', t']; omega) (by simp only [j', t']; omega)
  · have hEq : y2.drop (y2.length - k) = x2.drop (x2.length - k) := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 _
        have hik : i < k := by simp [hy2_len] at hi1; omega
        rw [List.getElem_drop, List.getElem_drop, hy2_get, hx2_get]
        have hs' : s' = min k s := rfl
        split_ifs <;> first | rfl | omega
    rw [hEq]; exact hmem.2.2

/-- **Unnamed Lemma (`main.tex:1054-1076`)**:
For all `k ≥ 1` and distinct `a, b, c, d`, `K_k ∈ IC SUF \ IC (SLT k)`. -/
theorem lemma_ic_Kk {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {k : ℕ} (hk : 1 ≤ k) :
    langICKk a b c d k ∈ IC SUF ∧ langICKk a b c d k ∉ IC (SLT k) := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have hpowV : ∀ {x : α}, x ∈ V → ∀ n : ℕ, wordPow [x] n ∈ alphabetStar V := fun hx n ↦
    mem_alphabetStar.mpr (fun z hz ↦ by
      simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ hx)
  let G := grammarKk a b c d k
  have hVG : G.alphabet = V := by
    ext z; simp only [G, V, mem_grammarKk_alphabet, Finset.mem_insert, Finset.mem_singleton]
  have hEqG : langICKk a b c d k = intLanguage G :=
    langICKk_eq_intLanguage hab hac had hbc hbd hcd hk
  constructor
  · -- Part 1: `langICKk a b c d k ∈ IC SUF`
    have hSelOver : OverAlphabet V (selSufKk a b k) := overAlphabet_iff.mpr (fun w hw ↦ by
      rcases mem_selSufKk_iff.mp hw with rfl | ⟨r, _, rfl⟩
      · exact nil_mem_alphabetStar V
      · exact append_mem_alphabetStar.mpr ⟨hpowV haV r,
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩)
    have hSelFin : (selSufKk a b k : Set (List α)).Finite := by
      refine Set.Finite.subset (s := insert ([] : List α)
        (((Finset.range (k + 2)).image (fun r ↦ wordPow [a] r ++ [b])) : Set (List α)))
        (Set.Finite.insert [] (Finset.finite_toSet _)) ?_
      intro w hw
      rcases mem_selSufKk_iff.mp hw with rfl | ⟨r, hr, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩))
    have hSelReg : (selSufKk a b k).IsRegular := by
      have hR := nil_subset_def (fin_subset_nil (mem_fin_iff.mpr ⟨V, isFiniteOn_iff.mpr
        ⟨hSelOver, hSelFin⟩⟩))
      obtain ⟨U, hOn⟩ := mem_reg_iff.mp (ps_subset_reg (nc_subset_ps
        (sltAll_subset_nc (def_subset_sltAll hR))))
      exact (isRegularOn_iff.mp hOn).2
    have hSelSuf : selSufKk a b k ∈ SUF := by
      refine mem_suf_iff.mpr ⟨V, isSuffixClosedOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hSelOver, hSelReg⟩,
        fun x y hxy ↦ ?_⟩⟩
      rcases mem_selSufKk_iff.mp hxy with hnil | ⟨r, hr, hrEq⟩
      · exact mem_selSufKk_iff.mpr (Or.inl (List.append_eq_nil_iff.mp hnil).2)
      · cases y with
        | nil => exact mem_selSufKk_iff.mpr (Or.inl rfl)
        | cons u us =>
          have hlen := congrArg List.length hrEq
          simp only [List.length_append, List.length_cons, List.length_nil,
            wordPow_singleton, List.length_replicate] at hlen
          refine mem_selSufKk_iff.mpr (Or.inr ⟨us.length, by omega, ?_⟩)
          have h1 := congrArg (List.drop x.length) hrEq
          rw [List.drop_left] at h1
          rw [h1]
          apply List.ext_getElem
          · simp [wordPow_singleton]; omega
          · intro i hi1 hi2
            have hilt : i < us.length + 1 := by simp [wordPow_singleton] at hi2; omega
            rw [List.getElem_drop]
            by_cases hiL : i < us.length
            · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                List.getElem_append_left (by simp [wordPow_singleton]; omega)]
              simp [wordPow_singleton]
            · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega),
                List.getElem_append_right (by simp [wordPow_singleton]; omega)]
              simp [wordPow_singleton]
    have hValid : ValidGrammar SUF G := by
      rw [validGrammar_iff, hVG]
      refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
      · simp only [G, grammarKk_axioms, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact append_mem_alphabetStar.mpr ⟨hpowV haV _,
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩
        · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
            ⟨append_mem_alphabetStar.mpr ⟨hpowV hcV _, hpowV haV _⟩,
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩,
            hpowV hdV _⟩
      · simp only [G, grammarKk_rules, List.mem_singleton] at hq; subst hq
        refine ⟨hSelOver, hSelSuf, fun ctx hctx ↦ ?_⟩
        simp only [List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
    exact mem_ic_iff.mpr ⟨G, hValid, hEqG.symm⟩
  · -- Part 2: `langICKk a b c d k ∉ IC (SLT k)`
    have hInv : ∀ w ∈ intLanguage G,
        (w.count a = k + 1 ∨ w.count a = 3 * k) ∧
        w.count b = 1 ∧
        w.count c = w.count d ∧
        (∀ i j (hi : i < w.length) (hj : j < w.length), w[i]'hi = b → w[j]'hj = a → j < i) ∧
        (w.count a = 3 * k →
          (w.takeWhile (· ≠ a)).count c = (w.takeWhile (· ≠ a)).count d + k) := by
      apply intLanguage_induction
      · intro x hx
        simp only [G, grammarKk_axioms, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨Or.inl (by simp [wordPow_singleton, hab.symm]),
            by simp [wordPow_singleton, List.count_replicate, hab],
            by simp [wordPow_singleton, List.count_replicate, hac, had, hbc, hbd],
            fun i j hi hj hbi haj ↦ ?_, fun h3k ↦ by
              simp [wordPow_singleton, hab.symm] at h3k; omega⟩
          have hiEq : i = k + 1 := by
            by_contra hne
            have h1 : (wordPow [a] (k + 1) ++ [b])[i]'hi = a := by
              rw [List.getElem_append_left (by simp [wordPow_singleton] at hi ⊢; omega)]
              simp only [wordPow_singleton, List.getElem_replicate]
            exact hab (h1.symm.trans hbi)
          have hjLt : j < k + 1 := by
            by_contra hge
            have h1 : (wordPow [a] (k + 1) ++ [b])[j]'hj = b := by
              rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]; simp
            exact hab (haj.symm.trans h1)
          omega
        · refine ⟨Or.inr (by simp [wordPow_singleton, List.count_replicate, hab.symm, hac.symm,
              had.symm]),
            by simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm],
            by simp [wordPow_singleton, List.count_replicate, hac, had, hbc, hbd, hcd, hcd.symm],
            fun i j hi hj hbi haj ↦ ?_, fun _ ↦ ?_⟩
          · have hiEq : i = 4 * k := by
              by_contra hne
              by_cases h1 : i < k
              · have : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k)[i]'hi =
                    c := by
                  rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_left (by simp [wordPow_singleton]; omega)]
                  simp [wordPow_singleton]
                exact hbc (hbi.symm.trans this)
              · by_cases h2 : i < 4 * k
                · have : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k)[i]'hi =
                      a := by
                    rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                      List.getElem_append_left (by simp [wordPow_singleton]; omega),
                      List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                    simp [wordPow_singleton]
                  exact hab (this.symm.trans hbi)
                · have : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k)[i]'hi =
                      d := by
                    rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                    simp [wordPow_singleton]
                  exact hbd (hbi.symm.trans this)
            have hjLt : j < 4 * k := by
              by_contra hge
              by_cases h1 : j = 4 * k
              · have : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k)[j]'hj =
                    b := by
                  rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_right (by simp [wordPow_singleton]; omega)]; simp
                exact hab (haj.symm.trans this)
              · have : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k)[j]'hj =
                    d := by
                  rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                  simp [wordPow_singleton]
                exact had (haj.symm.trans this)
            omega
          · have htw : (wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k).takeWhile
                (· ≠ a) = wordPow [c] k := by
              have hrew : wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k =
                  wordPow [c] k ++ (a :: (wordPow [a] (3 * k - 1) ++ [b] ++ wordPow [d] k)) := by
                rw [show 3 * k = (3 * k - 1) + 1 by omega, wordPow_succ]; simp [List.append_assoc]
              rw [hrew, List.takeWhile_append_of_pos (fun z hz ↦ by
                  simp only [wordPow_singleton, List.mem_replicate] at hz
                  simp [hz.2, hac.symm])]
              simp
            rw [htw]; simp [wordPow_singleton, List.count_replicate, hcd]
      · intro x y _ hxI hstep
        rcases hxI with ⟨hax, hbx, hcdx, hordx, hprex⟩
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        simp only [G, grammarKk_rules, List.mem_singleton] at hq; subst hq
        simp only [List.mem_singleton] at hctx; subst hctx
        have hcnt_eq : ∀ z : α,
            (x1 ++ [c] ++ x2 ++ [d] ++ x3).count z =
              x.count z + (if c = z then 1 else 0) + (if d = z then 1 else 0) := by
          intro z
          have h1 := congrArg (List.count z) hxEq
          simp only [List.count_append, List.count_singleton, beq_iff_eq] at h1 ⊢
          omega
        refine ⟨by rw [hcnt_eq a]; simpa [hac.symm, had.symm] using hax,
          by rw [hcnt_eq b]; simpa [hbc.symm, hbd.symm] using hbx,
          by rw [hcnt_eq c, hcnt_eq d]; simp [hcd, hcd.symm]; omega, ?_, ?_⟩
        · intro i j hi hj hbi haj
          have hmap : ∀ (idx : ℕ) (hidx : idx < (x1 ++ [c] ++ x2 ++ [d] ++ x3).length),
              (x1 ++ [c] ++ x2 ++ [d] ++ x3)[idx]'hidx ≠ c →
              (x1 ++ [c] ++ x2 ++ [d] ++ x3)[idx]'hidx ≠ d →
              ∃ idx' : ℕ, ∃ hidx' : idx' < x.length,
                x[idx']'hidx' = (x1 ++ [c] ++ x2 ++ [d] ++ x3)[idx]'hidx ∧
                idx' = (if idx < x1.length then idx else if idx < x1.length + 1 + x2.length then
                  idx - 1 else idx - 2) ∧
                idx ≠ x1.length ∧ idx ≠ x1.length + 1 + x2.length := by
            intro idx hidx hnc hnd
            by_cases h1 : idx < x1.length
            · refine ⟨idx, by rw [hxEq]; simp only [List.length_append]; omega, ?_, by simp [h1],
                by omega, by omega⟩
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
              have hg := congrArg (fun l ↦ l[idx]?) hxEq
              rw [List.getElem?_eq_getElem (by rw [hxEq]; simp only [List.length_append]; omega),
                List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1,
                List.getElem?_eq_getElem h1, Option.some.injEq] at hg
              exact hg
            · by_cases h2 : idx = x1.length
              · exfalso; apply hnc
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
                  rw [List.getElem?_eq_getElem (by
                      rw [hxEq]; simp only [List.length_append]; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by omega),
                    List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg
                  rw [hg]; congr 1; simp; omega
                · by_cases h4 : idx = x1.length + 1 + x2.length
                  · exfalso; apply hnd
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
                      List.getElem?_append_right (by simp; omega),
                      List.getElem?_eq_getElem hlt3, Option.some.injEq] at hg
                    rw [hg]; congr 1; simp; omega
          obtain ⟨i', hi', hbi', hi'Eq, hni1, hni2⟩ := hmap i hi (hbi.symm ▸ hbc) (hbi.symm ▸ hbd)
          obtain ⟨j', hj', haj', hj'Eq, hnj1, hnj2⟩ := hmap j hj (haj.symm ▸ hac) (haj.symm ▸ had)
          have hlt' := hordx i' j' hi' hj' (hbi'.trans hbi) (haj'.trans haj)
          rw [hi'Eq, hj'Eq] at hlt'
          split_ifs at hlt' <;> omega
        · intro h3k
          have h3kx : x.count a = 3 * k := by
            rw [hcnt_eq a] at h3k; simpa [hac.symm, had.symm] using h3k
          have hpx := hprex h3kx
          rcases mem_selSufKk_iff.mp hx2S with rfl | ⟨r, hr, rfl⟩
          · by_cases ha1 : a ∈ x1
            · have htw_x : x.takeWhile (· ≠ a) = x1.takeWhile (· ≠ a) := by
                rw [hxEq, List.append_assoc, takeWhile_ne_append_of_mem ha1]
              have htw_y : (x1 ++ [c] ++ [] ++ [d] ++ x3).takeWhile (· ≠ a) =
                  x1.takeWhile (· ≠ a) := by
                rw [List.append_assoc x1, List.append_assoc x1, List.append_assoc x1,
                  takeWhile_ne_append_of_mem ha1]
              rw [htw_y, ← htw_x]; exact hpx
            · have hpos1 : ∀ z ∈ x1, decide (z ≠ a) = true := fun z hz ↦ by
                simp only [decide_eq_true_eq]; exact fun h ↦ ha1 (h ▸ hz)
              have htw_x : x.takeWhile (· ≠ a) = x1 ++ x3.takeWhile (· ≠ a) := by
                rw [hxEq, List.append_nil, List.takeWhile_append_of_pos hpos1]
              have htw_y : (x1 ++ [c] ++ [] ++ [d] ++ x3).takeWhile (· ≠ a) =
                  x1 ++ [c, d] ++ x3.takeWhile (· ≠ a) := by
                have hrew : x1 ++ [c] ++ [] ++ [d] ++ x3 = (x1 ++ [c, d]) ++ x3 := by
                  simp [List.append_assoc]
                rw [hrew, List.takeWhile_append_of_pos (fun z hz ↦ by
                  rcases List.mem_append.mp hz with h | h
                  · exact hpos1 z h
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl <;> simp [hac.symm, had.symm])]
              rw [htw_y]; rw [htw_x] at hpx
              simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
                beq_iff_eq, hcd, hcd.symm, ↓reduceIte] at hpx ⊢
              omega
          · have ha_not_x3 : a ∉ x3 := by
              intro ha3
              obtain ⟨i3, hi3, hi3Eq⟩ := List.mem_iff_getElem.mp ha3
              have hidxB : (x1 ++ wordPow [a] r).length < x.length := by
                rw [hxEq]; simp
              have hidxA : (x1 ++ (wordPow [a] r ++ [b])).length + i3 < x.length := by
                rw [hxEq]; simp; omega
              have hxb : x[(x1 ++ wordPow [a] r).length]'hidxB = b := by
                have hg := congrArg (fun l ↦ l[(x1 ++ wordPow [a] r).length]?)
                  (show x = (x1 ++ wordPow [a] r) ++ ([b] ++ x3) by
                    simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_eq_getElem hidxB, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
                  Option.some.injEq] at hg
                exact hg
              have hxa : x[(x1 ++ (wordPow [a] r ++ [b])).length + i3]'hidxA = a := by
                have hg := congrArg (fun l ↦ l[(x1 ++ (wordPow [a] r ++ [b])).length + i3]?) hxEq
                rw [List.getElem?_eq_getElem hidxA,
                  List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi3, Option.some.injEq] at hg
                exact hg.trans hi3Eq
              have := hordx _ _ hidxB hidxA hxb hxa
              simp only [List.length_append, List.length_singleton] at this; omega
            have ha1 : a ∈ x1 := List.count_pos_iff.mp (by
              have h1 := congrArg (List.count a) hxEq
              rw [h3kx, List.count_append, List.count_append, List.count_append,
                List.count_eq_zero.mpr ha_not_x3] at h1
              simp only [wordPow_singleton, List.count_replicate, beq_self_eq_true, ↓reduceIte,
                List.count_singleton, beq_iff_eq, hab.symm, Nat.add_zero] at h1
              omega)
            have htw_x : x.takeWhile (· ≠ a) = x1.takeWhile (· ≠ a) := by
              rw [hxEq, List.append_assoc, takeWhile_ne_append_of_mem ha1]
            have htw_y : (x1 ++ [c] ++ (wordPow [a] r ++ [b]) ++ [d] ++ x3).takeWhile (· ≠ a) =
                x1.takeWhile (· ≠ a) := by
              rw [List.append_assoc x1, List.append_assoc x1, List.append_assoc x1,
                takeWhile_ne_append_of_mem ha1]
            rw [htw_y, ← htw_x]; exact hpx
    intro hSLT
    rw [hEqG, mem_ic_iff] at hSLT
    rcases hSLT with ⟨G', hValid', hEq'⟩
    rw [validGrammar_iff] at hValid'
    let M : ℕ := grammarMaxSize G' + 2 * k + 5
    let w : List α := wordPow [c] M ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] M
    have hwG : w ∈ intLanguage G := by
      have hgen : ∀ n : ℕ,
          wordPow [c] n ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] n ∈ intLanguage G := by
        intro n
        induction n with
        | zero => exact axiom_mem_intLanguage (by simp [G, grammarKk_axioms, wordPow_zero])
        | succ n ih =>
          have hrew : wordPow [c] (n + 1) ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] (n + 1) =
              wordPow [c] n ++ [c] ++ (wordPow [a] (k + 1) ++ [b]) ++ [d] ++ wordPow [d] n := by
            rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [c] n,
            wordPow [a] (k + 1) ++ [b], wordPow [d] n, by simp [List.append_assoc],
            ⟨selSufKk a b k, [([c], [d])]⟩, by simp [G, grammarKk_rules],
            mem_selSufKk_iff.mpr (Or.inr ⟨k + 1, le_refl _, rfl⟩), ([c], [d]), by simp, rfl⟩)
      exact hgen M
    have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hwG
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + k + 2 := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      omega
    obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hxG : x ∈ intLanguage G := hEq' ▸ hxG'
    obtain ⟨hax, hbx, hcdx, _, _⟩ := hInv x hxG
    have hpSLT := (hValid'.2 p hp).2.1
    rw [mem_slt_iff] at hpSLT
    rcases hpSLT with ⟨U, hSLTOn⟩
    rcases isSLTOn_iff.mp hSLTOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
    have hcnt_split : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := by
      intro z
      have h1 := congrArg (List.count z) hwx
      have h2 := congrArg (List.count z) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hca_w : w.count a = k + 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
    have hcb_w : w.count b = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
    have hcc_w : w.count c = M := by
      simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
    have hcd_w : w.count d = M := by
      simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
    have ha_not_1 : a ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split a; omega)
    have ha_not_2 : a ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split a; omega)
    have hb_not_1 : b ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split b; omega)
    have hb_not_2 : b ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split b; omega)
    have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
    have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
    have hwxx2 : w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) := by
      simpa [List.append_assoc] using hwx
    have hw_get : ∀ i (hi : i < w.length),
        w[i]'hi = if i < M then c else if i < M + (k + 1) then a else
          if i = M + (k + 1) then b else d := by
      intro i hi
      simp only [w, wordPow_singleton]
      by_cases h1 : i < M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)]; simp [h1]
      · by_cases h2 : i < M + (k + 1)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]; simp [h1, h2]
        · by_cases h3 : i = M + (k + 1)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [h3]
          · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
    have hcd_in : c ∈ ctx.1 ++ ctx.2 ∧ d ∈ ctx.1 ++ ctx.2 := by
      have hpos : 1 ≤ ctx.1.length + ctx.2.length := by
        have h1 := congrArg List.length hwx
        have h2 := congrArg List.length hxEq
        simp only [List.length_append] at h1 h2; omega
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2)
        (List.ne_nil_of_length_pos (by rw [List.length_append]; omega))
      have hzw : z ∈ w := by
        rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
      simp only [w, List.mem_append, wordPow_singleton, List.mem_replicate,
        List.mem_singleton] at hzw
      rcases hzw with ((⟨_, hzc⟩ | ⟨_, hza⟩) | hzb) | ⟨_, hzd⟩
      · rw [hzc] at hz
        exact ⟨hz, List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt_split c; have := hcnt_split d; omega)⟩
      · rw [hza] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (ha_not_1 h)
        · exact False.elim (ha_not_2 h)
      · rw [hzb] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (hb_not_1 h)
        · exact False.elim (hb_not_2 h)
      · rw [hzd] at hz
        exact ⟨List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt_split c; have := hcnt_split d; omega), hz⟩
    have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → i < M := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · omega
      · exact False.elim (hac hwi)
      · exact False.elim (hbc hwi)
      · exact False.elim (hcd hwi.symm)
    have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → M + (k + 1) + 1 ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · exact False.elim (hcd hwi)
      · exact False.elim (had hwi)
      · exact False.elim (hbd hwi)
      · omega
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
      have hltM : M < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem hltM, hwa,
        List.getElem?_append_right (by omega : x1.length ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not_1 (hg ▸ List.getElem_mem ha_idx)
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
      have hltM : M < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx2
      rw [List.getElem?_eq_getElem hltM, hwa,
        List.getElem?_append_right (by omega : off ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not_2 (hg ▸ List.getElem_mem ha_idx)
    have hc1 : c ∈ ctx.1 := by
      rcases List.mem_append.mp hcd_in.1 with h1 | h1
      · exact h1
      · rcases List.mem_append.mp hcd_in.2 with h2 | h2
        · obtain ⟨id', hid', hid'Eq⟩ := List.mem_iff_getElem.mp h2
          obtain ⟨ic', hic', hic'Eq⟩ := List.mem_iff_getElem.mp h1
          have hltD : x1.length + id' < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hltC : (x1 ++ ctx.1 ++ x2).length + ic' < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hwd : w[x1.length + id']'hltD = d := by
            have hg := congrArg (fun l ↦ l[x1.length + id']?) hwx1
            rw [List.getElem?_eq_getElem hltD, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hid',
              List.getElem?_eq_getElem hid', Option.some.injEq] at hg
            exact hg.trans hid'Eq
          have hwc : w[(x1 ++ ctx.1 ++ x2).length + ic']'hltC = c := by
            have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ic']?) hwx2
            rw [List.getElem?_eq_getElem hltC, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hic',
              List.getElem?_eq_getElem hic', Option.some.injEq] at hg
            exact hg.trans hic'Eq
          have hc_lt := hloc_c _ hltC hwc
          have hd_ge := hloc_d _ hltD hwd
          simp only [List.length_append] at hc_lt; omega
        · exact False.elim (hnb2 ⟨h1, h2⟩)
    have hd2 : d ∈ ctx.2 := by
      rcases List.mem_append.mp hcd_in.2 with h2 | h2
      · exact False.elim (hnb1 ⟨hc1, h2⟩)
      · exact h2
    have hd_not_1 : d ∉ ctx.1 := fun h ↦ hnb1 ⟨hc1, h⟩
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
      have hltM : M < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[M]'hltM = a := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem hltM, hwa,
        List.getElem?_append_right (by omega : x1.length ≤ M),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not_1 (hg ▸ List.getElem_mem ha_idx)
    have h2ge : M + (k + 1) + 1 ≤ (x1 ++ ctx.1 ++ x2).length := by
      obtain ⟨id', hid, hidEq⟩ := List.mem_iff_getElem.mp hd2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hltd : off + id' < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hwd : w[off + id']'hltd = d := by
        have hg := congrArg (fun l ↦ l[off + id']?) hwx2
        rw [List.getElem?_eq_getElem hltd, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid, List.getElem?_eq_getElem hid,
          Option.some.injEq] at hg
        exact hg.trans hidEq
      have := hloc_d _ hltd hwd
      by_contra hltB
      have hb_idx : M + (k + 1) - off < ctx.2.length := by omega
      have hltB' : M + (k + 1) < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwb : w[M + (k + 1)]'hltB' = b := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M + (k + 1)]?) hwx2
      rw [List.getElem?_eq_getElem hltB', hwb,
        List.getElem?_append_right (by omega : off ≤ M + (k + 1)),
        List.getElem?_append_left hb_idx, List.getElem?_eq_getElem hb_idx, Option.some.injEq] at hg
      exact hb_not_2 (hg ▸ List.getElem_mem hb_idx)
    let tLen : ℕ := M - (x1 ++ ctx.1).length
    let sLen : ℕ := (x1 ++ ctx.1 ++ x2).length - (M + (k + 1) + 1)
    have hx2_eq : x2 = wordPow [c] tLen ++ wordPow [a] (k + 1) ++ [b] ++ wordPow [d] sLen := by
      have hlen2 : x2.length = tLen + (k + 1) + 1 + sLen := by
        simp only [tLen, sLen, List.length_append] at h1le h2ge ⊢; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]; omega
      · intro i hi1 _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?) hwxx2
        rw [List.getElem?_eq_getElem hltw,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
        rw [← hg, hw_get]
        have hMt : x1.length + ctx.1.length + tLen = M := by
          simp only [tLen, List.length_append] at h1le ⊢; omega
        simp only [wordPow_singleton, List.length_append]
        by_cases h1 : i < tLen
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp only [show x1.length + ctx.1.length + i < M by omega, ↓reduceIte]
        · by_cases h2 : i < tLen + (k + 1)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            simp only [show ¬ x1.length + ctx.1.length + i < M by omega,
              show x1.length + ctx.1.length + i < M + (k + 1) by omega, ↓reduceIte]
          · by_cases h3 : i = tLen + (k + 1)
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp [show x1.length + ctx.1.length + i = M + (k + 1) by omega]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
              simp only [show ¬ x1.length + ctx.1.length + i < M by omega,
                show ¬ x1.length + ctx.1.length + i < M + (k + 1) by omega,
                show x1.length + ctx.1.length + i ≠ M + (k + 1) by omega, ↓reduceIte]
    rw [hSEq, hx2_eq] at hx2S
    let t' := min k tLen
    let s' := min k sLen
    let y2 := wordPow [c] t' ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] s'
    have hy2S : y2 ∈ p.selection := by
      rw [hSEq]; exact slt_pump_Kk hk hx2S
    let ax2 : List α := wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k
    have hax2G' : ax2 ∈ intLanguage G' :=
      hEq'.symm ▸ axiom_mem_intLanguage (by simp [G, grammarKk_axioms, ax2])
    have hax2_split : ax2 = wordPow [c] (k - t') ++ y2 ++ wordPow [d] (k - s') := by
      have hC : wordPow [c] (k - t') ++ wordPow [c] t' = wordPow [c] k := by
        rw [← wordPow_add]; congr 1; simp only [t']; omega
      have hD : wordPow [d] s' ++ wordPow [d] (k - s') = wordPow [d] k := by
        rw [← wordPow_add]; congr 1; simp only [s']; omega
      simp only [ax2, y2]
      calc wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k
          = (wordPow [c] (k - t') ++ wordPow [c] t') ++ wordPow [a] (3 * k) ++ [b] ++
              (wordPow [d] s' ++ wordPow [d] (k - s')) := by rw [hC, hD]
        _ = wordPow [c] (k - t') ++
              (wordPow [c] t' ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] s') ++
              wordPow [d] (k - s') := by simp [List.append_assoc]
    let bad := wordPow [c] (k - t') ++ ctx.1 ++ y2 ++ ctx.2 ++ wordPow [d] (k - s')
    have hbadG : bad ∈ intLanguage G := by
      rw [← hEq']
      exact intStep_mem_intLanguage hax2G' (intStep_iff.mpr ⟨wordPow [c] (k - t'), y2,
        wordPow [d] (k - s'), hax2_split, p, hp, hy2S, ctx, hctx, rfl⟩)
    have hca_bad : bad.count a = 3 * k := by
      simp only [bad, y2, List.count_append, List.count_eq_zero.mpr ha_not_1,
        List.count_eq_zero.mpr ha_not_2, wordPow_singleton, List.count_replicate, beq_self_eq_true,
        beq_iff_eq, hab.symm, hac.symm, had.symm, ↓reduceIte, List.count_singleton]
      omega
    have hpre_bad := (hInv bad hbadG).2.2.2.2 hca_bad
    have htw_bad : bad.takeWhile (· ≠ a) = wordPow [c] (k - t') ++ ctx.1 ++ wordPow [c] t' := by
      have hrew : bad = (wordPow [c] (k - t') ++ ctx.1 ++ wordPow [c] t') ++
          (a :: (wordPow [a] (3 * k - 1) ++ [b] ++ wordPow [d] s' ++ ctx.2 ++
            wordPow [d] (k - s'))) := by
        simp only [bad, y2]
        rw [show 3 * k = (3 * k - 1) + 1 by omega, wordPow_succ]; simp [List.append_assoc]
      rw [hrew, List.takeWhile_append_of_pos (fun z hz ↦ by
        simp only [decide_eq_true_eq]
        simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hz
        rcases hz with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩
        · exact hac.symm
        · exact fun hza ↦ ha_not_1 (hza ▸ h)
        · exact hac.symm)]
      simp
    rw [htw_bad] at hpre_bad
    have hcc1 : 1 ≤ ctx.1.count c := List.count_pos_iff.mpr hc1
    have hcd1 : ctx.1.count d = 0 := List.count_eq_zero.mpr hd_not_1
    simp only [List.count_append, hcd1, wordPow_singleton, List.count_replicate, beq_self_eq_true,
      beq_iff_eq, hcd, ↓reduceIte] at hpre_bad
    have ht'_le : t' ≤ k := Nat.min_le_left k tLen
    omega

end Papers.arxiv_2208_14725
