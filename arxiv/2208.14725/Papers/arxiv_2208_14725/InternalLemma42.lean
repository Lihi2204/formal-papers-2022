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
public import Papers.arxiv_2208_14725.ExternalWitnesses

import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.SubregularInclusions

/-!
# Internal Contextual Grammars: Lemma 4.2 (`l-ic-33`)

This module formalizes Lemma 4.2 (`l-ic-33`, `main.tex:923-944`) of Dassow and Truthe
(`arXiv:2208.14725`): for every `n ≥ 2`,
`langECSLTStep a b c n ∈ (IC (SLT n) ∩ IC FIN) \ IC (SLT (n - 1))`.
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


/-! ## Lemma 4.2 (`l-ic-33`, `main.tex:923-944`) -/

/-- Stronger lower-bound half of Lemma 4.2 (`l-ic-33`): for all `1 ≤ k < n`,
`langECSLTStep a b c n ∉ IC (SLT k)`. -/
theorem lemma_ic_33_not_mem_slt_lt {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    langECSLTStep a b c n ∉ IC (SLT k) := by
  classical
  have hn : 2 ≤ n := by omega
  let ax2 := wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)
  intro hSLT
  rw [mem_ic_iff] at hSLT
  rcases hSLT with ⟨G', hValid, hEq⟩
  rw [validGrammar_iff] at hValid
  let M : ℕ := grammarMaxSize G' + 2 * n
  let w := wordPow [a] M ++ wordPow [b] (2 * n) ++ wordPow [c] M
  have hwG : w ∈ intLanguage G' := by
    rw [hEq]; exact mem_langECSLTStep_iff.mpr (Or.inl ⟨M, by omega, rfl⟩)
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
    intro ax hax
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 2 * M + 2 * n := by simp [w, wordPow_singleton]; omega
    omega
  obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hctxLen := context_length_le_grammarMaxSize hp hctx
  have hpSLT := (hValid.2 p hp).2.1
  rw [mem_slt_iff] at hpSLT
  rcases hpSLT with ⟨_, hOn⟩
  rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
  have hxL : x ∈ langECSLTStep a b c n := hEq ▸ hxG
  rcases mem_langECSLTStep_iff.mp hxL with ⟨m, hm, hmEq⟩ | hax2Eq
  · have hcnt_split : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := by
      intro z
      have h1 := congrArg (fun l ↦ l.count z) hwx
      have h2 := congrArg (fun l ↦ l.count z) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hcb_w : w.count b = 2 * n := by
      simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm]
    have hcb_x : x.count b = 2 * n := by
      rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hab, hbc.symm]
    have hca_w : w.count a = M := by
      simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm]
    have hca_x : x.count a = m := by
      rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hab.symm, hac.symm]
    have hcc_w : w.count c = M := by
      simp [w, wordPow_singleton, List.count_replicate, hac, hbc]
    have hcc_x : x.count c = m := by
      rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hac, hbc]
    have hmlt : m < M := by
      have hwl : w.length = 2 * M + 2 * n := by simp [w, wordPow_singleton]; omega
      have hxl : x.length = 2 * m + 2 * n := by rw [hmEq]; simp [wordPow_singleton]; omega
      omega
    have hb_ctx1 : b ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split b; omega)
    have hb_ctx2 : b ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split b; omega)
    have hno_ca : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
        w[i] = c → w[j] = a → j < i := by
      intro i j hi hj hci haj
      have hjlt : j < M := by
        by_contra hge
        by_cases hjb : j < M + 2 * n
        · have : w[j]'hj = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hab (haj.symm.trans this)
        · have : w[j]'hj = c := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          exact hac (haj.symm.trans this)
      have hige : M + 2 * n ≤ i := by
        by_contra hlti
        by_cases hia : i < M
        · have : w[i]'hi = a := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          exact hac (this.symm.trans hci)
        · have : w[i]'hi = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hbc (this.symm.trans hci)
      omega
    have ha_in_ctx1 : a ∈ ctx.1 := by
      by_contra hna1
      have ha2 : a ∈ ctx.2 := List.count_pos_iff.mp (by
        have := hcnt_split a; have := List.count_eq_zero.mpr hna1; omega)
      have hc_1_or_2 : c ∈ ctx.1 ∨ c ∈ ctx.2 := by
        by_cases h : c ∈ ctx.1
        · exact Or.inl h
        · exact Or.inr (List.count_pos_iff.mp (by
            have := hcnt_split c; have := List.count_eq_zero.mpr h; omega))
      rcases hc_1_or_2 with hc1 | hc2
      · obtain ⟨i, j, hi, hj, hij, hci, haj⟩ := mem_append_order_lt
          (show w = (x1 ++ ctx.1) ++ (x2 ++ ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
          (List.mem_append_right x1 hc1)
          (List.mem_append_left x3 (List.mem_append_right x2 ha2))
        have := hno_ca i j hi hj hci haj; omega
      · obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha2
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
        let off := (x1 ++ ctx.1 ++ x2).length
        have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by
          simpa [List.append_assoc] using hwx
        have hwa : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
          have hget := congrArg (fun l ↦ l[off + ia]?) hwx2
          rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
            List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hia, List.getElem?_eq_getElem hia,
            Option.some.injEq] at hget
          exact hget.trans hiaEq
        have hwc : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
          have hget := congrArg (fun l ↦ l[off + ic]?) hwx2
          rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
            List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
            Option.some.injEq] at hget
          exact hget.trans hicEq
        have halt : off + ia < M := by
          by_contra hge
          by_cases hjb : off + ia < M + 2 * n
          · have : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hab (hwa.symm.trans this)
          · have : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            exact hac (hwa.symm.trans this)
        have hcge : M + 2 * n ≤ off + ic := by
          by_contra hltc
          by_cases hia' : off + ic < M
          · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp
            exact hac (this.symm.trans hwc)
          · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hbc (this.symm.trans hwc)
        have hib_lt : M - off < ctx.2.length := by omega
        have hwb : w[M]'(by simp [w, wordPow_singleton]; omega) = b := by
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
          simp
        have hgetb := congrArg (fun l ↦ l[M]?) hwx2
        rw [List.getElem?_eq_getElem (by simp [w, wordPow_singleton]; omega), hwb,
          List.getElem?_append_right (by omega : off ≤ M),
          List.getElem?_append_left hib_lt, List.getElem?_eq_getElem hib_lt,
          Option.some.injEq] at hgetb
        exact hb_ctx2 (hgetb ▸ List.getElem_mem hib_lt)
    have hc_in_ctx2 : c ∈ ctx.2 := by
      by_contra hnc2
      have hc1 : c ∈ ctx.1 := List.count_pos_iff.mp (by
        have := hcnt_split c; have := List.count_eq_zero.mpr hnc2; omega)
      obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha_in_ctx1
      obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
      let off := x1.length
      have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by
        simpa [List.append_assoc] using hwx
      have hwa : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
        have hget := congrArg (fun l ↦ l[off + ia]?) hwx1
        rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
          List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hia, List.getElem?_eq_getElem hia,
          Option.some.injEq] at hget
        exact hget.trans hiaEq
      have hwc : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
        have hget := congrArg (fun l ↦ l[off + ic]?) hwx1
        rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
          List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
          Option.some.injEq] at hget
        exact hget.trans hicEq
      have halt : off + ia < M := by
        by_contra hge
        by_cases hjb : off + ia < M + 2 * n
        · have : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hab (hwa.symm.trans this)
        · have : w[off + ia]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          exact hac (hwa.symm.trans this)
      have hcge : M + 2 * n ≤ off + ic := by
        by_contra hltc
        by_cases hia' : off + ic < M
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          exact hac (this.symm.trans hwc)
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hbc (this.symm.trans hwc)
      have hib_lt : M - off < ctx.1.length := by omega
      have hwb : w[M]'(by simp [w, wordPow_singleton]; omega) = b := by
        simp only [w, wordPow_singleton]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp
      have hgetb := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem (by simp [w, wordPow_singleton]; omega), hwb,
        List.getElem?_append_right (by omega : off ≤ M),
        List.getElem?_append_left hib_lt, List.getElem?_eq_getElem hib_lt,
        Option.some.injEq] at hgetb
      exact hb_ctx1 (hgetb ▸ List.getElem_mem hib_lt)
    have hwx1_top : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by
      simpa [List.append_assoc] using hwx
    have hwx2_top : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by
      simpa [List.append_assoc] using hwx
    have hwxx2_top : w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) := by
      simpa [List.append_assoc] using hwx
    have hctx1_end : (x1 ++ ctx.1).length ≤ M := by
      by_contra hgt
      have hget := congrArg (fun l ↦ l[M]?) hwx1_top
      have hwb : w[M]? = some b := by
        simp only [w, wordPow_singleton]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self, List.getElem?_replicate]
        simp [show 0 < 2 * n by omega]
      rw [hwb] at hget
      by_cases h1 : M < x1.length
      · obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha_in_ctx1
        have hwa : w[x1.length + ia]'(by rw [hwx]; simp only [List.length_append]; omega) =
          a := by
          have hg := congrArg (fun l ↦ l[x1.length + ia]?) hwx1_top
          rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [List.length_append]; omega),
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left hia, List.getElem?_eq_getElem hia, Option.some.injEq] at hg
          exact hg.trans hiaEq
        by_cases hjb : x1.length + ia < M + 2 * n
        · have : w[x1.length + ia]'(by rw [hwx]; simp only [List.length_append]; omega) = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hab (hwa.symm.trans this)
        · have : w[x1.length + ia]'(by rw [hwx]; simp only [List.length_append]; omega) = c := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          exact hac (hwa.symm.trans this)
      · have hib : M - x1.length < ctx.1.length := by simp only [List.length_append] at hgt; omega
        rw [List.getElem?_append_right (by omega : x1.length ≤ M),
          List.getElem?_append_left hib, List.getElem?_eq_getElem hib, Option.some.injEq] at hget
        exact hb_ctx1 (hget ▸ List.getElem_mem hib)
    have hctx2_start : M + 2 * n ≤ (x1 ++ ctx.1 ++ x2).length := by
      by_contra hlt2
      let off := (x1 ++ ctx.1 ++ x2).length
      by_cases h2 : off + ctx.2.length ≤ M + 2 * n
      · obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc_in_ctx2
        have hwc : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
          have hg := congrArg (fun l ↦ l[off + ic]?) hwx2_top
          rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
            List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
            Option.some.injEq] at hg
          exact hg.trans hicEq
        by_cases hia' : off + ic < M
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          exact hac (this.symm.trans hwc)
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hbc (this.symm.trans hwc)
      · have hib : M + 2 * n - 1 - off < ctx.2.length := by omega
        have hget := congrArg (fun l ↦ l[M + 2 * n - 1]?) hwx2_top
        have hwb : w[M + 2 * n - 1]? = some b := by
          simp only [w, wordPow_singleton]
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.length_replicate, List.getElem?_replicate]
          simp [show M + 2 * n - 1 - M < 2 * n by omega]
        rw [hwb,
          List.getElem?_append_right (by omega : off ≤ M + 2 * n - 1),
          List.getElem?_append_left hib, List.getElem?_eq_getElem hib, Option.some.injEq] at hget
        exact hb_ctx2 (hget ▸ List.getElem_mem hib)
    let pLen : ℕ := M - (x1 ++ ctx.1).length
    let qLen : ℕ := (x1 ++ ctx.1 ++ x2).length - (M + 2 * n)
    have hx2_eq : x2 = wordPow [a] pLen ++ wordPow [b] (2 * n) ++ wordPow [c] qLen := by
      have hlen2 : x2.length = pLen + 2 * n + qLen := by
        simp only [pLen, qLen, List.length_append] at hctx1_end hctx2_start ⊢; omega
      apply List.ext_getElem
      · simp only [List.length_append, wordPow_singleton, List.length_replicate, hlen2]
      · intro i hi1 hi2
        have hget := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?) hwxx2_top
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        rw [List.getElem?_eq_getElem hltw,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hget
        rw [← hget]
        have hMp : x1.length + ctx.1.length + pLen = M := by
          simp only [pLen, List.length_append] at hctx1_end ⊢; omega
        simp only [w, wordPow_singleton]
        by_cases h1 : i < pLen
        · rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate]; omega),
            List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate]; omega),
            List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate]; omega),
            List.getElem_append_left (by simp only [List.length_replicate]; omega)]
          simp
        · by_cases h2 : i < pLen + 2 * n
          · rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate]; omega),
              List.getElem_append_right (by
                  simp only [List.length_append, List.length_replicate]; omega),
              List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate]; omega),
              List.getElem_append_right (by simp only [List.length_replicate]; omega)]
            simp
          · rw [List.getElem_append_right (by
                  simp only [List.length_append, List.length_replicate]; omega),
              List.getElem_append_right (by
                  simp only [List.length_append, List.length_replicate]; omega)]
            simp
    -- Clamp `p' = min k pLen`, `q' = min k qLen`: `y2 = a^{p'} b^n c^{q'} ∈ S`!
    let p' : ℕ := min k pLen
    let q' : ℕ := min k qLen
    let y2 : List α := wordPow [a] p' ++ wordPow [b] n ++ wordPow [c] q'
    have hx2_ge : k ≤ x2.length := by rw [hx2_eq]; simp [wordPow_singleton]; omega
    rw [hSEq, mem_sltLanguage_of_ge hx2_ge] at hx2S
    have hy2S : y2 ∈ p.selection := by
      rw [hSEq, mem_sltLanguage_of_ge (by simp [y2, wordPow_singleton]; omega)]
      refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
      · have hB : y2.take k = x2.take k := by
          rw [hx2_eq]
          apply List.ext_getElem
          · simp [y2, wordPow_singleton]; omega
          · intro i hi1 hi2
            have hi_lt : i < k := by simp [y2, wordPow_singleton] at hi1; omega
            simp only [List.getElem_take, y2, wordPow_singleton]
            by_cases hia : i < p'
            · have hip : i < pLen := lt_of_lt_of_le hia (min_le_right _ _)
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp
            · have hpeq : p' = pLen := by
                have := min_le_left k pLen
                by_cases h : k ≤ pLen
                · have : p' = k := min_eq_left h; omega
                · exact min_eq_right (Nat.le_of_not_ge h)
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
        exact hB ▸ hx2S.1
      · have hy2len : y2.length = p' + n + q' := by simp [y2, wordPow_singleton]; omega
        have hj_lt : j + k < p' + n + q' := by omega
        by_cases h1 : j < p'
        · have hp_le : p' ≤ pLen := min_le_right _ _
          have hsub : (y2.drop j).take k = (x2.drop (pLen - p' + j)).take k := by
            rw [hx2_eq]
            apply List.ext_getElem
            · simp [y2, wordPow_singleton]; omega
            · intro i hi1 hi2
              have hi_lt : i < k := by simp [y2, wordPow_singleton] at hi1; omega
              simp only [List.getElem_take, List.getElem_drop, y2, wordPow_singleton]
              by_cases hji : j + i < p'
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega)]
                simp
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
          rw [hsub]
          exact hx2S.2.1 (pLen - p' + j) (by omega)
            (by rw [hx2_eq]; simp [wordPow_singleton]; omega)
        · by_cases h2 : j + k ≤ p' + n
          · have hsub : (y2.drop j).take k = (x2.drop (pLen + 1)).take k := by
              rw [hx2_eq]
              apply List.ext_getElem
              · simp [y2, wordPow_singleton]; omega
              · intro i hi1 hi2
                have hi_lt : i < k := by simp [y2, wordPow_singleton] at hi1; omega
                simp only [List.getElem_take, List.getElem_drop, y2, wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
            rw [hsub]
            exact hx2S.2.1 (pLen + 1) (by omega)
              (by rw [hx2_eq]; simp [wordPow_singleton]; omega)
          · have hq_le : q' ≤ qLen := min_le_right _ _
            have hq_le_k : q' ≤ k := min_le_left _ _
            have hj_lt_pb : j < p' + n := by omega
            let off := pLen + 2 * n - (p' + n - j)
            have hsub : (y2.drop j).take k = (x2.drop off).take k := by
              rw [hx2_eq]
              apply List.ext_getElem
              · simp [y2, off, wordPow_singleton]; omega
              · intro i hi1 hi2
                have hi_lt : i < k := by simp [y2, wordPow_singleton] at hi1; omega
                simp only [List.getElem_take, List.getElem_drop, y2, off, wordPow_singleton]
                by_cases hji : j + i < p' + n
                · rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega),
                    List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
                · rw [List.getElem_append_right (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
            rw [hsub]
            exact hx2S.2.1 off (by simp only [off]; omega)
              (by rw [hx2_eq]; simp [off, wordPow_singleton]; omega)
      · have hE : y2.drop (y2.length - k) = x2.drop (x2.length - k) := by
          rw [hx2_eq]
          apply List.ext_getElem
          · simp [y2, wordPow_singleton]; omega
          · intro i hi1 hi2
            have hi_lt : i < k := by simp [y2, wordPow_singleton] at hi1; omega
            simp only [List.getElem_drop, y2, wordPow_singleton, List.length_append,
              List.length_replicate]
            have hq_le_k : q' ≤ k := min_le_left _ _
            by_cases hic : k - q' ≤ i
            · have hq_le : q' ≤ qLen := min_le_right _ _
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            · have hqeq : q' = qLen := by
                by_cases h : k ≤ qLen
                · have : q' = k := min_eq_left h; omega
                · exact min_eq_right (Nat.le_of_not_ge h)
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
        exact hE ▸ hx2S.2.2
    -- Apply `(p, ctx)` to `y2` inside `ax2 = a^{n-1-p'} ++ y2 ++ c^{n-1-q'}`!
    have hax2_split : ax2 = wordPow [a] (n - 1 - p') ++ y2 ++ wordPow [c] (n - 1 - q') := by
      have hp_le : p' ≤ n - 1 := le_trans (min_le_left _ _) (by omega)
      have hq_le : q' ≤ n - 1 := le_trans (min_le_left _ _) (by omega)
      simp only [ax2, y2]
      have ha : wordPow [a] (n - 1 - p') ++ wordPow [a] p' = wordPow [a] (n - 1) := by
        rw [← wordPow_add, Nat.sub_add_cancel hp_le]
      have hc : wordPow [c] q' ++ wordPow [c] (n - 1 - q') = wordPow [c] (n - 1) := by
        rw [← wordPow_add, Nat.add_sub_cancel' hq_le]
      calc wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)
          = (wordPow [a] (n - 1 - p') ++ wordPow [a] p') ++ wordPow [b] n ++
              (wordPow [c] q' ++ wordPow [c] (n - 1 - q')) := by rw [ha, hc]
        _ = wordPow [a] (n - 1 - p') ++ (wordPow [a] p' ++ wordPow [b] n ++ wordPow [c] q') ++
              wordPow [c] (n - 1 - q') := by simp [List.append_assoc]
    have hax2G : ax2 ∈ intLanguage G' := by
      rw [hEq]; exact mem_langECSLTStep_iff.mpr (Or.inr rfl)
    have hbadL : wordPow [a] (n - 1 - p') ++ ctx.1 ++ y2 ++ ctx.2 ++
        wordPow [c] (n - 1 - q') ∈ langECSLTStep a b c n := by
      rw [← hEq]
      exact intStep_mem_intLanguage hax2G (intStep_iff.mpr ⟨wordPow [a] (n - 1 - p'), y2,
        wordPow [c] (n - 1 - q'), hax2_split, p, hp, hy2S, ctx, hctx, rfl⟩)
    have hcb_bad : (wordPow [a] (n - 1 - p') ++ ctx.1 ++ y2 ++ ctx.2 ++
        wordPow [c] (n - 1 - q')).count b = n := by
      have h1 : ctx.1.count b = 0 := List.count_eq_zero.mpr hb_ctx1
      have h2 : ctx.2.count b = 0 := List.count_eq_zero.mpr hb_ctx2
      simp only [List.count_append, y2, wordPow_singleton, List.count_replicate,
        beq_iff_eq, hab, hbc.symm, ↓reduceIte, h1, h2]
      omega
    have hlen_bad : ax2.length <
        (wordPow [a] (n - 1 - p') ++ ctx.1 ++ y2 ++ ctx.2 ++ wordPow [c] (n - 1 -
          q')).length := by
      have h1 := congrArg List.length hax2_split
      have h2 := congrArg List.length hwx
      have h3 := congrArg List.length hxEq
      simp only [List.length_append] at h1 h2 h3 ⊢
      omega
    rcases mem_langECSLTStep_iff.mp hbadL with ⟨r, _, hbadEq⟩ | hbadEq
    · rw [hbadEq] at hcb_bad
      simp [wordPow_singleton, List.count_replicate, hab, hbc.symm] at hcb_bad
      omega
    · rw [hbadEq] at hlen_bad
      exact Nat.lt_irrefl _ hlen_bad
  · have hlen := congrArg List.length hwx
    have hlenx := congrArg List.length hxEq
    have hwl : w.length = 2 * M + 2 * n := by simp [w, wordPow_singleton]; omega
    have haxl : x.length = 3 * n - 2 := by rw [hax2Eq]; simp [wordPow_singleton]; omega
    simp only [List.length_append] at hlen hlenx
    omega

/-- **Lemma 4.2 (`l-ic-33`, `main.tex:923-944`)**:
For all `n ≥ 2`, `L_n = {a^m b^{2n} c^m | m ≥ n} ∪ {a^{n-1} b^n c^{n-1}}` belongs to
`(IC (SLT n) ∩ IC FIN) \ IC (SLT (n - 1))`. -/
theorem lemma_ic_33 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n : ℕ} (hn : 2 ≤ n) :
    langECSLTStep a b c n ∈ IC (SLT n) ∧
    langECSLTStep a b c n ∈ IC FIN ∧
    langECSLTStep a b c n ∉ IC (SLT (n - 1)) := by
  classical
  let V : Finset α := {a, b, c}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hpowV : ∀ {x : α}, x ∈ V → ∀ k : ℕ, wordPow [x] k ∈ alphabetStar V := fun hx k ↦
    mem_alphabetStar.mpr (fun z hz ↦ by
      simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ hx)
  let ax1 := wordPow [a] n ++ wordPow [b] (2 * n) ++ wordPow [c] n
  let ax2 := wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)
  have hAxV : ∀ w ∈ ([ax1, ax2] : List (List α)), w ∈ alphabetStar V := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨hpowV haV _, hpowV hbV _⟩, hpowV hcV _⟩
  have hCtxV : ∀ ctx ∈ ([([a], [c])] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := by
    intro ctx hctx
    simp only [List.mem_singleton] at hctx; subst hctx
    exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ haV),
      mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩
  -- Shared helper: wrapping `([a], [c])` around any subword `x2` of `a^m b^{2n} c^m` that
  -- starts with `a` and ends with `c` (or equals `b^{2n}`) yields `a^{m+1} b^{2n} c^{m+1}`!
  have hwrap_ac : ∀ (m : ℕ) (x1 x2 x3 : List α),
      wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m = x1 ++ x2 ++ x3 →
      x1.length ≤ m → (x1 ++ x2).length ≥ m + 2 * n →
      x1 ++ [a] ++ x2 ++ [c] ++ x3 =
        wordPow [a] (m + 1) ++ wordPow [b] (2 * n) ++ wordPow [c] (m + 1) := by
    intro m x1 x2 x3 hEq hle1 hge12
    have hlenAll := congrArg List.length hEq
    simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlenAll
    have hx1_eq : x1 = wordPow [a] x1.length := by
      have h1 := congrArg (List.take x1.length) hEq
      rw [List.append_assoc (wordPow [a] m),
        List.take_append_of_le_length (by simp [wordPow_singleton]; omega),
        List.append_assoc x1, List.take_append_of_le_length (le_refl _), List.take_length] at h1
      rw [← h1, wordPow_singleton, List.take_replicate, min_eq_left hle1, wordPow_singleton,
        List.length_replicate]
    have hx3_eq : x3 = wordPow [c] x3.length := by
      have h1 := congrArg (List.drop (x1 ++ x2).length) hEq
      rw [List.drop_left] at h1
      rw [← h1, wordPow_singleton]
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_append, wordPow_singleton,
          List.length_replicate] at hge12 ⊢
      · intro i hi1 hi2
        have hlen12 : m + 2 * n ≤ x1.length + x2.length := by
          simpa only [List.length_append] using hge12
        rw [List.getElem_drop, List.getElem_append_right (by
          simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega)]
        simp [wordPow_singleton]
    have hmid_eq : x2 = wordPow [a] (m - x1.length) ++ wordPow [b] (2 * n) ++
        wordPow [c] (m - x3.length) := by
      have h1 := congrArg (fun l ↦ (l.drop x1.length).take x2.length) hEq
      rw [List.append_assoc x1, List.drop_left, List.take_append_of_le_length (le_refl _),
        List.take_length] at h1
      rw [← h1]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_append, wordPow_singleton,
          List.length_replicate] at hge12 ⊢
        omega
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_drop, wordPow_singleton]
        by_cases h1 : x1.length + i < m
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]
          simp
        · by_cases h2 : x1.length + i < m + 2 * n
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
    have hx3_le : x3.length ≤ m := by
      simp only [List.length_append] at hge12; omega
    have ha_sum : wordPow [a] x1.length ++ [a] ++ wordPow [a] (m - x1.length) =
        wordPow [a] (m + 1) := by
      rw [wordPow_singleton, wordPow_singleton, wordPow_singleton, ← List.replicate_one,
        ← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    have hc_sum : wordPow [c] (m - x3.length) ++ [c] ++ wordPow [c] x3.length =
        wordPow [c] (m + 1) := by
      rw [wordPow_singleton, wordPow_singleton, wordPow_singleton, ← List.replicate_one,
        ← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    calc x1 ++ [a] ++ x2 ++ [c] ++ x3
        = wordPow [a] x1.length ++ [a] ++
            (wordPow [a] (m - x1.length) ++ wordPow [b] (2 * n) ++ wordPow [c] (m - x3.length)) ++
            [c] ++ wordPow [c] x3.length := by
          rw [hmid_eq]; nth_rw 1 [hx1_eq]; nth_rw 2 [hx3_eq]
      _ = (wordPow [a] x1.length ++ [a] ++ wordPow [a] (m - x1.length)) ++ wordPow [b] (2 * n) ++
            (wordPow [c] (m - x3.length) ++ [c] ++ wordPow [c] x3.length) := by
          simp [List.append_assoc]
      _ = wordPow [a] (m + 1) ++ wordPow [b] (2 * n) ++ wordPow [c] (m + 1) := by
          rw [ha_sum, hc_sum]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `L_n ∈ IC (SLT n)`
    let S : Language α :=
      sltLanguage n ({wordPow [a] n} : Finset (List α)) (wordsOfLength V n)
        ({wordPow [c] n} : Finset (List α)) (∅ : Finset (List α))
    have hSOver : OverAlphabet V S := by
      apply overAlphabet_iff.mpr
      intro w hw
      by_cases hlen : w.length < n
      · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
      · have hge : n ≤ w.length := Nat.le_of_not_lt hlen
        rw [mem_sltLanguage_of_ge hge] at hw
        apply mem_alphabetStar.mpr
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hin : i < n
        · have hB : w.take n = wordPow [a] n := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.1)
          have hget := congrArg (fun l ↦ l[i]?) hB
          simp only [List.getElem?_take_of_lt hin, List.getElem?_eq_getElem hi,
            wordPow_singleton, List.getElem?_replicate, hin, ↓reduceIte, Option.some.injEq] at hget
          exact hget.symm ▸ haV
        · by_cases hiE : w.length - n ≤ i
          · have hE : w.drop (w.length - n) = wordPow [c] n :=
              Finset.mem_singleton.mp (Finset.mem_coe.mp hw.2.2)
            have hget := congrArg (fun l ↦ l[i - (w.length - n)]?) hE
            have hsub : w.length - n + (i - (w.length - n)) = i := by omega
            have hlt : i - (w.length - n) < n := by omega
            rw [List.getElem?_drop, hsub, List.getElem?_eq_getElem hi, wordPow_singleton,
              List.getElem?_replicate] at hget
            simp only [hlt, ↓reduceIte, Option.some.injEq] at hget
            exact hget.symm ▸ hcV
          · have hI := mem_wordsOfLength.mp (Finset.mem_coe.mp (hw.2.1 i (by omega) (by omega)))
            apply mem_alphabetStar.mp hI.1
            rw [List.mem_iff_getElem]
            exact ⟨0, by simp; omega, by simp⟩
    let p : SelectionPair α := ⟨S, [([a], [c])]⟩
    let G : ContextualGrammar α := ⟨V, [p], [ax1, ax2]⟩
    refine mem_ic_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun q hq ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨hSOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨by omega, hSOver,
        {wordPow [a] n}, wordsOfLength V n, {wordPow [c] n}, ∅, ?_,
        fun _ hw ↦ mem_wordsOfLength.mp hw, ?_, by simp, rfl⟩⟩, hCtxV⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨hpowV haV n, by simp [wordPow_singleton]⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨hpowV hcV n, by simp [wordPow_singleton]⟩
    · ext w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact mem_langECSLTStep_iff.mpr (Or.inl ⟨n, le_refl n, rfl⟩)
          · exact mem_langECSLTStep_iff.mpr (Or.inr rfl)
        · intro x y _ hxL hstep
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hq; subst hq
          simp only [p, List.mem_singleton] at hctx; subst hctx
          have hge2 : n ≤ x2.length := by
            by_contra hlt
            rw [mem_sltLanguage_of_lt (Nat.lt_of_not_ge hlt)] at hx2S; simp at hx2S
          rw [mem_sltLanguage_of_ge hge2] at hx2S
          have hB : x2.take n = wordPow [a] n := Finset.mem_singleton.mp (Finset.mem_coe.mp hx2S.1)
          have hE : x2.drop (x2.length - n) = wordPow [c] n :=
            Finset.mem_singleton.mp (Finset.mem_coe.mp hx2S.2.2)
          have hca2 : n ≤ x2.count a := by
            have h1 := congrArg (List.count a) (List.take_append_drop n x2)
            rw [List.count_append, hB, wordPow_singleton, List.count_replicate] at h1
            simp at h1; omega
          have hcc2 : n ≤ x2.count c := by
            have h1 := congrArg (List.count c) (List.take_append_drop (x2.length - n) x2)
            rw [List.count_append, hE, wordPow_singleton, List.count_replicate] at h1
            simp at h1; omega
          rcases mem_langECSLTStep_iff.mp hxL with ⟨m, hm, hmEq⟩ | hax2Eq
          · have hax1 : x1.length ≤ m := by
              by_contra hgt
              have hget := congrArg (fun l ↦ l[x1.length]?) (hmEq.symm.trans hxEq)
              have hR : (x1 ++ x2 ++ x3)[x1.length]? = some a := by
                rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_append_left (by omega)]
                have h0 := congrArg (fun l ↦ l[0]?) hB
                rw [List.getElem?_take_of_lt (by omega : 0 < n), wordPow_singleton,
                  List.getElem?_replicate] at h0
                simpa [show 0 < n by omega] using h0
              rw [hR] at hget
              by_cases hltb : x1.length < m + 2 * n
              · simp only [wordPow_singleton] at hget
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega),
                  List.length_replicate, List.getElem?_replicate] at hget
                simp only [show x1.length - m < 2 * n by omega, ↓reduceIte,
                  Option.some.injEq] at hget
                exact hab hget.symm
              · simp only [wordPow_singleton] at hget
                rw [List.getElem?_append_right (by simp; omega), List.length_append,
                  List.length_replicate, List.length_replicate, List.getElem?_replicate] at hget
                by_cases hltc : x1.length - (m + 2 * n) < m
                · simp only [hltc, ↓reduceIte, Option.some.injEq] at hget
                  exact hac hget.symm
                · simp only [hltc, ↓reduceIte] at hget
                  exact absurd hget (by simp)
            have hax12 : m + 2 * n ≤ (x1 ++ x2).length := by
              by_contra hlt
              have hpos : 1 ≤ x2.length := by omega
              have hget := congrArg (fun l ↦ l[(x1 ++ x2).length - 1]?) (hmEq.symm.trans hxEq)
              have hR : (x1 ++ x2 ++ x3)[(x1 ++ x2).length - 1]? = some c := by
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega)]
                have hsub : (x1 ++ x2).length - 1 - x1.length = x2.length - 1 := by
                  simp only [List.length_append]; omega
                rw [hsub]
                have h0 := congrArg (fun l ↦ l[n - 1]?) hE
                rw [List.getElem?_drop, show x2.length - n + (n - 1) = x2.length - 1 by omega,
                  wordPow_singleton, List.getElem?_replicate] at h0
                simpa [show n - 1 < n by omega] using h0
              rw [hR] at hget
              have hlt12 : (x1 ++ x2).length < m + 2 * n := Nat.lt_of_not_ge hlt
              by_cases hlta : (x1 ++ x2).length - 1 < m
              · simp only [wordPow_singleton] at hget
                rw [List.getElem?_append_left (by
                    simp only [List.length_append, List.length_replicate] at hlt12 ⊢; omega),
                  List.getElem?_append_left (by simp only [List.length_replicate]; omega),
                  List.getElem?_replicate] at hget
                simp only [hlta, ↓reduceIte, Option.some.injEq] at hget
                exact hac hget
              · simp only [wordPow_singleton] at hget
                rw [List.getElem?_append_left (by
                    simp only [List.length_append, List.length_replicate] at hlt12 ⊢; omega),
                  List.getElem?_append_right (by simp only [List.length_replicate]; omega),
                  List.length_replicate, List.getElem?_replicate] at hget
                simp only [show (x1 ++ x2).length - 1 - m < 2 * n by omega, ↓reduceIte,
                  Option.some.injEq] at hget
                exact hbc hget
            exact mem_langECSLTStep_iff.mpr
              (Or.inl ⟨m + 1, by omega, hwrap_ac m x1 x2 x3 (hmEq.symm.trans hxEq) hax1 hax12⟩)
          · exfalso
            have hcnt := congrArg (fun l ↦ l.count a) (hax2Eq.symm.trans hxEq)
            simp only [List.count_append, wordPow_singleton, List.count_replicate,
              beq_iff_eq, hab.symm, hac.symm, ↓reduceIte] at hcnt
            omega
      · intro hwL
        rcases mem_langECSLTStep_iff.mp hwL with ⟨m, hm, rfl⟩ | rfl
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm hwL
          induction d with
          | zero => exact axiom_mem_intLanguage (by simp [G, ax1])
          | succ d ih =>
            have hEq : wordPow [a] (n + (d + 1)) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + (d +
              1)) =
                [] ++ [a] ++ (wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + d)) ++
                  [c] ++ [] := by
              rw [show n + (d + 1) = (n + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            refine intStep_mem_intLanguage ih (intStep_iff.mpr ⟨[],
              wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + d), [], by simp,
              p, by simp [G], ?_, ([a], [c]), by simp [p], rfl⟩)
            rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)]
            simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe,
              mem_wordsOfLength]
            have hwV : wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + d) ∈
                alphabetStar V :=
              append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨hpowV haV _, hpowV hbV _⟩, hpowV hcV _⟩
            refine ⟨?_, fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr (fun x hx ↦
                mem_alphabetStar.mp hwV x (List.mem_of_mem_drop (List.mem_of_mem_take hx))),
              by simp only [List.length_take, List.length_drop]; omega⟩, ?_⟩
            · rw [List.append_assoc, List.take_append_of_le_length (by simp [wordPow_singleton])]
              simp [wordPow_singleton, List.take_replicate]
            · have hidx : (wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n +
              d)).length - n =
                  (wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] d).length := by
                simp [wordPow_singleton]; omega
              have hsplit : wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + d) =
                  (wordPow [a] (n +
                    d) ++ wordPow [b] (2 * n) ++ wordPow [c] d) ++ wordPow [c] n := by
                conv_lhs =>
                  rw [show wordPow [c] (n + d) = wordPow [c] d ++ wordPow [c] n by
                    rw [Nat.add_comm n d, wordPow_add]]
                simp [List.append_assoc]
              rw [hidx, hsplit, List.drop_left]
        · exact axiom_mem_intLanguage (by simp [G, ax2])
  · -- Part 2: `L_n ∈ IC FIN`
    let S : Language α := {wordPow [b] (2 * n)}
    let p : SelectionPair α := ⟨S, [([a], [c])]⟩
    let G : ContextualGrammar α := ⟨V, [p], [ax1, ax2]⟩
    refine mem_ic_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun q hq ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hq; subst hq
      have hSOver : OverAlphabet V S := overAlphabet_iff.mpr (by
        rintro w rfl; exact hpowV hbV (2 * n))
      exact ⟨hSOver, mem_fin_iff.mpr ⟨V, isFiniteOn_iff.mpr ⟨hSOver, Set.finite_singleton _⟩⟩,
        hCtxV⟩
    · ext w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact mem_langECSLTStep_iff.mpr (Or.inl ⟨n, le_refl n, rfl⟩)
          · exact mem_langECSLTStep_iff.mpr (Or.inr rfl)
        · intro x y _ hxL hstep
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hq; subst hq
          simp only [p, List.mem_singleton] at hctx; subst hctx
          have hx2b : x2 = wordPow [b] (2 * n) := hx2S
          subst hx2b
          rcases mem_langECSLTStep_iff.mp hxL with ⟨m, hm, hmEq⟩ | hax2Eq
          · have hcntb := congrArg (fun l ↦ l.count b) (hmEq.symm.trans hxEq)
            simp only [List.count_append, wordPow_singleton, List.count_replicate,
              beq_iff_eq, hab, hbc.symm, ↓reduceIte] at hcntb
            have hx1b : b ∉ x1 := List.count_eq_zero.mp (by omega)
            have hx3b : b ∉ x3 := List.count_eq_zero.mp (by omega)
            have hx1_len : x1.length = m := by
              by_contra hne
              rcases Nat.lt_or_gt.mp hne with hlt | hgt
              · have hget := congrArg (fun l ↦ l[x1.length]?) (hmEq.symm.trans hxEq)
                rw [List.append_assoc x1, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega)] at hget
                simp only [wordPow_singleton, List.getElem?_replicate, show 0 < 2 * n by omega,
                  hlt, ↓reduceIte, Option.some.injEq] at hget
                exact hab hget
              · have hget := congrArg (fun l ↦ l[m]?) (hmEq.symm.trans hxEq)
                rw [List.append_assoc x1, List.getElem?_append_left hgt,
                  List.getElem?_eq_getElem hgt,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  List.getElem?_append_right (by simp [wordPow_singleton])] at hget
                simp only [wordPow_singleton, List.length_replicate, Nat.sub_self,
                  List.getElem?_replicate, show 0 < 2 * n by omega, ↓reduceIte,
                  Option.some.injEq] at hget
                exact hx1b (hget ▸ List.getElem_mem hgt)
            exact mem_langECSLTStep_iff.mpr (Or.inl ⟨m + 1, by omega, hwrap_ac m x1
              (wordPow [b] (2 * n)) x3 (hmEq.symm.trans hxEq) (by omega)
              (by simp [wordPow_singleton]; omega)⟩)
          · exfalso
            have hcntb := congrArg (fun l ↦ l.count b) (hax2Eq.symm.trans hxEq)
            simp only [List.count_append, wordPow_singleton, List.count_replicate,
              beq_iff_eq, hab, hbc.symm, ↓reduceIte] at hcntb
            omega
      · intro hwL
        rcases mem_langECSLTStep_iff.mp hwL with ⟨m, hm, rfl⟩ | rfl
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm hwL
          induction d with
          | zero => exact axiom_mem_intLanguage (by simp [G, ax1])
          | succ d ih =>
            have hEq : wordPow [a] (n + (d + 1)) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + (d +
              1)) =
                wordPow [a] (n + d) ++ [a] ++ wordPow [b] (2 * n) ++ [c] ++ wordPow [c] (n +
                  d) := by
              rw [show n + (d + 1) = (n + d) + 1 by omega, wordPow_succ_right, wordPow_succ]
              simp [List.append_assoc]
            rw [hEq]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] (n + d),
              wordPow [b] (2 * n), wordPow [c] (n + d), rfl, p, by simp [G], rfl,
              ([a], [c]), by simp [p], rfl⟩)
        · exact axiom_mem_intLanguage (by simp [G, ax2])
  · exact lemma_ic_33_not_mem_slt_lt hab hac hbc (by omega) (by omega)

end Papers.arxiv_2208_14725
