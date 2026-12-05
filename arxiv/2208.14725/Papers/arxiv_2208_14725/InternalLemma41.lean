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
# Internal Contextual Grammars: Lemma 4.1 (`l-ic-32`), Disproof & Full-Alphabet Repair

This module formalizes Lemma 4.1 (`l-ic-32`, `main.tex:895-921`) of Dassow and Truthe
(`arXiv:2208.14725`), together with its public refutation under the standing subalphabet
definition (`U ⊆ V`) and its sharp repair under the full-alphabet restriction (`U = V`).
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

/-! ## Lemma 4.1 (`l-ic-32`, `main.tex:895-921`) -/

/-- Witness language `L = {a c^n b d^n | n ≥ 0}` from Lemma `l-ic-32` (`main.tex:895-921`). -/
def langIC32 (a b c d : α) : Language α :=
  {w : List α | ∃ n : ℕ, w = [a] ++ wordPow [c] n ++ [b] ++ wordPow [d] n}

theorem mem_langIC32_iff {a b c d : α} {w : List α} :
    w ∈ langIC32 a b c d ↔ ∃ n : ℕ, w = [a] ++ wordPow [c] n ++ [b] ++ wordPow [d] n :=
  Iff.rfl

/-- Positive half of Lemma 4.1 (`l-ic-32`): `langIC32 a b c d ∈ IC (SLT 1)`. -/
theorem lemma_ic_32_mem_slt1 {a b c d : α} (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    langIC32 a b c d ∈ IC (SLT 1) := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  let S : Language α :=
    sltLanguage 1 ({[b]} : Finset (List α)) ({[b]} : Finset (List α))
      ({[b]} : Finset (List α)) (∅ : Finset (List α))
  have hS_eq : ∀ w : List α, w ∈ S ↔ ∃ k : ℕ, 1 ≤ k ∧ w = wordPow [b] k := by
    intro w
    constructor
    · intro hw
      by_cases hlen : w.length < 1
      · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
      · have hge : 1 ≤ w.length := Nat.le_of_not_lt hlen
        rw [mem_sltLanguage_of_ge hge] at hw
        refine ⟨w.length, hge, ?_⟩
        rw [wordPow_singleton]
        apply List.ext_getElem (by simp)
        intro i hi _
        by_cases hi0 : i = 0
        · subst hi0
          have hB : w.take 1 = [b] := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.1)
          have h0 := congrArg (fun l ↦ l[0]?) hB
          simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_eq_getElem hi,
            List.getElem?_cons_zero, Option.some.injEq] at h0
          simp [h0]
        · by_cases hiL : i = w.length - 1
          · have hE : w.drop (w.length - 1) = [b] :=
              Finset.mem_singleton.mp (Finset.mem_coe.mp hw.2.2)
            have h0 := congrArg (fun l ↦ l[0]?) hE
            simp only [List.getElem?_drop, Nat.add_zero,
              List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
              List.getElem?_cons_zero, Option.some.injEq] at h0
            have hwi : w[i]'hi = w[w.length - 1]'(by omega) := by congr 1
            simp [hwi.trans h0]
          · have hI : (w.drop i).take 1 = [b] :=
              Finset.mem_singleton.mp (Finset.mem_coe.mp (hw.2.1 i (by omega) (by omega)))
            have h0 := congrArg (fun l ↦ l[0]?) hI
            simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
              Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
              Option.some.injEq] at h0
            simp [h0]
    · rintro ⟨k, hk, rfl⟩
      rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      refine ⟨by simp [wordPow_singleton, List.take_replicate, min_eq_left hk],
        fun j _ hj2 ↦ by
          simp only [wordPow_singleton, List.drop_replicate, List.take_replicate]
          simp [wordPow_singleton] at hj2
          rw [min_eq_left (by omega)]; rfl,
        by simp only [wordPow_singleton, List.length_replicate, List.drop_replicate]
           rw [show k - (k - 1) = 1 by omega]; rfl⟩
  have hSOver : OverAlphabet V S := by
    apply overAlphabet_iff.mpr
    intro w hw
    obtain ⟨k, _, rfl⟩ := (hS_eq w).mp hw
    exact mem_alphabetStar.mpr (fun z hz ↦ by
      simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ hbV)
  let p : SelectionPair α := ⟨S, [([c], [d])]⟩
  let G : ContextualGrammar α := ⟨V, [p], [[a, b]]⟩
  have hValid : ValidGrammar (SLT 1) G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_singleton] at hw; subst hw
      exact mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h
        · exact h ▸ haV
        · exact h ▸ hbV)
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨hSOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨le_refl 1, hSOver,
        {[b]}, {[b]}, {[b]}, ∅, ?_, ?_, ?_, by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbV), rfl⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbV), rfl⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbV), rfl⟩
      · simp only [p, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_singleton] at hx; exact hx ▸ hcV),
          mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_singleton] at hx; exact hx ▸ hdV)⟩
  refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
  ext w
  constructor
  · apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_singleton] at hx; subst hx
      exact ⟨0, by simp [wordPow_zero]⟩
    · intro x y _ hxL hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      simp only [p, List.mem_singleton] at hctx; subst hctx
      obtain ⟨k, hk, rfl⟩ := (hS_eq x2).mp hx2S
      rcases hxL with ⟨n, hnEq⟩
      have hcntb : x.count b = 1 := by
        rw [hnEq]
        simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
      have hcnt_split := congrArg (fun l ↦ l.count b) hxEq
      rw [hcntb, List.count_append, List.count_append] at hcnt_split
      have hbk : (wordPow [b] k).count b = k := by simp [wordPow_singleton]
      rw [hbk] at hcnt_split
      have hk1 : k = 1 := by omega
      subst hk1
      have hx1b : b ∉ x1 := List.count_eq_zero.mp (by omega)
      have hx3b : b ∉ x3 := List.count_eq_zero.mp (by omega)
      have hlen1 : x1.length = n + 1 := by
        have hidx : x[x1.length]? = some b := by
          rw [hxEq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
            wordPow_one]
          rfl
        rw [hnEq] at hidx
        by_contra hne
        rcases Nat.lt_or_gt.mp hne with hlt | hgt
        · rw [List.getElem?_append_left (by simp [wordPow_singleton]; omega),
            List.getElem?_append_left (by simp [wordPow_singleton]; omega)] at hidx
          cases h1 : x1.length with
          | zero =>
            rw [h1] at hidx; simp only [List.cons_append, List.getElem?_cons_zero,
              Option.some.injEq] at hidx
            exact hab hidx
          | succ m' =>
            rw [h1, List.getElem?_append_right (by simp), List.length_singleton,
              wordPow_singleton, List.getElem?_replicate] at hidx
            simp only [show m' + 1 - 1 < n by omega, ↓reduceIte, Option.some.injEq] at hidx
            exact hbc hidx.symm
        · rw [List.getElem?_append_right (by simp [wordPow_singleton]; omega),
            wordPow_singleton, List.getElem?_replicate] at hidx
          by_cases hltw : x1.length - ([a] ++ wordPow [c] n ++ [b]).length < n
          · simp only [hltw, ↓reduceIte, Option.some.injEq] at hidx
            exact hbd hidx.symm
          · simp only [hltw, ↓reduceIte] at hidx
            exact absurd hidx (by simp)
      have hx1_eq : x1 = [a] ++ wordPow [c] n := by
        have h1 := congrArg (List.take (n + 1)) (hxEq.symm.trans hnEq)
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          show n + 1 = x1.length by omega, List.take_length] at h1
        rw [List.append_assoc ([a] ++ wordPow [c] n),
          List.take_append_of_le_length (by simp [wordPow_singleton]; omega),
          show x1.length = ([a] ++ wordPow [c] n).length by simp [wordPow_singleton]; omega,
          List.take_length] at h1
        exact h1
      have hx3_eq : x3 = wordPow [d] n := by
        have h1 := congrArg (List.drop (n + 2)) (hxEq.symm.trans hnEq)
        have hL : (x1 ++ wordPow [b] 1).length = n + 2 := by
          rw [hx1_eq]; simp [wordPow_singleton]
        have hR : ([a] ++ wordPow [c] n ++ [b]).length = n + 2 := by
          simp [wordPow_singleton]
        rw [← hL, List.drop_left] at h1
        rw [hL, ← hR, List.drop_left] at h1
        exact h1
      refine ⟨n + 1, ?_⟩
      rw [hx1_eq, hx3_eq, wordPow_one, wordPow_succ_right, wordPow_succ]
      simp [List.append_assoc]
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ n ih =>
      have hEq : [a] ++ wordPow [c] (n + 1) ++ [b] ++ wordPow [d] (n + 1) =
          ([a] ++ wordPow [c] n) ++ [c] ++ [b] ++ [d] ++ wordPow [d] n := by
        rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
      rw [hEq]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨[a] ++ wordPow [c] n, [b], wordPow [d] n,
        by simp [List.append_assoc], p, by simp [G],
        (hS_eq [b]).mpr ⟨1, le_refl 1, by simp⟩, ([c], [d]), by simp [p], rfl⟩)

/-- **Public Disproof of Lemma 4.1 (`l-ic-32`, `main.tex:895-921`)**:
Under the paper's standing definition of selection languages over `U ⊆ V` (`main.tex:587-588`),
the language `L = {a c^n b d^n | n ≥ 0}` IS in `IC COMB` via the combinational selection language
`{b, c, d}^* {b}` over `U = {b, c, d} ⊆ {a, b, c, d}`. -/
theorem lemma_ic_32_disproof {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    langIC32 a b c d ∈ IC COMB := by
  classical
  let V : Finset α := {a, b, c, d}
  let U : Finset α := {b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have hbU : b ∈ U := by simp [U]
  let S : Language α :=
    {w : List α | ∃ u ∈ alphabetStar U, ∃ x ∈ ({b} : Finset α), w = u ++ [x]}
  let p : SelectionPair α := ⟨S, [([c], [d])]⟩
  let G : ContextualGrammar α := ⟨V, [p], [[a, b]]⟩
  have hValid : ValidGrammar COMB G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_singleton] at hw; subst hw
      exact mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h
        · exact h ▸ haV
        · exact h ▸ hbV)
    · simp only [G, List.mem_singleton] at hq; subst hq
      refine ⟨overAlphabet_iff.mpr (fun w ⟨u, huU, x, hx, hEq⟩ ↦ by
            subst hEq
            have hxb : x = b := Finset.mem_singleton.mp hx
            refine append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun z hz ↦ ?_),
              mem_alphabetStar.mpr (fun z hz ↦ by
                simp only [List.mem_singleton] at hz; exact hz ▸ hxb ▸ hbV)⟩
            have hzU := mem_alphabetStar.mp huU z hz
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
            rcases hzU with h | h | h
            · exact h ▸ hbV
            · exact h ▸ hcV
            · exact h ▸ hdV),
          mem_comb_iff.mpr ⟨U, isCombinationalOn_iff.mpr
            ⟨{b}, Finset.singleton_subset_iff.mpr hbU, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
      simp only [p, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hcV),
        mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hdV)⟩
  refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
  ext w
  constructor
  · apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_singleton] at hx; subst hx
      exact ⟨0, by simp [wordPow_zero]⟩
    · intro x y _ hxL hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      simp only [p, List.mem_singleton] at hctx; subst hctx
      rcases hx2S with ⟨u, huU, z, hz, rfl⟩
      have hzb : z = b := Finset.mem_singleton.mp hz; subst z
      rcases hxL with ⟨n, hnEq⟩
      have ha_not_x2 : a ∉ u ++ [b] := by
        intro ha2
        rcases List.mem_append.mp ha2 with hau | hab'
        · have haU := mem_alphabetStar.mp huU a hau
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at haU
          rcases haU with h | h | h
          · exact hab h
          · exact hac h
          · exact had h
        · simp only [List.mem_singleton] at hab'; exact hab hab'
      have hx1_ne : x1 ≠ [] := by
        intro hnil
        have h0 := congrArg List.head? (hxEq.symm.trans hnEq)
        rw [hnil, List.nil_append] at h0
        cases hu2 : u ++ [b] with
        | nil => simp at hu2
        | cons r rs =>
          rw [hu2] at h0
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
          exact ha_not_x2 (by rw [hu2, h0]; simp)
      have hcntb : x.count b = 1 := by
        rw [hnEq]; simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
      have hcnt_split := congrArg (fun l ↦ l.count b) hxEq
      rw [hcntb, List.count_append, List.count_append, List.count_append] at hcnt_split
      have hb_not_x1 : b ∉ x1 := List.count_eq_zero.mp (by simp at hcnt_split; omega)
      have hb_not_u : b ∉ u := List.count_eq_zero.mp (by simp at hcnt_split; omega)
      have hb_not_x3 : b ∉ x3 := List.count_eq_zero.mp (by simp at hcnt_split; omega)
      have hlen12 : (x1 ++ u).length = n + 1 := by
        have hidx : x[(x1 ++ u).length]? = some b := by
          have hrew : x = (x1 ++ u) ++ ([b] ++ x3) := by simpa [List.append_assoc] using hxEq
          rw [hrew, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        rw [hnEq] at hidx
        by_contra hne
        rcases Nat.lt_or_gt.mp hne with hlt | hgt
        · rw [List.getElem?_append_left (by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate] at hlt ⊢; omega),
            List.getElem?_append_left (by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate] at hlt ⊢; omega)] at hidx
          cases hlen : (x1 ++ u).length with
          | zero => exact absurd hlen (Nat.ne_of_gt (by
              simp only [List.length_append]
              have := List.length_pos_of_ne_nil hx1_ne; omega))
          | succ m' =>
            rw [hlen, List.getElem?_append_right (by simp), List.length_singleton,
              wordPow_singleton, List.getElem?_replicate] at hidx
            simp only [show m' + 1 - 1 < n by omega, ↓reduceIte, Option.some.injEq] at hidx
            exact hbc hidx.symm
        · rw [List.getElem?_append_right (by
              simp only [List.length_append, List.length_singleton, wordPow_singleton,
                List.length_replicate] at hgt ⊢; omega),
            wordPow_singleton, List.getElem?_replicate] at hidx
          by_cases hltw : (x1 ++ u).length - ([a] ++ wordPow [c] n ++ [b]).length < n
          · simp only [hltw, ↓reduceIte, Option.some.injEq] at hidx
            exact hbd hidx.symm
          · simp only [hltw, ↓reduceIte] at hidx
            exact absurd hidx (by simp)
      have hx1u_eq : x1 ++ u = [a] ++ wordPow [c] n := by
        have h1 := congrArg (List.take (n + 1)) (hxEq.symm.trans hnEq)
        have hrew : x1 ++ (u ++ [b]) ++ x3 = (x1 ++ u) ++ ([b] ++ x3) := by simp [List.append_assoc]
        rw [hrew, List.take_append_of_le_length (by omega),
          show n + 1 = (x1 ++ u).length by omega, List.take_length] at h1
        rw [List.append_assoc ([a] ++ wordPow [c] n),
          List.take_append_of_le_length (by
            simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate] at hlen12 ⊢; omega),
          show (x1 ++ u).length = ([a] ++ wordPow [c] n).length by
            simp only [List.length_append, List.length_singleton, wordPow_singleton,
              List.length_replicate] at hlen12 ⊢; omega, List.take_length] at h1
        exact h1
      have hx3_eq : x3 = wordPow [d] n := by
        have h1 := congrArg (List.drop (n + 2)) (hxEq.symm.trans hnEq)
        have hL : (x1 ++ (u ++ [b])).length = n + 2 := by
          simp only [List.length_append, List.length_singleton] at hlen12 ⊢; omega
        have hR : ([a] ++ wordPow [c] n ++ [b]).length = n + 2 := by
          simp [wordPow_singleton]
        rw [← hL, List.drop_left] at h1
        rw [hL, ← hR, List.drop_left] at h1
        exact h1
      -- `x1` starts with `a` followed by `c^{x1.length - 1}`, and `u = c^{u.length}`
      have hpos1 : 1 ≤ x1.length := List.length_pos_of_ne_nil hx1_ne
      have hx1_eq : x1 = [a] ++ wordPow [c] (x1.length - 1) := by
        have h1 := congrArg (List.take x1.length) hx1u_eq
        rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
        rw [h1]
        apply List.ext_getElem
        · simp [wordPow_singleton]; omega
        · intro i hi1 hi2
          have hi_lt : i < x1.length := by simp at hi1; omega
          rw [List.getElem_take]
          cases i with
          | zero => simp
          | succ i' =>
            rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
            simp [wordPow_singleton]
      have hu_eq : u = wordPow [c] u.length := by
        have h1 := congrArg (List.drop x1.length) hx1u_eq
        rw [List.drop_left] at h1
        rw [h1, wordPow_singleton]
        apply List.ext_getElem
        · simp only [List.length_drop, List.length_append, List.length_singleton,
            wordPow_singleton, List.length_replicate] at hlen12 ⊢
        · intro i hi1 hi2
          rw [List.getElem_drop, List.getElem_append_right (by simp; omega)]
          simp [wordPow_singleton]
      refine ⟨n + 1, ?_⟩
      rw [hx1_eq, hu_eq, hx3_eq]
      have hsum : x1.length - 1 + 1 + u.length = n + 1 := by
        simp only [List.length_append] at hlen12; omega
      have hcs : wordPow [c] (x1.length - 1) ++ [c] ++ wordPow [c] u.length =
          wordPow [c] (n + 1) := by
        rw [wordPow_singleton, wordPow_singleton, wordPow_singleton, ← List.replicate_one,
          ← List.replicate_add, ← List.replicate_add, hsum]
      rw [wordPow_succ [d]]
      calc [a] ++ wordPow [c] (x1.length - 1) ++ [c] ++ (wordPow [c] u.length ++ [b]) ++ [d] ++
            wordPow [d] n
          = [a] ++ (wordPow [c] (x1.length - 1) ++ [c] ++ wordPow [c] u.length) ++ [b] ++
              ([d] ++ wordPow [d] n) := by simp [List.append_assoc]
        _ = [a] ++ wordPow [c] (n + 1) ++ [b] ++ ([d] ++ wordPow [d] n) := by rw [hcs]
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
    | succ n ih =>
      have hEq : [a] ++ wordPow [c] (n + 1) ++ [b] ++ wordPow [d] (n + 1) =
          ([a] ++ wordPow [c] n) ++ [c] ++ [b] ++ [d] ++ wordPow [d] n := by
        rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
      rw [hEq]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨[a] ++ wordPow [c] n, [b], wordPow [d] n,
        by simp [List.append_assoc], p, by simp [G],
        ⟨[], nil_mem_alphabetStar U, b, Finset.mem_singleton_self b, rfl⟩,
        ([c], [d]), by simp [p], rfl⟩)

/-- **Sharp Repair of Lemma 4.1 (`l-ic-32`)**:
Under the full-alphabet restriction `U = G.alphabet` (`ICFull IsCombinationalOn`),
`langIC32 a b c d ∉ ICFull IsCombinationalOn`. -/
theorem lemma_ic_32_full_alphabet_repair {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    langIC32 a b c d ∉ ICFull IsCombinationalOn := by
  classical
  intro hFull
  rw [mem_icFull_iff] at hFull
  rcases hFull with ⟨G, hValid, hEq⟩
  rw [validGrammarFull_iff] at hValid
  let N : ℕ := grammarMaxSize G + 2
  let w : List α := [a] ++ wordPow [c] N ++ [b] ++ wordPow [d] N
  have hwG : w ∈ intLanguage G := by rw [hEq]; exact ⟨N, rfl⟩
  have hgt : ∀ ax ∈ G.axioms, ax.length < w.length := by
    intro ax hax
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 2 * N + 2 := by simp [w, wordPow_singleton]; omega
    omega
  obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hxL : x ∈ langIC32 a b c d := hEq ▸ hxG
  rcases hxL with ⟨m, hmEq⟩
  have hca_w : w.count a = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
  have hcb_w : w.count b = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
  have hca_x : x.count a = 1 := by
    rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
  have hcb_x : x.count b = 1 := by
    rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
  have hcc_w : w.count c = N := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
  have hcd_w : w.count d = N := by
    simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have hcc_x : x.count c = m := by
    rw [hmEq]; simp [wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
  have hcd_x : x.count d = m := by
    rw [hmEq]; simp [wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have hcnt_split : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := by
    intro z
    have h1 := congrArg (fun l ↦ l.count z) hwx
    have h2 := congrArg (fun l ↦ l.count z) hxEq
    simp only [List.count_append] at h1 h2
    omega
  have hmlt : m < N := by
    have hwl : w.length = 2 * N + 2 := by simp [w, wordPow_singleton]; omega
    have hxl : x.length = 2 * m + 2 := by rw [hmEq]; simp [wordPow_singleton]; omega
    omega
  have ha_ctx1 : a ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split a; omega)
  have hc_pos : 1 ≤ ctx.1.count c + ctx.2.count c := by have := hcnt_split c; omega
  have hd_pos : 1 ≤ ctx.1.count d + ctx.2.count d := by have := hcnt_split d; omega
  -- In `w`, every `c` precedes every `d`, so `c ∈ ctx.1` and `d ∈ ctx.2`, hence `ctx.1 ≠ []`!
  have hno_dc : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      w[i] = d → w[j] = c → j < i := by
    intro i j hi hj hdi hcj
    have hjlt : j < 1 + N := by
      by_contra hge
      have hge' : 1 + N ≤ j := Nat.le_of_not_lt hge
      by_cases hjb : j = 1 + N
      · subst hjb
        have : w[1 + N]'hj = b := by
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
          simp
        exact hbc (this.symm.trans hcj)
      · have : w[j]'hj = d := by
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        exact hcd.symm (this.symm.trans hcj)
    have higt : 1 + N < i := by
      by_contra hle
      have hle' : i ≤ 1 + N := Nat.le_of_not_lt hle
      by_cases hi0 : i = 0
      · subst hi0
        have hw0 : w[0]'hi = a := rfl
        exact had (hw0.symm.trans hdi)
      · by_cases hib : i = 1 + N
        · subst hib
          have : w[1 + N]'hi = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
            simp
          exact hbd (this.symm.trans hdi)
        · have : w[i]'hi = c := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          exact hcd (this.symm.trans hdi)
    omega
  have hc_in_ctx1 : c ∈ ctx.1 := by
    by_contra hc1
    have hc2 : c ∈ ctx.2 := List.count_pos_iff.mp (by
      have := List.count_eq_zero.mpr hc1; omega)
    have hd_ctx1_or_2 : d ∈ ctx.1 ∨ d ∈ ctx.2 := by
      by_cases h : d ∈ ctx.1
      · exact Or.inl h
      · exact Or.inr (List.count_pos_iff.mp (by have := List.count_eq_zero.mpr h; omega))
    -- Wait: if `c ∈ ctx.2`, then `d ∉ ctx.1` (by order). What if `d ∈ ctx.2` too?
    -- Then `ctx.2` contains both `c` and `d`, hence contains `b` between them — impossible since `b
    -- ∉ ctx.2`!
    rcases hd_ctx1_or_2 with hd1 | hd2
    · obtain ⟨i, j, hi, hj, hij, hdi, hcj⟩ := mem_append_order_lt
        (show w = (x1 ++ ctx.1) ++ (x2 ++ ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
        (List.mem_append_right x1 hd1)
        (List.mem_append_left x3 (List.mem_append_right x2 hc2))
      have := hno_dc i j hi hj hdi hcj; omega
    · have hb_not_ctx2 : b ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split b; omega)
      obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc2
      obtain ⟨id', hid, hidEq⟩ := List.mem_iff_getElem.mp hd2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hwx_ctx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by
        simpa [List.append_assoc] using hwx
      have hwc : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
        have hget := congrArg (fun l ↦ l[off + ic]?) hwx_ctx2
        rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hic, List.getElem?_eq_getElem hic, Option.some.injEq] at hget
        exact hget.trans hicEq
      have hwd : w[off + id']'(by rw [hwx]; simp only [off, List.length_append]; omega) = d := by
        have hget := congrArg (fun l ↦ l[off + id']?) hwx_ctx2
        rw [List.getElem?_eq_getElem (by rw [hwx]; simp only [off, List.length_append]; omega),
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hid, List.getElem?_eq_getElem hid, Option.some.injEq] at hget
        exact hget.trans hidEq
      have hclt : off + ic < 1 + N := by
        by_contra hge
        have hge' : 1 + N ≤ off + ic := Nat.le_of_not_lt hge
        by_cases hjb : off + ic = 1 + N
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [hjb]
          exact hbc (this.symm.trans hwc)
        · have : w[off + ic]'(by rw [hwx]; simp only [off, List.length_append]; omega) = d := by
            simp only [w, wordPow_singleton]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          exact hcd.symm (this.symm.trans hwc)
      have hdgt : 1 + N < off + id' := by
        by_contra hle
        have hle' : off + id' ≤ 1 + N := Nat.le_of_not_lt hle
        by_cases hi0 : off + id' = 0
        · have : w[off + id']'(by rw [hwx]; simp only [off, List.length_append]; omega) = a := by
            simp [w, hi0]
          exact had (this.symm.trans hwd)
        · by_cases hib : off + id' = 1 + N
          · have : w[off + id']'(by rw [hwx]; simp only [off, List.length_append]; omega) = b := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp [hib]
            exact hbd (this.symm.trans hwd)
          · have : w[off + id']'(by rw [hwx]; simp only [off, List.length_append]; omega) = c := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            exact hcd (this.symm.trans hwd)
      have hib_lt : 1 + N - off < ctx.2.length := by omega
      have hwb : w[1 + N]'(by simp [w, wordPow_singleton]; omega) = b := by
        simp only [w, wordPow_singleton]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp
      have hgetb := congrArg (fun l ↦ l[1 + N]?) hwx
      rw [List.getElem?_eq_getElem (by simp [w, wordPow_singleton]; omega), hwb,
        List.append_assoc _ ctx.2 x3, List.getElem?_append_right (by omega : off ≤ 1 + N),
        List.getElem?_append_left hib_lt, List.getElem?_eq_getElem hib_lt,
          Option.some.injEq] at hgetb
      exact hb_not_ctx2 (hgetb ▸ List.getElem_mem hib_lt)
  -- Now use full-alphabet combinationality: `x2 ∈ G.alphabet^* X ⇒ x1 ++ x2 ∈ G.alphabet^* X`!
  have hpComb := (hValid.2 p hp).1
  rcases isCombinationalOn_iff.mp hpComb with ⟨X, _, hSEq⟩
  rw [hSEq] at hx2S
  rcases hx2S with ⟨u, huU, z, hzX, hx2Eq⟩
  have hx1U : x1 ∈ alphabetStar G.alphabet := by
    have hxU : x ∈ alphabetStar G.alphabet := by
      revert hxG
      apply intLanguage_induction hValid.1
      intro z y _ hzU hst
      rw [intStep_iff] at hst
      rcases hst with ⟨z1, z2, z3, hzEq, q, hq, _, c', hc', rfl⟩
      rw [hzEq] at hzU
      have h12 := append_mem_alphabetStar.mp hzU
      have h1 := append_mem_alphabetStar.mp h12.1
      have hcU := (hValid.2 q hq).2 c' hc'
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨h1.1, hcU.1⟩, h1.2⟩, hcU.2⟩,
        h12.2⟩
    rw [hxEq] at hxU
    exact (append_mem_alphabetStar.mp (append_mem_alphabetStar.mp hxU).1).1
  have hx12S : x1 ++ x2 ∈ p.selection := by
    rw [hSEq]
    exact ⟨x1 ++ u, append_mem_alphabetStar.mpr ⟨hx1U, huU⟩, z, hzX, by
      rw [hx2Eq, List.append_assoc]⟩
  have hbadG : [] ++ ctx.1 ++ (x1 ++ x2) ++ ctx.2 ++ x3 ∈ intLanguage G :=
    intStep_mem_intLanguage hxG (intStep_iff.mpr ⟨[], x1 ++ x2, x3,
      by simpa [List.append_assoc] using hxEq, p, hp, hx12S, ctx, hctx, rfl⟩)
  have hbadL : ctx.1 ++ (x1 ++ x2) ++ ctx.2 ++ x3 ∈ langIC32 a b c d := by
    rw [← hEq]
    simpa [List.append_assoc] using hbadG
  rcases hbadL with ⟨r, hrEq⟩
  cases hct : ctx.1 with
  | nil => simp [hct] at hc_in_ctx1
  | cons e es =>
    have h0 := congrArg List.head? hrEq
    rw [hct] at h0
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
    exact ha_ctx1 (by rw [hct, h0]; simp)


end Papers.arxiv_2208_14725
