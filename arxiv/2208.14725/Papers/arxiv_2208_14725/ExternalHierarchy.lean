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
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.ExternalInclusions
import Papers.arxiv_2208_14725.ExternalWitnesses
import Papers.arxiv_2208_14725.OrderedAutomata
import Papers.arxiv_2208_14725.SubregularHierarchy
import Papers.arxiv_2208_14725.SubregularInclusions
import Papers.arxiv_2208_14725.SubregularWitnesses

/-!
# External Contextual Grammars: Complete Hierarchy (Section 3, Theorem `th-ec-struct-hier`)

This module completes Section 3 of Dassow and Truthe (`arXiv:2208.14725`, `main.tex:697-760`):

- `ec_suf_not_nc_not_circ`: `{a^m b a^n} ∪ {c b a^{2n} c} ∈ EC SUF \ (EC NC ∪ EC CIRC)`.
- `ec_comm_not_ps`: `{a^n} ∪ {c a^{2n} c} ∈ EC COMM \ EC PS`.
- `ec_circ_not_comm`: `{a^n b b | n ≥ 2} ∪ {a^n b a b | n ≥ 1} ∪ {c a^n b b c | n ≥ 2}
  ∈ EC CIRC \ EC COMM`.
- `theorem_ec_hierarchy` (`th-ec-struct-hier`, `main.tex:752-760`, Figure 2): complete hierarchy
  of external contextual grammar families over all 15 subregular selection classes, proving
  every solid proper inclusion, `EC REG = EC UF`, the dashed inclusion `EC ORD ⊆ EC NC`, every
  pairwise incomparability, and the exceptional non-inclusions `EC ORD ⊈ EC SLTAll` and
  `EC ORD ⊈ EC (SLT k)` for `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## `{a^m b a^n} ∪ {c b a^{2n} c} ∈ EC SUF \ (EC NC ∪ EC CIRC)` -/

/-- Helper: a single symmetric letter context `[([c], [c])]` lies in `V* × V*` when `c ∈ V`. -/
private theorem singleton_symm_ctx_mem_alphabetStar {V : Finset α} {c : α} (hcV : c ∈ V) :
    ∀ ctx ∈ ([([c], [c])] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := by
  intro ctx hctx
  simp only [List.mem_singleton] at hctx
  subst hctx
  exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; exact hx ▸ hcV),
    mem_alphabetStar.mpr (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩

/-- Helper: if `w = ctx.1 ++ x ++ ctx.2` with `x.length < w.length`, `w` starts and ends with `c`,
and both `w` and `x` contain exactly two `c`'s, we obtain a contradiction. -/
private theorem false_of_count_boundary_eq [DecidableEq α] {c : α} {w x : List α}
    {ctx : List α × List α} (hwx : w = ctx.1 ++ x ++ ctx.2) (hlt : x.length < w.length)
    (hhead : w.head? = some c) (hlast : w.getLast? = some c)
    (hcw : w.count c = 2) (hcx : x.count c = 2) : False := by
  have hcnt := congrArg (fun l ↦ l.count c) hwx
  rw [hcw, List.count_append, List.count_append, hcx] at hcnt
  have hc1 : ctx.1.count c = 0 := by omega
  have hc2 : ctx.2.count c = 0 := by omega
  have h1 : ctx.1 = [] := by
    by_contra hne
    have h0 := congrArg List.head? hwx
    cases hct : ctx.1 with
    | nil => exact hne hct
    | cons d ds =>
      rw [hct, hhead] at h0
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
      exact (List.count_pos_iff.mpr (by rw [hct, h0]; simp)).ne' hc1
  have h2 : ctx.2 = [] := by
    by_contra hne
    have hgl := congrArg List.getLast? hwx
    cases hct : ctx.2 using List.reverseRecOn with
    | nil => exact hne hct
    | append_singleton ds d =>
      rw [hct, hlast, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact (List.count_pos_iff.mpr (by rw [hct, ← hgl]; simp)).ne' hc2
  rw [h1, h2, List.nil_append, List.append_nil] at hwx
  exact hlt.ne (congrArg List.length hwx.symm)

theorem ec_suf_not_nc_not_circ {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Language α, L ∈ EC SUF ∧ L ∉ EC NC ∧ L ∉ EC CIRC := by
  classical
  let L : Language α :=
    {w : List α | (∃ m n : ℕ, w = wordPow [a] m ++ [b] ++ wordPow [a] n) ∨
                  (∃ n : ℕ, w = [c, b] ++ wordPow [a] (2 * n) ++ [c])}
  let V : Finset α := {a, b, c}
  let U : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  let p1 : SelectionPair α := ⟨alphabetStar U, [([a], []), ([], [a])]⟩
  let p2 : SelectionPair α := ⟨langSufNotNC a b, [([c], [c])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[b]]⟩
  have hL_mem_suf : L ∈ EC SUF := by
    have hValid : ValidGrammar SUF G := by
      rw [validGrammar_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [G, List.mem_singleton] at hw; subst hw
        exact mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbV)
      · intro p hp
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              have hxU := mem_alphabetStar.mp hw x hx
              rcases Finset.mem_insert.mp hxU with h | h
              · exact h ▸ haV
              · exact (Finset.mem_singleton.mp h) ▸ hbV)),
            mon_subset_suf (mem_mon_iff.mpr ⟨U, isMonoidalOn_iff.mpr ⟨⟨a, haU⟩, rfl⟩⟩),
            fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hctx
          rcases hctx with rfl | rfl
          · exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ haV), nil_mem_alphabetStar V⟩
          · exact ⟨nil_mem_alphabetStar V, mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ haV)⟩
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              rcases mem_langSufNotNC_iff.mp hw with ⟨n, rfl⟩ | hwa
              · simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hx
                rcases hx with h | ⟨_, h⟩
                · exact h ▸ hbV
                · exact h ▸ haV
              · exact (Finset.mem_singleton.mp (mem_alphabetStar.mp hwa x hx)) ▸ haV)),
            langSufNotNC_mem_suf a b, singleton_symm_ctx_mem_alphabetStar hcV⟩
    refine mem_ec_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply extLanguage_induction
      · intro x hx
        simp only [G, List.mem_singleton] at hx; subst hx
        exact Or.inl ⟨0, 0, by simp [wordPow_zero]⟩
      · intro x y _ hxL hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hctx
          rcases hxL with ⟨m, n, rfl⟩ | ⟨n, rfl⟩
          · rcases hctx with rfl | rfl
            · exact Or.inl ⟨m + 1, n, by rw [wordPow_succ]; simp [List.append_assoc]⟩
            · exact Or.inl ⟨m, n + 1, by rw [wordPow_succ_right]; simp [List.append_assoc]⟩
          · exfalso
            have hcU := mem_alphabetStar.mp hxS c (by simp)
            rcases Finset.mem_insert.mp hcU with h | h
            · exact hac h.symm
            · exact hbc (Finset.mem_singleton.mp h).symm
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨m, n, rfl⟩ | ⟨n, rfl⟩
          · rcases mem_langSufNotNC_iff.mp hxS with ⟨k, hEq⟩ | hwa
            · cases m with
              | zero =>
                simp only [wordPow_zero, List.nil_append, List.singleton_append,
                  List.cons.injEq, true_and] at hEq
                have hlen := congrArg List.length hEq
                simp only [wordPow_singleton, List.length_replicate] at hlen
                subst hlen
                exact Or.inr ⟨k, by simp [wordPow_zero]⟩
              | succ m' =>
                rw [wordPow_succ] at hEq
                have h0 := congrArg List.head? hEq
                simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
                exact False.elim (hab h0)
            · exfalso
              have hb := Finset.mem_singleton.mp (mem_alphabetStar.mp hwa b (by simp))
              exact hab hb.symm
          · exfalso
            rcases mem_langSufNotNC_iff.mp hxS with ⟨k, hEq⟩ | hwa
            · have h0 := congrArg List.head? hEq
              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
              exact hbc h0.symm
            · have hc := Finset.mem_singleton.mp (mem_alphabetStar.mp hwa c (by simp))
              exact hac hc.symm
    · have hmid : ∀ m n : ℕ, wordPow [a] m ++ [b] ++ wordPow [a] n ∈ extLanguage G := by
        intro m n
        induction m with
        | zero =>
          induction n with
          | zero => exact axiom_mem_extLanguage (by simp [G, wordPow_zero])
          | succ n ihn =>
            have hEq : wordPow [a] 0 ++ [b] ++ wordPow [a] (n + 1) =
                [] ++ (wordPow [a] 0 ++ [b] ++ wordPow [a] n) ++ [a] := by
              rw [wordPow_succ_right]; simp
            rw [hEq]
            exact extStep_mem_extLanguage ihn (extStep_iff.mpr ⟨p1, by simp [G],
              append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar haU 0, mem_alphabetStar.mpr (fun x hx ↦ by
                  simp only [List.mem_singleton] at hx; exact hx ▸ hbU)⟩,
                wordPow_singleton_mem_alphabetStar haU n⟩, ([], [a]), by simp [p1], rfl⟩)
        | succ m ihm =>
          have hEq : wordPow [a] (m + 1) ++ [b] ++ wordPow [a] n =
              [a] ++ (wordPow [a] m ++ [b] ++ wordPow [a] n) ++ [] := by
            rw [wordPow_succ]; simp [List.append_assoc]
          rw [hEq]
          exact extStep_mem_extLanguage ihm (extStep_iff.mpr ⟨p1, by simp [G],
            append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
              ⟨wordPow_singleton_mem_alphabetStar haU m, mem_alphabetStar.mpr (fun x hx ↦ by
                simp only [List.mem_singleton] at hx; exact hx ▸ hbU)⟩,
              wordPow_singleton_mem_alphabetStar haU n⟩, ([a], []), by simp [p1], rfl⟩)
      rintro (⟨m, n, rfl⟩ | ⟨n, rfl⟩)
      · exact hmid m n
      · have hEq : [c, b] ++ wordPow [a] (2 * n) ++ [c] =
            [c] ++ (wordPow [a] 0 ++ [b] ++ wordPow [a] (2 * n)) ++ [c] := by
          simp [wordPow_zero]
        rw [hEq]
        refine extStep_mem_extLanguage (hmid 0 (2 * n)) (extStep_iff.mpr ⟨p2, by simp [G], ?_,
          ([c], [c]), by simp [p2], rfl⟩)
        exact mem_langSufNotNC_iff.mpr (Or.inl ⟨n, by simp [wordPow_zero]⟩)
  -- Shared structural decomposition of the last strict external step to `c b a^{2M} c`
  have hLastStep : ∀ (G' : ContextualGrammar α), extLanguage G' = L → ∀ (M : ℕ),
      grammarMaxSize G' + 2 ≤ M →
      ∃ p ∈ G'.rules, ∃ ctx ∈ p.contexts, ∃ n q : ℕ,
        ctx.1 = [c] ∧ ctx.2 = wordPow [a] q ++ [c] ∧ n + q = 2 * M ∧
        M ≤ n ∧ [b] ++ wordPow [a] n ∈ p.selection := by
    intro G' hEq M hM
    let w : List α := [c, b] ++ wordPow [a] (2 * M) ++ [c]
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inr ⟨M, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hxL : x ∈ L := hEq ▸ hxG
    have hcw : w.count c = 2 := by
      simp [w, wordPow_singleton, List.count_replicate, hac, hbc]
    have hbw : w.count b = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm]
    rcases hxL with ⟨m, n, rfl⟩ | ⟨n, rfl⟩
    · have hcx : (wordPow [a] m ++ [b] ++ wordPow [a] n).count c = 0 := by
        simp [wordPow_singleton, List.count_replicate, hac, hbc]
      have hbx : (wordPow [a] m ++ [b] ++ wordPow [a] n).count b = 1 := by
        simp [wordPow_singleton, List.count_replicate, hab]
      have hb_not_ctx1 : b ∉ ctx.1 := by
        intro hb1
        have hcnt := congrArg (fun l ↦ l.count b) hwx
        rw [hbw, List.count_append, List.count_append, hbx] at hcnt
        have := List.count_pos_iff.mpr hb1
        omega
      have hc_not_x : c ∉ wordPow [a] m ++ [b] ++ wordPow [a] n :=
        List.count_eq_zero.mp hcx
      have hctx1_ne : ctx.1 ≠ [] := by
        intro hnil
        have h0 := congrArg List.head? hwx
        rw [hnil, List.nil_append] at h0
        cases hx : wordPow [a] m ++ [b] ++ wordPow [a] n with
        | nil => simp [wordPow_singleton] at hx
        | cons d ds =>
          rw [hx] at h0
          simp only [w, List.cons_append, List.head?_cons, Option.some.injEq] at h0
          exact hc_not_x (by rw [hx, ← h0]; simp)
      have hctx1_len : ctx.1.length = 1 := by
        have hpos : 1 ≤ ctx.1.length := List.length_pos_of_ne_nil hctx1_ne
        by_contra hne1
        have hge2 : 2 ≤ ctx.1.length := by omega
        have hget := congrArg (fun l ↦ l[1]?) hwx
        rw [List.append_assoc, List.getElem?_append_left (by omega : 1 < ctx.1.length),
          List.getElem?_eq_getElem (by omega : 1 < ctx.1.length)] at hget
        simp only [w, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        exact hb_not_ctx1 (hget ▸ List.getElem_mem (by omega : 1 < ctx.1.length))
      have hctx1_eq : ctx.1 = [c] := by
        cases h1 : ctx.1 with
        | nil => simp [h1] at hctx1_len
        | cons d ds =>
          cases ds with
          | cons _ _ => simp [h1] at hctx1_len
          | nil =>
            have h0 := congrArg List.head? hwx
            simp only [h1, w, List.cons_append, List.head?_cons, Option.some.injEq] at h0
            rw [h0]
      have hm0 : m = 0 := by
        cases m with
        | zero => rfl
        | succ m' =>
          have h1 := congrArg (fun l ↦ l[1]?) hwx
          rw [hctx1_eq, wordPow_succ] at h1
          simp only [w, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at h1
          exact False.elim (hab h1.symm)
      subst hm0
      simp only [wordPow_zero, List.nil_append] at hwx hxS
      have hctx2_ne : ctx.2 ≠ [] := by
        intro hnil
        have hlast := congrArg List.getLast? hwx
        have hLw : w.getLast? = some c := by
          simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton]
        rw [hLw, hnil, List.append_nil] at hlast
        have hlastx : ([c] ++ ([b] ++ wordPow [a] n)).getLast? ≠ some c := by
          cases n with
          | zero => simp [wordPow_zero, hbc]
          | succ n' =>
            rw [wordPow_succ_right, ← List.append_assoc, ← List.append_assoc]
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, ne_eq, Option.some.injEq]
            exact hac
        exact hlastx (hctx1_eq ▸ hlast.symm)
      have hqEq : ctx.2 = wordPow [a] (ctx.2.length - 1) ++ [c] := by
        have hlen_w : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]
        have hlenEq := congrArg List.length hwx
        rw [hlen_w, hctx1_eq] at hlenEq
        simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
          List.length_replicate] at hlenEq
        have hpos2 : 1 ≤ ctx.2.length := List.length_pos_of_ne_nil hctx2_ne
        rw [wordPow_singleton]
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          have hget := congrArg (fun l ↦ l[1 + (1 + n) + i]?) hwx
          have hidx_eq : ([c] ++ ([b] ++ wordPow [a] n)).length = 1 + (1 + n) := by
            simp [wordPow_singleton]; omega
          have hlt_w : 1 + (1 + n) + i < w.length := by rw [hlen_w]; omega
          rw [hctx1_eq, List.getElem?_eq_getElem hlt_w,
            List.getElem?_append_right (by rw [hidx_eq]; exact Nat.le_add_right _ _),
            hidx_eq, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi1,
            Option.some.injEq] at hget
          by_cases hilast : i < ctx.2.length - 1
          · have hwi : w[1 + (1 + n) + i]'hlt_w = a := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            rw [← hget, hwi, List.getElem_append_left (by simp; omega),
              List.getElem_replicate]
          · have hi_eq : i = ctx.2.length - 1 := by omega
            have hwi : w[1 + (1 + n) + i]'hlt_w = c := by
              simp only [w, wordPow_singleton]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [← hget, hwi, List.getElem_append_right (by simp; omega)]
            simp
      have hlen_w : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]
      have hlenEq := congrArg List.length hwx
      rw [hlen_w, hctx1_eq] at hlenEq
      simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
        List.length_replicate] at hlenEq
      have hpos2 : 1 ≤ ctx.2.length := List.length_pos_of_ne_nil hctx2_ne
      exact ⟨p, hp, ctx, hctx, n, ctx.2.length - 1, hctx1_eq, hqEq, by omega, by omega, hxS⟩
    · exfalso
      exact false_of_count_boundary_eq hwx hlt (by simp [w])
        (by simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]) hcw
        (by simp [wordPow_singleton, List.count_replicate, hac, hbc])
  refine ⟨L, hL_mem_suf, ?_, ?_⟩
  · -- `L ∉ EC NC`
    intro hNC
    rw [mem_ec_iff] at hNC
    rcases hNC with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G'.rules → 1 ≤ k ∧
          ∀ u v z : List α, u ++ wordPow v k ++ z ∈ p.selection ↔
            u ++ wordPow v (k + 1) ++ z ∈ p.selection := by
      intro p
      by_cases hp : p ∈ G'.rules
      · have hpNC := (hValid.2 p hp).2.1
        rw [mem_nc_iff] at hpNC
        rcases hpNC with ⟨_, hOn⟩
        rcases isNonCountingOn_iff.mp hOn with ⟨_, k, hk, hnc⟩
        exact ⟨k, fun _ ↦ ⟨hk, hnc⟩⟩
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
    let M : ℕ := grammarMaxSize G' + K + 2
    obtain ⟨p, hp, ctx, hctx, n, q, hctx1, hctx2, hnq, hMn, hxS⟩ :=
      hLastStep G' hEq M (by omega)
    obtain ⟨hk, hnc⟩ := hkFn p hp
    have hkle : kFn p ≤ K := hleK p hp
    have hkn : kFn p ≤ n := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : [b] ++ wordPow [a] (kFn p + d) =
        [b] ++ wordPow [a] (kFn p) ++ wordPow [a] d := by
      simp [wordPow_add]
    have h2 : [b] ++ wordPow [a] (kFn p + d + 1) =
        [b] ++ wordPow [a] (kFn p + 1) ++ wordPow [a] d := by
      rw [show kFn p + d + 1 = (kFn p + 1) + d by omega, wordPow_add, List.append_assoc]
    have hx'S : [b] ++ wordPow [a] (kFn p + d + 1) ∈ p.selection := by
      rw [h2]; exact (hnc [b] [a] (wordPow [a] d)).mp (h1 ▸ hxS)
    have hx'G : [b] ++ wordPow [a] (kFn p + d + 1) ∈ extLanguage G' := by
      rw [hEq]; exact Or.inl ⟨0, kFn p + d + 1, by simp [wordPow_zero]⟩
    have hbadL : ctx.1 ++ ([b] ++ wordPow [a] (kFn p + d + 1)) ++ ctx.2 ∈ L := by
      rw [← hEq]
      exact extStep_mem_extLanguage hx'G (extStep_iff.mpr ⟨p, hp, hx'S, ctx, hctx, rfl⟩)
    rw [hctx1, hctx2] at hbadL
    rcases hbadL with ⟨m', n', hbadEq⟩ | ⟨r, hbadEq⟩
    · have hcIn : c ∈ wordPow [a] m' ++ [b] ++ wordPow [a] n' := by rw [← hbadEq]; simp
      simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hcIn
      rcases hcIn with (⟨_, h⟩ | h) | ⟨_, h⟩
      · exact hac h.symm
      · exact hbc h.symm
      · exact hac h.symm
    · have hlen := congrArg List.length hbadEq
      simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
        List.length_replicate] at hlen
      omega
  · -- `L ∉ EC CIRC`
    intro hCirc
    rw [mem_ec_iff] at hCirc
    rcases hCirc with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let M : ℕ := grammarMaxSize G' + 2
    obtain ⟨p, hp, ctx, hctx, n, q, hctx1, hctx2, _, hMn, hxS⟩ :=
      hLastStep G' hEq M (le_refl _)
    have hpCirc := (hValid.2 p hp).2.1
    rw [mem_circ_iff] at hpCirc
    rcases hpCirc with ⟨_, hOn⟩
    have hrot := (isCircularOn_iff.mp hOn).2
    have hn1 : 1 ≤ n := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn1
    have hsplit : ([b] ++ wordPow [a] n') ++ [a] = [b] ++ wordPow [a] (1 + n') := by
      rw [Nat.add_comm 1 n', wordPow_succ_right, List.append_assoc]
    have hx'S : [a] ++ ([b] ++ wordPow [a] n') ∈ p.selection :=
      hrot ([b] ++ wordPow [a] n') [a] (hsplit.symm ▸ hxS)
    have hx'G : [a] ++ ([b] ++ wordPow [a] n') ∈ extLanguage G' := by
      rw [hEq]; exact Or.inl ⟨1, n', by simp⟩
    have hbadL : ctx.1 ++ ([a] ++ ([b] ++ wordPow [a] n')) ++ ctx.2 ∈ L := by
      rw [← hEq]
      exact extStep_mem_extLanguage hx'G (extStep_iff.mpr ⟨p, hp, hx'S, ctx, hctx, rfl⟩)
    rw [hctx1, hctx2] at hbadL
    rcases hbadL with ⟨m', r', hbadEq⟩ | ⟨r, hbadEq⟩
    · have hcIn : c ∈ wordPow [a] m' ++ [b] ++ wordPow [a] r' := by rw [← hbadEq]; simp
      simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hcIn
      rcases hcIn with (⟨_, h⟩ | h) | ⟨_, h⟩
      · exact hac h.symm
      · exact hbc h.symm
      · exact hac h.symm
    · have h1 := congrArg (fun l ↦ l[1]?) hbadEq
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at h1
      exact hab h1

/-! ## `{a^n} ∪ {c a^{2n} c} ∈ EC COMM \ EC PS` -/

theorem ec_comm_not_ps {a c : α} (hac : a ≠ c) :
    ∃ L : Language α, L ∈ EC COMM ∧ L ∉ EC PS := by
  classical
  let L : Language α :=
    {w : List α | (∃ n : ℕ, w = wordPow [a] n) ∨
                  (∃ n : ℕ, w = [c] ++ wordPow [a] (2 * n) ++ [c])}
  let V : Finset α := {a, c}
  have haV : a ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  let p1 : SelectionPair α := ⟨alphabetStar ({a} : Finset α), [([a], [])]⟩
  let p2 : SelectionPair α := ⟨langEvenA a, [([c], [c])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[]]⟩
  refine ⟨L, ?_, ?_⟩
  · have hValid : ValidGrammar COMM G := by
      rw [validGrammar_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [G, List.mem_singleton] at hw; subst hw
        exact nil_mem_alphabetStar V
      · intro p hp
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              exact (Finset.mem_singleton.mp (mem_alphabetStar.mp hw x hx)) ▸ haV)),
            mon_subset_comm (mem_mon_iff.mpr
              ⟨{a}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty a, rfl⟩⟩), fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ haV), nil_mem_alphabetStar V⟩
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
              rcases mem_langEvenA_iff.mp hw with ⟨n, rfl⟩
              exact wordPow_singleton_mem_alphabetStar haV (2 * n)),
            langEvenA_mem_comm a, singleton_symm_ctx_mem_alphabetStar hcV⟩
    refine mem_ec_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply extLanguage_induction
      · intro x hx
        simp only [G, List.mem_singleton] at hx; subst hx
        exact Or.inl ⟨0, by simp [wordPow_zero]⟩
      · intro x y _ hxL hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · exact Or.inl ⟨n + 1, by rw [wordPow_succ]; simp⟩
          · exfalso
            exact hac (Finset.mem_singleton.mp (mem_alphabetStar.mp hxS c (by simp))).symm
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          rcases mem_langEvenA_iff.mp hxS with ⟨k, rfl⟩
          exact Or.inr ⟨k, rfl⟩
    · have haPow : ∀ n : ℕ, wordPow [a] n ∈ extLanguage G := by
        intro n
        induction n with
        | zero => exact axiom_mem_extLanguage (by simp [G, wordPow_zero])
        | succ n ih =>
          rw [wordPow_succ]
          exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G],
            wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) n,
            ([a], []), by simp [p1], by simp⟩)
      rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact haPow n
      · exact extStep_mem_extLanguage (haPow (2 * n)) (extStep_iff.mpr ⟨p2, by simp [G],
          mem_langEvenA_iff.mpr ⟨n, rfl⟩, ([c], [c]), by simp [p2], rfl⟩)
  · intro hPS
    rw [mem_ec_iff] at hPS
    rcases hPS with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G'.rules → 1 ≤ k ∧
          ∀ z : List α, (∀ m ≥ k, wordPow z m ∉ p.selection) ∨
            (∀ m ≥ k, wordPow z m ∈ p.selection) := by
      intro p
      by_cases hp : p ∈ G'.rules
      · have hpPS := (hValid.2 p hp).2.1
        rw [mem_ps_iff] at hpPS
        rcases hpPS with ⟨_, hOn⟩
        rcases isPowerSeparatingOn_iff.mp hOn with ⟨_, k, hk, hps⟩
        exact ⟨k, fun _ ↦ ⟨hk, hps⟩⟩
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
    let M : ℕ := grammarMaxSize G' + K + 2
    let w : List α := [c] ++ wordPow [a] (2 * M) ++ [c]
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inr ⟨M, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + 2 := by simp [w, wordPow_singleton]
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hxL : x ∈ L := hEq ▸ hxG
    have hcw : w.count c = 2 := by simp [w, wordPow_singleton, List.count_replicate, hac]
    rcases hxL with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hn_ge : kFn p ≤ n := by
        have hlen := congrArg List.length hwx
        have hwl : w.length = 2 * M + 2 := by simp [w, wordPow_singleton]
        have hkle : kFn p ≤ K := hleK p hp
        simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlen
        omega
      obtain ⟨_, hps⟩ := hkFn p hp
      have hsuccS : wordPow [a] (n + 1) ∈ p.selection := by
        rcases hps [a] with hdisj | hsub
        · exact False.elim (hdisj n hn_ge hxS)
        · exact hsub (n + 1) (by omega)
      have hsuccG : wordPow [a] (n + 1) ∈ extLanguage G' := by
        rw [hEq]; exact Or.inl ⟨n + 1, rfl⟩
      have hbadL : ctx.1 ++ wordPow [a] (n + 1) ++ ctx.2 ∈ L := by
        rw [← hEq]
        exact extStep_mem_extLanguage hsuccG (extStep_iff.mpr ⟨p, hp, hsuccS, ctx, hctx, rfl⟩)
      have hcx : (wordPow [a] n).count c = 0 := by
        simp [wordPow_singleton, List.count_replicate, hac]
      have hcntc := congrArg (fun l ↦ l.count c) hwx
      rw [hcw, List.count_append, List.count_append, hcx] at hcntc
      have hcbad : (ctx.1 ++ wordPow [a] (n + 1) ++ ctx.2).count c = 2 := by
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_iff_eq,
          hac, ↓reduceIte]
        omega
      have hlenbad : (ctx.1 ++ wordPow [a] (n + 1) ++ ctx.2).length = 2 * M + 3 := by
        have hlen := congrArg List.length hwx
        have hwl : w.length = 2 * M + 2 := by simp [w, wordPow_singleton]
        simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlen ⊢
        omega
      rcases hbadL with ⟨r, hbadEq⟩ | ⟨r, hbadEq⟩
      · rw [hbadEq] at hcbad
        simp [wordPow_singleton, List.count_replicate, hac] at hcbad
      · rw [hbadEq] at hlenbad
        simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
          List.length_replicate] at hlenbad
        omega
    · exact false_of_count_boundary_eq hwx hlt (by simp [w])
        (by simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]) hcw
        (by simp [wordPow_singleton, List.count_replicate, hac])

/-! ## `{a^n b b | n ≥ 2} ∪ {a^n b a b | n ≥ 1} ∪ {c a^n b b c | n ≥ 2} ∈ EC CIRC \ EC COMM` -/

private theorem langAdjTwoB_mem_circ (a b : α) :
    ({w : List α |
        (∃ p q : ℕ, 2 ≤ p + q ∧ w = wordPow [a] p ++ [b, b] ++ wordPow [a] q) ∨
        (∃ n : ℕ, 2 ≤ n ∧ w = [b] ++ wordPow [a] n ++ [b])} : Language α) ∈ CIRC := by
  classical
  let S : Language α :=
    {w : List α |
      (∃ p q : ℕ, 2 ≤ p + q ∧ w = wordPow [a] p ++ [b, b] ++ wordPow [a] q) ∨
      (∃ n : ℕ, 2 ≤ n ∧ w = [b] ++ wordPow [a] n ++ [b])}
  let U : Finset α := {a, b}
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U S := by
    apply overAlphabet_iff.mpr
    rintro w (⟨p, q, _, rfl⟩ | ⟨n, _, rfl⟩)
    · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨wordPow_singleton_mem_alphabetStar haU p, mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> exact h ▸ hbU)⟩,
        wordPow_singleton_mem_alphabetStar haU q⟩
    · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbU),
          wordPow_singleton_mem_alphabetStar haU n⟩,
        mem_alphabetStar.mpr (fun x hx ↦ by
          simp only [List.mem_singleton] at hx; exact hx ▸ hbU)⟩
  have hstarA : alphabetStar ({a} : Finset α) = {u : List α | ∃ k : ℕ, u = wordPow [a] k} := by
    ext u
    constructor
    · intro hu
      refine ⟨u.length, ?_⟩
      rw [wordPow_singleton]
      apply List.ext_getElem (by simp)
      intro i hi _
      have := Finset.mem_singleton.mp (mem_alphabetStar.mp hu u[i] (List.getElem_mem hi))
      simp [this]
    · rintro ⟨k, rfl⟩
      exact wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) k
  have hEqReg : S =
      (({[a, a]} : Language α) * alphabetStar ({a} : Finset α) * ({[b, b]} : Language α) *
          alphabetStar ({a} : Finset α)) +
      (({[a, b, b, a]} : Language α) * alphabetStar ({a} : Finset α)) +
      (({[b, b, a, a]} : Language α) * alphabetStar ({a} : Finset α)) +
      (({[b, a, a]} : Language α) * alphabetStar ({a} : Finset α) * ({[b]} : Language α)) := by
    ext w
    simp only [Language.mem_add, Language.mem_mul, hstarA]
    constructor
    · rintro (⟨p, q, hpq, rfl⟩ | ⟨n, hn, rfl⟩)
      · by_cases hp2 : 2 ≤ p
        · left; left; left
          obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp2
          refine ⟨wordPow [a] (2 + p') ++ [b, b], ⟨wordPow [a] (2 + p'),
            ⟨[a, a], rfl, wordPow [a] p', ⟨p', rfl⟩, by
              rw [wordPow_add]; simp [wordPow_singleton]⟩,
            [b, b], rfl, rfl⟩, wordPow [a] q, ⟨q, rfl⟩, rfl⟩
        · by_cases hp1 : p = 1
          · subst hp1
            obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ q)
            left; left; right
            refine ⟨[a, b, b, a], rfl, wordPow [a] q', ⟨q', rfl⟩, ?_⟩
            rw [wordPow_one, wordPow_add, wordPow_one]; simp
          · have hp0 : p = 0 := by omega
            subst hp0
            obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ q)
            left; right
            refine ⟨[b, b, a, a], rfl, wordPow [a] q', ⟨q', rfl⟩, ?_⟩
            rw [wordPow_zero, wordPow_add]; simp [wordPow_singleton]
      · right
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
        refine ⟨[b, a, a] ++ wordPow [a] n', ⟨[b, a, a], rfl, wordPow [a] n', ⟨n', rfl⟩, rfl⟩,
          [b], rfl, ?_⟩
        rw [wordPow_add]; simp [wordPow_singleton]
    · rintro (((⟨_, ⟨_, ⟨x1, hx1, x2, ⟨p', rfl⟩, rfl⟩, x3, hx3, rfl⟩, x4, ⟨q, rfl⟩, rfl⟩ |
          ⟨x1, hx1, x2, ⟨q', rfl⟩, rfl⟩) |
          ⟨x1, hx1, x2, ⟨q', rfl⟩, rfl⟩) |
          ⟨_, ⟨x1, hx1, x2, ⟨n', rfl⟩, rfl⟩, x3, hx3, rfl⟩)
      · have hx1' : x1 = [a, a] := hx1; subst hx1'
        have hx3' : x3 = [b, b] := hx3; subst hx3'
        exact Or.inl ⟨2 + p', q, by omega, by rw [wordPow_add]; simp [wordPow_singleton]⟩
      · have hx1' : x1 = [a, b, b, a] := hx1; subst hx1'
        exact Or.inl ⟨1, 1 + q', by omega, by rw [wordPow_one, wordPow_add, wordPow_one]; simp⟩
      · have hx1' : x1 = [b, b, a, a] := hx1; subst hx1'
        exact Or.inl ⟨0, 2 +
          q', by omega, by rw [wordPow_zero, wordPow_add]; simp [wordPow_singleton]⟩
      · have hx1' : x1 = [b, a, a] := hx1; subst hx1'
        have hx3' : x3 = [b] := hx3; subst hx3'
        exact Or.inr ⟨2 + n', by omega, by rw [wordPow_add]; simp [wordPow_singleton]⟩
  have hReg : S.IsRegular := by
    rw [hEqReg]
    have hA := isRegular_alphabetStar ({a} : Finset α)
    exact Cslib.Language.IsRegular.add
      (Cslib.Language.IsRegular.add
        (Cslib.Language.IsRegular.add
          (Cslib.Language.IsRegular.mul
            (Cslib.Language.IsRegular.mul
              (Cslib.Language.IsRegular.mul (isRegular_singleton [a, a]) hA)
              (isRegular_singleton [b, b])) hA)
          (Cslib.Language.IsRegular.mul (isRegular_singleton [a, b, b, a]) hA))
        (Cslib.Language.IsRegular.mul (isRegular_singleton [b, b, a, a]) hA))
      (Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (isRegular_singleton [b, a, a]) hA)
        (isRegular_singleton [b]))
  -- Helper: split `u ++ v = wordPow [a] k` into `u = a^i, v = a^j`
  have hsplitPow : ∀ {u v : List α} {k : ℕ}, u ++ v = wordPow [a] k →
      u = wordPow [a] u.length ∧ v = wordPow [a] v.length ∧ u.length + v.length = k := by
    intro u v k hEq
    have hlen := congrArg List.length hEq
    simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlen
    refine ⟨?_, ?_, hlen⟩
    · rw [wordPow_singleton]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hget := congrArg (fun l ↦ l[i]?) hEq
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, wordPow_singleton,
        List.getElem?_replicate] at hget
      simp only [show i < k by omega, ↓reduceIte, Option.some.injEq] at hget
      simp [hget]
    · rw [wordPow_singleton]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hget := congrArg (fun l ↦ l[u.length + i]?) hEq
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hi, wordPow_singleton, List.getElem?_replicate] at hget
      simp only [show u.length + i < k by omega, ↓reduceIte, Option.some.injEq] at hget
      simp [hget]
  refine mem_circ_iff.mpr ⟨U, isCircularOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, hReg⟩,
    fun u v huv ↦ ?_⟩⟩
  have hcut : ∀ {x y z : List α}, u ++ v = x ++ y →
      (∃ u', u ++ u' = x ∧ v = u' ++ y) ∨ (∃ v', u = x ++ v' ∧ v' ++ v = y) := by
    intro x y _ hEq
    by_cases hle : u.length ≤ x.length
    · left
      refine ⟨x.drop u.length, ?_, ?_⟩
      · have h1 := congrArg (List.take x.length) hEq
        rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
        have h2 : (u ++ v).take x.length = u ++ v.take (x.length - u.length) := by
          rw [List.take_append, List.take_of_length_le hle]
        rw [h2] at h1
        have hd : x.drop u.length = v.take (x.length - u.length) := by
          conv_lhs => rw [← h1]
          rw [List.drop_left]
        rw [hd, h1]
      · have h1 := congrArg (List.drop u.length) hEq
        rw [List.drop_left, List.drop_append_of_le_length hle] at h1
        exact h1
    · right
      have hlt : x.length ≤ u.length := Nat.le_of_not_ge hle
      refine ⟨u.drop x.length, ?_, ?_⟩
      · have h1 := congrArg (List.take x.length) hEq
        rw [List.take_append_of_le_length hlt, List.take_append_of_le_length (le_refl _),
          List.take_length] at h1
        conv_lhs => rw [← List.take_append_drop x.length u]
        rw [h1]
      · have h1 := congrArg (List.drop x.length) hEq
        rw [List.drop_append_of_le_length hlt, List.drop_left] at h1
        exact h1
  rcases huv with ⟨p, q, hpq, hEq⟩ | ⟨n, hn, hEq⟩
  · -- Rotate `a^p ++ [b, b] ++ a^q`
    rcases hcut (z := []) (x := wordPow [a] p) (y := [b, b] ++ wordPow [a] q)
        (by simpa [List.append_assoc] using hEq) with ⟨u', hu', rfl⟩ | ⟨v', rfl, hv'⟩
    · obtain ⟨huEq, hu'Eq, hlen⟩ := hsplitPow hu'
      left
      refine ⟨u'.length, q + u.length, by omega, ?_⟩
      rw [huEq, hu'Eq, wordPow_add]; simp [List.append_assoc]
    · cases v' with
      | nil =>
        simp only [List.nil_append] at hv'
        subst hv'
        left
        refine ⟨0, q + p, by omega, ?_⟩
        rw [wordPow_zero, wordPow_add]; simp
      | cons d1 ds1 =>
        cases ds1 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv'
          have hd1 : d1 = b := hv'.1; subst d1
          have hvEq : v = [b] ++ wordPow [a] q := hv'.2
          rw [hvEq]
          right
          refine ⟨q + p, by omega, ?_⟩
          rw [wordPow_add]; simp [List.append_assoc]
        | cons d2 ds2 =>
          simp only [List.cons_append, List.cons.injEq] at hv'
          have hd1 : d1 = b := hv'.1; subst d1
          have hd2 : d2 = b := hv'.2.1; subst d2
          obtain ⟨hds2Eq, hvEq, hlen⟩ := hsplitPow hv'.2.2
          left
          refine ⟨v.length + p, ds2.length, by omega, ?_⟩
          rw [hvEq, hds2Eq, wordPow_add]; simp [List.append_assoc]
  · -- Rotate `[b] ++ a^n ++ [b]`
    cases u with
    | nil =>
      simp only [List.nil_append] at hEq
      rw [hEq]; right; exact ⟨n, hn, by simp⟩
    | cons d1 ds1 =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      have hd1 : d1 = b := hEq.1; subst d1
      cases v using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at hEq
        rw [List.nil_append, hEq.2]
        right; exact ⟨n, hn, by simp⟩
      | append_singleton vs d2 =>
        have hlast := congrArg List.getLast? hEq.2
        rw [← List.append_assoc] at hlast
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        have hd2 : d2 = b := hlast; subst d2
        have hmid : ds1 ++ vs = wordPow [a] n := by
          have h := hEq.2
          rw [← List.append_assoc] at h
          exact List.append_inj_left' h rfl
        obtain ⟨hds1Eq, hvsEq, hlen⟩ := hsplitPow hmid
        left
        refine ⟨vs.length, ds1.length, by omega, ?_⟩
        rw [hvsEq, hds1Eq]; simp [List.append_assoc]

theorem ec_circ_not_comm {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Language α, L ∈ EC CIRC ∧ L ∉ EC COMM := by
  classical
  let L : Language α :=
    {w : List α |
      (∃ n : ℕ, 2 ≤ n ∧ w = wordPow [a] n ++ [b, b]) ∨
      (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ [b, a, b]) ∨
      (∃ n : ℕ, 2 ≤ n ∧ w = [c] ++ wordPow [a] n ++ [b, b, c])}
  let V : Finset α := {a, b, c}
  let U : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have haU : a ∈ U := by simp [U]
  have hbU : b ∈ U := by simp [U]
  let S : Language α :=
    {w : List α |
      (∃ p q : ℕ, 2 ≤ p + q ∧ w = wordPow [a] p ++ [b, b] ++ wordPow [a] q) ∨
      (∃ n : ℕ, 2 ≤ n ∧ w = [b] ++ wordPow [a] n ++ [b])}
  let p1 : SelectionPair α := ⟨alphabetStar U, [([a], [])]⟩
  let p2 : SelectionPair α := ⟨S, [([c], [c])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, a, b, b], [a, b, a, b]]⟩
  refine ⟨L, ?_, ?_⟩
  · have hValid : ValidGrammar CIRC G := by
      rw [validGrammar_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          exact mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h | h | h <;> first | exact h ▸ haV | exact h ▸ hbV)
      · intro p hp
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              rcases Finset.mem_insert.mp (mem_alphabetStar.mp hw x hx) with h | h
              · exact h ▸ haV
              · exact (Finset.mem_singleton.mp h) ▸ hbV)),
            comm_subset_circ (mon_subset_comm
              (mem_mon_iff.mpr ⟨U, isMonoidalOn_iff.mpr ⟨⟨a, haU⟩, rfl⟩⟩)),
            fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_singleton] at hx; exact hx ▸ haV), nil_mem_alphabetStar V⟩
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ by
              rcases hw with ⟨p, q, _, rfl⟩ | ⟨n, _, rfl⟩
              · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                  ⟨wordPow_singleton_mem_alphabetStar haV p, mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with h | h <;> exact h ▸ hbV)⟩,
                  wordPow_singleton_mem_alphabetStar haV q⟩
              · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                  ⟨mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_singleton] at hx; exact hx ▸ hbV),
                    wordPow_singleton_mem_alphabetStar haV n⟩,
                  mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_singleton] at hx; exact hx ▸ hbV)⟩),
            langAdjTwoB_mem_circ a b, singleton_symm_ctx_mem_alphabetStar hcV⟩
    refine mem_ec_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply extLanguage_induction
      · intro x hx
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨2, le_refl 2, by simp⟩
        · exact Or.inr (Or.inl ⟨1, le_refl 1, by simp⟩)
      · intro x y _ hxL hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, _, rfl⟩
          · exact Or.inl ⟨n + 1, by omega, by rw [wordPow_succ]; simp⟩
          · exact Or.inr (Or.inl ⟨n + 1, by omega, by rw [wordPow_succ]; simp⟩)
          · exfalso
            rcases Finset.mem_insert.mp (mem_alphabetStar.mp hxS c (by simp)) with h | h
            · exact hac h.symm
            · exact hbc (Finset.mem_singleton.mp h).symm
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, _, rfl⟩
          · exact Or.inr (Or.inr ⟨n, hn, by simp [List.append_assoc]⟩)
          · exfalso
            rcases hxS with ⟨p, q, _, hEq⟩ | ⟨m, _, hEq⟩
            · have hpm : p = n := by
                by_contra hne
                rcases Nat.lt_or_gt.mp hne with hlt | hgt
                · have hget := congrArg (fun l ↦ l[p]?) hEq
                  rw [List.append_assoc,
                    List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                    wordPow_singleton, List.getElem?_replicate] at hget
                  simp only [hlt, ↓reduceIte] at hget
                  rw [List.getElem?_append_right (by simp [wordPow_singleton])] at hget
                  simp only [wordPow_singleton, List.length_replicate, Nat.sub_self,
                    List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hget
                  exact hab hget
                · have hget := congrArg (fun l ↦ l[n]?) hEq
                  rw [List.getElem?_append_right (by simp [wordPow_singleton]),
                    wordPow_singleton, List.length_replicate, Nat.sub_self,
                    List.append_assoc,
                    List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                    wordPow_singleton, List.getElem?_replicate] at hget
                  simp only [hgt, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget
                  exact hab hget.symm
              subst p
              have hget := congrArg (fun l ↦ l[n + 1]?) hEq
              rw [List.append_assoc,
                List.getElem?_append_right (by simp [wordPow_singleton]),
                List.getElem?_append_right (by simp [wordPow_singleton]),
                wordPow_singleton, List.length_replicate, Nat.add_sub_cancel_left] at hget
              simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq] at hget
              exact hab hget
            · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
              rw [Nat.add_comm 1 n', wordPow_succ] at hEq
              have h0 := congrArg List.head? hEq
              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
              exact hab h0
          · exfalso
            have hcIn : c ∈ [c] ++ wordPow [a] n ++ [b, b, c] := by simp
            rcases hxS with ⟨p, q, _, hEq⟩ | ⟨m, _, hEq⟩
            · rw [hEq] at hcIn
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                mem_wordPow_singleton] at hcIn
              rcases hcIn with (⟨_, h⟩ | h | h) | ⟨_, h⟩
              · exact hac h.symm
              · exact hbc h.symm
              · exact hbc h.symm
              · exact hac h.symm
            · rw [hEq] at hcIn
              simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hcIn
              rcases hcIn with (h | ⟨_, h⟩) | h
              · exact hbc h.symm
              · exact hac h.symm
              · exact hbc h.symm
    · have habb : ∀ n : ℕ, 2 ≤ n → wordPow [a] n ++ [b, b] ∈ extLanguage G := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => exact axiom_mem_extLanguage (by simp [G])
        | succ d ih =>
          have hEq : wordPow [a] (2 + (d + 1)) ++ [b, b] =
              [a] ++ (wordPow [a] (2 + d) ++ [b, b]) ++ [] := by
            rw [show 2 + (d + 1) = (2 + d) + 1 by omega, wordPow_succ]; simp
          rw [hEq]
          exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G],
            append_mem_alphabetStar.mpr ⟨wordPow_singleton_mem_alphabetStar haU _,
              mem_alphabetStar.mpr (fun x hx ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with h | h <;> exact h ▸ hbU)⟩, ([a], []), by simp [p1], rfl⟩)
      rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact habb n hn
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => exact axiom_mem_extLanguage (by simp [G])
        | succ d ih =>
          have hEq : wordPow [a] (1 + (d + 1)) ++ [b, a, b] =
              [a] ++ (wordPow [a] (1 + d) ++ [b, a, b]) ++ [] := by
            rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ]; simp
          rw [hEq]
          exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G],
            append_mem_alphabetStar.mpr ⟨wordPow_singleton_mem_alphabetStar haU _,
              mem_alphabetStar.mpr (fun x hx ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with h | h | h
                · exact h ▸ hbU
                · exact h ▸ haU
                · exact h ▸ hbU)⟩, ([a], []), by simp [p1], rfl⟩)
      · have hEq : [c] ++ wordPow [a] n ++ [b, b, c] =
            [c] ++ (wordPow [a] n ++ [b, b]) ++ [c] := by simp [List.append_assoc]
        rw [hEq]
        exact extStep_mem_extLanguage (habb n hn) (extStep_iff.mpr ⟨p2, by simp [G],
          Or.inl ⟨n, 0, by omega, by simp [wordPow_zero]⟩, ([c], [c]), by simp [p2], rfl⟩)
  · -- `L ∉ EC COMM`
    intro hComm
    rw [mem_ec_iff] at hComm
    rcases hComm with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let M : ℕ := grammarMaxSize G' + 3
    let w : List α := [c] ++ wordPow [a] M ++ [b, b, c]
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inr (Or.inr ⟨M, by omega, rfl⟩)
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = M + 4 := by simp [w, wordPow_singleton]
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hpComm := (hValid.2 p hp).2.1
    rw [mem_comm_iff] at hpComm
    rcases hpComm with ⟨_, hOn⟩
    have hpermClose := (isCommutativeOn_iff.mp hOn).2
    have hxL : x ∈ L := hEq ▸ hxG
    have hcw : w.count c = 2 := by simp [w, wordPow_singleton, List.count_replicate, hac, hbc]
    have hbw : w.count b = 2 := by simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm]
    rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, _, rfl⟩
    · -- `x = a^n b b` (`n ≥ 2`): permute to `a^{n-1} b a b ∈ p.selection ∩ L`!
      have hbx : (wordPow [a] n ++ [b, b]).count b = 2 := by
        simp [wordPow_singleton, List.count_replicate, hab]
      have hcx : (wordPow [a] n ++ [b, b]).count c = 0 := by
        simp [wordPow_singleton, List.count_replicate, hac, hbc]
      have hcntb := congrArg (fun l ↦ l.count b) hwx
      rw [hbw, List.count_append, List.count_append, hbx] at hcntb
      have hb_not_ctx2 : b ∉ ctx.2 := List.count_eq_zero.mp (by omega)
      have hctx2_eq : ctx.2 = [c] := by
        have hlen_w : w.length = M + 4 := by simp [w, wordPow_singleton]
        have hlenEq := congrArg List.length hwx
        rw [hlen_w] at hlenEq
        simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
          List.length_replicate] at hlenEq
        have hctx2_ne : ctx.2 ≠ [] := by
          intro hnil
          have hlast := congrArg List.getLast? hwx
          have hLw : w.getLast? = some c := by
            simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          rw [hLw, hnil, List.append_nil, ← List.append_assoc] at hlast
          have hRw : (ctx.1 ++ wordPow [a] n ++ [b, b]).getLast? = some b := by
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          rw [hRw, Option.some.injEq] at hlast
          exact hbc hlast.symm
        have hpos2 : 1 ≤ ctx.2.length := List.length_pos_of_ne_nil hctx2_ne
        have hlen2 : ctx.2.length = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ ctx.2.length := by omega
          have hget := congrArg (fun l ↦ l[M + 2]?) hwx
          have hwM2 : w[M + 2]? = some b := by
            simp only [w, wordPow_singleton]
            rw [List.getElem?_append_right (by simp)]
            simp
          have hidx_ge : (ctx.1 ++ (wordPow [a] n ++ [b, b])).length ≤ M + 2 := by
            simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
              List.length_replicate]
            omega
          rw [hwM2, List.getElem?_append_right hidx_ge] at hget
          have hlt2 : M + 2 - (ctx.1 ++ (wordPow [a] n ++ [b, b])).length < ctx.2.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
              List.length_replicate]
            omega
          rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
          exact hb_not_ctx2 (hget ▸ List.getElem_mem hlt2)
        cases h2 : ctx.2 with
        | nil => simp [h2] at hlen2
        | cons d ds =>
          cases ds with
          | cons _ _ => simp [h2] at hlen2
          | nil =>
            have hlast := congrArg List.getLast? hwx
            have hLw : w.getLast? = some c := by
              simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rfl
            rw [h2, hLw] at hlast
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hlast
            rw [hlast]
      have hperm : (wordPow [a] n ++ [b, b]).Perm (wordPow [a] (n - 1) ++ [b, a, b]) := by
        have hsplit : wordPow [a] n ++ [b, b] = wordPow [a] (n - 1) ++ [a, b, b] := by
          have hn' : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn', wordPow_succ_right]
          simp [List.append_assoc]
        rw [hsplit]
        exact List.Perm.append_left (wordPow [a] (n - 1)) (List.Perm.swap b a [b])
      have hx'S : wordPow [a] (n - 1) ++ [b, a, b] ∈ p.selection :=
        hpermClose _ _ hperm hxS
      have hx'G : wordPow [a] (n - 1) ++ [b, a, b] ∈ extLanguage G' := by
        rw [hEq]; exact Or.inr (Or.inl ⟨n - 1, by omega, rfl⟩)
      have hbadL : ctx.1 ++ (wordPow [a] (n - 1) ++ [b, a, b]) ++ ctx.2 ∈ L := by
        rw [← hEq]
        exact extStep_mem_extLanguage hx'G (extStep_iff.mpr ⟨p, hp, hx'S, ctx, hctx, rfl⟩)
      have hcntc := congrArg (fun l ↦ l.count c) hwx
      rw [hcw, List.count_append, List.count_append, hcx] at hcntc
      have hcbad : (ctx.1 ++ (wordPow [a] (n - 1) ++ [b, a, b]) ++ ctx.2).count c = 2 := by
        simp only [List.count_append, List.count_cons, List.count_nil, wordPow_singleton,
          List.count_replicate, beq_iff_eq, hac, hbc, ↓reduceIte]
        omega
      have hlen_w : w.length = M + 4 := by simp [w, wordPow_singleton]
      have hlenEq := congrArg List.length hwx
      rw [hlen_w, hctx2_eq] at hlenEq
      simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
        List.length_replicate] at hlenEq
      rcases hbadL with ⟨r, _, hbadEq⟩ | ⟨r, _, hbadEq⟩ | ⟨r, _, hbadEq⟩
      · rw [hbadEq] at hcbad
        simp [wordPow_singleton, List.count_replicate, hac, hbc] at hcbad
      · rw [hbadEq] at hcbad
        simp [wordPow_singleton, List.count_replicate, hac, hbc] at hcbad
      · have hlenB := congrArg List.length hbadEq
        rw [hctx2_eq] at hlenB
        simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
          List.length_replicate] at hlenB
        have hrM : r = M := by omega
        subst hrM
        have hget := congrArg (fun l ↦ l[M]?) hbadEq
        have hLget : (ctx.1 ++ (wordPow [a] (n - 1) ++ [b, a, b]) ++ ctx.2)[M]? = some b := by
          have hlenL : (ctx.1 ++ wordPow [a] (n - 1)).length = M := by
            simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega
          have hrew : ctx.1 ++ (wordPow [a] (n - 1) ++ [b, a, b]) ++ ctx.2 =
              (ctx.1 ++ wordPow [a] (n - 1)) ++ ([b, a, b] ++ ctx.2) := by
            simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by rw [hlenL]), hlenL, Nat.sub_self]
          rfl
        have hRget : ([c] ++ wordPow [a] M ++ [b, b, c])[M]? = some a := by
          simp only [wordPow_singleton]
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (by simp; omega),
            List.length_singleton, List.getElem?_replicate]
          simp [show M - 1 < M by omega]
        rw [hLget, hRget, Option.some.injEq] at hget
        exact hab hget.symm
    · -- `x = a^n b a b` cannot be a subword of `w = c a^M b b c`
      have hidx_b1 : ctx.1.length + n < w.length := by
        rw [hwx]; simp only [List.length_append, List.length_cons, List.length_nil,
          wordPow_singleton, List.length_replicate]; omega
      have hidx_b2 : ctx.1.length + n + 2 < w.length := by
        rw [hwx]; simp only [List.length_append, List.length_cons, List.length_nil,
          wordPow_singleton, List.length_replicate]; omega
      have hget1 := congrArg (fun l ↦ l[ctx.1.length + n]?) hwx
      have hget2 := congrArg (fun l ↦ l[ctx.1.length + n + 2]?) hwx
      have hR1 : (ctx.1 ++ (wordPow [a] n ++ [b, a, b]) ++ ctx.2)[ctx.1.length + n]? = some b := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.append_assoc,
          List.getElem?_append_right (by simp [wordPow_singleton]),
          wordPow_singleton, List.length_replicate, Nat.sub_self]
        rfl
      have hR2 : (ctx.1 ++ (wordPow [a] n ++ [b, a, b]) ++ ctx.2)[ctx.1.length + n + 2]? =
          some b := by
        rw [List.append_assoc, List.getElem?_append_right (by omega : ctx.1.length ≤ _),
          show ctx.1.length + n + 2 - ctx.1.length = n + 2 by omega, List.append_assoc,
          List.getElem?_append_right (by simp [wordPow_singleton]),
          wordPow_singleton, List.length_replicate, Nat.add_sub_cancel_left]
        rfl
      rw [hR1] at hget1
      rw [hR2] at hget2
      have hwb : ∀ i : ℕ, w[i]? = some b → i = M + 1 ∨ i = M + 2 := by
        intro i hi
        by_cases h0 : i = 0
        · subst h0; simp only [w, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at hi
          exact False.elim (hbc hi.symm)
        · by_cases h1 : i < 1 + M
          · simp only [w, wordPow_singleton] at hi
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega),
              List.length_singleton, List.getElem?_replicate] at hi
            simp only [show i - 1 < M by omega, ↓reduceIte, Option.some.injEq] at hi
            exact False.elim (hab hi)
          · by_cases h2 : i = M + 1
            · exact Or.inl h2
            · by_cases h3 : i = M + 2
              · exact Or.inr h3
              · by_cases h4 : i = M + 3
                · subst h4
                  simp only [w, wordPow_singleton] at hi
                  rw [List.getElem?_append_right (by simp)] at hi
                  simp at hi
                  exact False.elim (hbc hi.symm)
                · have hge : w.length ≤ i := by
                    simp only [w, List.length_append, List.length_cons, List.length_nil,
                      wordPow_singleton, List.length_replicate]; omega
                  rw [List.getElem?_eq_none hge] at hi
                  exact absurd hi (by simp)
      rcases hwb _ hget1 with h1 | h1 <;> rcases hwb _ hget2 with h2 | h2 <;> omega
    · -- `x = c a^n b b c` has 2 `c`'s, forcing `ctx.1 = ctx.2 = []`, contradicting `hlt`
      exact false_of_count_boundary_eq hwx hlt (by simp [w])
        (by simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) hcw
        (by simp [wordPow_singleton, List.count_replicate, hac, hbc])

/-! ## Theorem 3.4 (`th-ec-struct-hier`, `main.tex:752-760`, Figure 2) -/

/-- **Theorem 3.4 (`th-ec-struct-hier`, `main.tex:752-760`, Figure 2)**:
Complete hierarchy of external contextual grammar language families over all 15 subregular
selection classes over any infinite alphabet, including `EC REG = EC UF`, all proper inclusions,
the dashed inclusion `EC ORD ⊆ EC NC`, all pairwise incomparabilities between non-path pairs
(outside the open pairs `(EC ORD, EC SLTAll)` and `(EC ORD, EC (SLT k))` for `k ≥ 2`), and the
exceptional non-inclusions `EC ORD ⊈ EC SLTAll` and `EC ORD ⊈ EC (SLT k)` (`k ≥ 2`). -/
theorem theorem_ec_hierarchy [Infinite α] :
    (EC (REG (α := α)) = EC UF) ∧
    (EC (FIN (α := α)) ⊂ EC MON) ∧
    (EC (MON (α := α)) ⊂ EC COMB) ∧
    (EC (MON (α := α)) ⊂ EC NIL) ∧
    (EC (MON (α := α)) ⊂ EC SUF) ∧
    (EC (NIL (α := α)) ⊂ EC DEF) ∧
    (EC (NIL (α := α)) ⊂ EC COMM) ∧
    (EC (COMB (α := α)) ⊂ EC DEF) ∧
    (EC (COMB (α := α)) ⊂ EC (SLT 1)) ∧
    (EC (DEF (α := α)) ⊂ EC ORD) ∧
    (EC (DEF (α := α)) ⊂ EC SLTAll) ∧
    (EC (SLT (α := α) 1) ⊂ EC ORD) ∧
    (∀ k ≥ 1, EC (SLT (α := α) k) ⊂ EC (SLT (k + 1))) ∧
    (∀ k ≥ 1, EC (SLT (α := α) k) ⊂ EC SLTAll) ∧
    (EC (SLTAll (α := α)) ⊂ EC NC) ∧
    (EC (ORD (α := α)) ⊆ EC NC) ∧
    (EC (NC (α := α)) ⊂ EC PS) ∧
    (EC (SUF (α := α)) ⊂ EC PS) ∧
    (EC (PS (α := α)) ⊂ EC REG) ∧
    (EC (COMM (α := α)) ⊂ EC CIRC) ∧
    (EC (CIRC (α := α)) ⊂ EC REG) ∧
    (¬ (EC (COMB (α := α)) ⊆ EC CIRC) ∧ ¬ (EC (COMB (α := α)) ⊆ EC SUF)) ∧
    (∀ k ≥ 1, ¬ (EC (NIL (α := α)) ⊆ EC (SLT k))) ∧
    (¬ (EC (NIL (α := α)) ⊆ EC SUF)) ∧
    (¬ (EC (SLT (α := α) 1) ⊆ EC DEF)) ∧
    (¬ (EC (ORD (α := α)) ⊆ EC SLTAll) ∧ ∀ k ≥ 2, ¬ (EC (ORD (α := α)) ⊆ EC (SLT k))) ∧
    (¬ (EC (SUF (α := α)) ⊆ EC NC) ∧ ¬ (EC (SUF (α := α)) ⊆ EC CIRC)) ∧
    (¬ (EC (COMM (α := α)) ⊆ EC PS)) ∧
    (¬ (EC (CIRC (α := α)) ⊆ EC COMM)) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_distinct_three (α := α)
  have hMonNotFin : ¬ (EC (MON (α := α)) ⊆ EC FIN) := by
    intro hsub
    have hInf : alphabetStar ({a} : Finset α) ∈ EC MON := by
      let G : ContextualGrammar α := ⟨{a}, [⟨alphabetStar ({a} : Finset α), [([a], [])]⟩], [[]]⟩
      refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨fun w hw ↦ by
          simp only [G, List.mem_singleton] at hw; subst hw; exact nil_mem_alphabetStar _,
        fun p hp ↦ by
          simp only [G, List.mem_singleton] at hp; subst hp
          refine ⟨overAlphabet_iff.mpr (fun _ h ↦ h),
            mem_mon_iff.mpr ⟨{a}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty a, rfl⟩⟩,
            fun ctx hctx ↦ ?_⟩
          simp only [List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_singleton] at hx; exact hx ▸ Finset.mem_singleton_self a),
            nil_mem_alphabetStar _⟩⟩, ?_⟩
      ext w
      constructor
      · apply extLanguage_induction
        · intro x hx; simp only [G, List.mem_singleton] at hx; subst hx
          exact nil_mem_alphabetStar _
        · intro x y _ hxL hstep
          rw [extStep_iff] at hstep
          rcases hstep with ⟨p, hp, _, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hp; subst hp
          simp only [List.mem_singleton] at hctx; subst hctx
          exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
            ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ Finset.mem_singleton_self a),
              hxL⟩, nil_mem_alphabetStar _⟩
      · intro hw
        have hlen : w = wordPow [a] w.length := by
          rw [wordPow_singleton]
          apply List.ext_getElem (by simp)
          intro i hi _
          simp [Finset.mem_singleton.mp (mem_alphabetStar.mp hw w[i] (List.getElem_mem hi))]
        rw [hlen]
        induction w.length with
        | zero => exact axiom_mem_extLanguage (by simp [G, wordPow_zero])
        | succ n ih =>
          rw [wordPow_succ]
          exact extStep_mem_extLanguage ih (extStep_iff.mpr
            ⟨⟨alphabetStar ({a} : Finset α), [([a], [])]⟩, by simp [G],
              wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) n,
              ([a], []), by simp, by simp⟩)
    have hFin := hsub hInf
    rw [ec_fin_eq_fin, mem_fin_iff] at hFin
    rcases hFin with ⟨_, hFinOn⟩
    have hfin := (isFiniteOn_iff.mp hFinOn).2
    have hinj : Function.Injective (fun n : ℕ ↦ wordPow [a] n) := by
      intro m n hEq
      have hlen := congrArg List.length hEq
      simp only [wordPow_singleton, List.length_replicate] at hlen
      exact hlen
    exact Set.infinite_range_of_injective hinj (hfin.subset (by
      rintro _ ⟨n, rfl⟩; exact wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self a) n))
  obtain ⟨Lcnm, hLcnm_comb, hLcnm_nil, hLcnm_not_mon⟩ := ec_comb_nil_not_mon hab
  obtain ⟨Lcnc, hLcnc_comb, hLcnc_not_circ⟩ := ec_comb_not_circ hab
  obtain ⟨Lcns, hLcns_comb, hLcns_nil, hLcns_not_suf⟩ := ec_comb_nil_not_suf hab hac hbc
  obtain ⟨Ls1nd, hLs1nd_slt1, hLs1nd_not_def⟩ := ec_slt1_not_def hab
  obtain ⟨Lsuf, hLsuf_suf, hLsuf_not_nc, hLsuf_not_circ⟩ := ec_suf_not_nc_not_circ hab hac hbc
  obtain ⟨Lcomm, hLcomm_comm, hLcomm_not_ps⟩ := ec_comm_not_ps hac
  obtain ⟨Lcirc, hLcirc_circ, hLcirc_not_comm⟩ := ec_circ_not_comm hab hac hbc
  have hCombNotCirc : ¬ (EC (COMB (α := α)) ⊆ EC CIRC) := fun h ↦ hLcnc_not_circ (h hLcnc_comb)
  have hCombNotSuf : ¬ (EC (COMB (α := α)) ⊆ EC SUF) := fun h ↦ hLcns_not_suf (h hLcns_comb)
  have hNilNotSlt : ∀ k ≥ 1, ¬ (EC (NIL (α := α)) ⊆ EC (SLT k)) := by
    intro k hk hsub
    have h := ec_sltn_nil_not_slt_pred hab hbc (n := k + 1) (by omega)
    have hnot := h.2.2
    simp only [Nat.add_sub_cancel] at hnot
    exact hnot (hsub h.2.1)
  have hNilNotSuf : ¬ (EC (NIL (α := α)) ⊆ EC SUF) := fun h ↦ hLcns_not_suf (h hLcns_nil)
  have hSlt1NotDef : ¬ (EC (SLT (α := α) 1) ⊆ EC DEF) := fun h ↦ hLs1nd_not_def (h hLs1nd_slt1)
  have hOrdNotSltAll : ¬ (EC (ORD (α := α)) ⊆ EC SLTAll) := fun h ↦
    (lemma_ec_ord_not_slt hab hac hbc).2 (h (lemma_ec_ord_not_slt hab hac hbc).1)
  have hOrdNotSltk : ∀ k ≥ 2, ¬ (EC (ORD (α := α)) ⊆ EC (SLT k)) := fun k hk hsub ↦
    hOrdNotSltAll (hsub.trans (ec_mono (slt_subset_sltAll (by omega))))
  have hSufNotNc : ¬ (EC (SUF (α := α)) ⊆ EC NC) := fun h ↦ hLsuf_not_nc (h hLsuf_suf)
  have hSufNotCirc : ¬ (EC (SUF (α := α)) ⊆ EC CIRC) := fun h ↦ hLsuf_not_circ (h hLsuf_suf)
  have hCommNotPs : ¬ (EC (COMM (α := α)) ⊆ EC PS) := fun h ↦ hLcomm_not_ps (h hLcomm_comm)
  have hCircNotComm : ¬ (EC (CIRC (α := α)) ⊆ EC COMM) := fun h ↦ hLcirc_not_comm (h hLcirc_circ)
  have hNilSubsetCirc : EC (NIL (α := α)) ⊆ EC CIRC :=
    ec_nil_subset_ec_comm.trans (ec_mono comm_subset_circ)
  refine ⟨ec_reg_eq_ec_uf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ⟨hCombNotCirc, hCombNotSuf⟩, hNilNotSlt, hNilNotSuf, hSlt1NotDef,
    ⟨hOrdNotSltAll, hOrdNotSltk⟩, ⟨hSufNotNc, hSufNotCirc⟩, hCommNotPs, hCircNotComm⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_fin_subset_ec_mon, fun h ↦ hMonNotFin h.symm.subset⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mon_subset_ec_comb,
      fun h ↦ hLcnm_not_mon (h ▸ hLcnm_comb)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono mon_subset_nil,
      fun h ↦ hLcnm_not_mon (h ▸ hLcnm_nil)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono mon_subset_suf, fun h ↦
      hSufNotNc (h ▸ ec_mono (mon_subset_nil.trans
        (nil_subset_def.trans (def_subset_ord.trans ord_subset_nc))))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono nil_subset_def, fun h ↦
      hCombNotCirc ((ec_mono comb_subset_def).trans (h.symm.subset.trans hNilSubsetCirc))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_nil_subset_ec_comm, fun h ↦
      hCommNotPs (h ▸ ec_mono (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans nc_subset_ps))))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono comb_subset_def, fun h ↦
      hNilNotSlt 1 (le_refl 1)
        ((ec_mono nil_subset_def).trans (h.symm.subset.trans (ec_mono comb_subset_slt1)))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono comb_subset_slt1, fun h ↦
      hSlt1NotDef (h.symm.subset.trans (ec_mono comb_subset_def))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono def_subset_ord, fun h ↦
      hSlt1NotDef ((ec_mono slt1_subset_ord).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono def_subset_sltAll, fun h ↦
      hSlt1NotDef ((ec_mono (slt_subset_sltAll (le_refl 1))).trans h.symm.subset)⟩
  · exact lemma_ec_slt1_ord
  · intro k hk
    refine ssubset_iff_subset_ne.mpr ⟨fun _ hL ↦ ec_slt_subset_succ hL, fun h ↦ ?_⟩
    have hstep := ec_sltn_nil_not_slt_pred hab hbc (n := k + 1) (by omega)
    have hnot := hstep.2.2
    simp only [Nat.add_sub_cancel] at hnot
    exact hnot (h ▸ hstep.1)
  · intro k hk
    refine ssubset_iff_subset_ne.mpr ⟨ec_mono (slt_subset_sltAll hk), fun h ↦ ?_⟩
    have hstep := ec_sltn_nil_not_slt_pred hab hbc (n := k + 1) (by omega)
    have hnot := hstep.2.2
    simp only [Nat.add_sub_cancel] at hnot
    exact hnot (h ▸ ec_mono (slt_subset_sltAll (by omega : 1 ≤ k + 1)) hstep.1)
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono sltAll_subset_nc, fun h ↦
      hOrdNotSltAll ((ec_mono ord_subset_nc).trans h.symm.subset)⟩
  · exact ec_mono ord_subset_nc
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono nc_subset_ps, fun h ↦
      hSufNotNc ((ec_mono suf_subset_ps).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono suf_subset_ps, fun h ↦
      hCombNotSuf ((ec_mono (comb_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans nc_subset_ps)))).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono ps_subset_reg, fun h ↦
      hCommNotPs ((ec_mono (comm_subset_circ.trans circ_subset_reg)).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono comm_subset_circ, fun h ↦ hCircNotComm h.symm.subset⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ec_mono circ_subset_reg, fun h ↦
      hCombNotCirc ((ec_mono (comb_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans
          (nc_subset_ps.trans ps_subset_reg))))).trans h.symm.subset)⟩

end Papers.arxiv_2208_14725
