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
import Papers.arxiv_2208_14725.SubregularInclusions
import Papers.arxiv_2208_14725.SubregularWitnesses

/-!
# External Contextual Grammars: Lower-Hierarchy Separation Witnesses (Figure 2)

This module proves the witness-language separations for the lower and `SLT` parts of the external
contextual grammar hierarchy (Figure 2 of Dassow and Truthe, `arXiv:2208.14725`,
`main.tex:697-760`):

- `ec_comb_nil_not_mon`: `{a^n b | n ≥ 2} ∪ {ba} ∈ (EC COMB ∩ EC NIL) \ EC MON`.
- `ec_comb_not_circ`: `{a^n b | n ≥ 1} ∪ {b a^n | n ≥ 1} ∈ EC COMB \ EC CIRC`.
- `ec_comb_nil_not_suf`: `{[]} ∪ {a^n c b^n | n ≥ 1} ∈ (EC COMB ∩ EC NIL) \ EC SUF`.
- `ec_slt1_not_def`: `{a^n b^n | n ≥ 1} ∪ {b^n | n ≥ 1} ∈ EC (SLT 1) \ EC DEF`.
- `ec_sltn_nil_not_slt_pred`: `{a^m b^{2n} c^m | m ≥ n} ∪ {a^{n-1} b^n c^{n-1}}
  ∈ (EC (SLT n) ∩ EC NIL) \ EC (SLT (n - 1))` for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2208_14725

variable {α : Type*}

/-! ## Helper: Cofinite Length-Threshold Selection Language in `NIL` -/

theorem langGeLen_mem_nil (U : Finset α) (m : ℕ) :
    ({w : List α | w ∈ alphabetStar U ∧ m ≤ w.length} : Language α) ∈ NIL := by
  classical
  refine mem_nil_iff.mpr ⟨U, isNilpotentOn_iff.mpr
    ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), Or.inr ?_⟩⟩
  refine (Finset.finite_toSet (wordsOfLengthLt U m)).subset ?_
  rintro w ⟨hwU, hnot⟩
  refine Finset.mem_coe.mpr (mem_wordsOfLengthLt.mpr ⟨hwU, ?_⟩)
  by_contra hge
  exact hnot ⟨hwU, Nat.le_of_not_lt hge⟩

/-! ## `{a^n b | n ≥ 2} ∪ {ba} ∈ (EC COMB ∩ EC NIL) \ EC MON` -/

/-- Helper: induction principle for an external contextual grammar with two axioms and one
single-context rule. -/
private theorem extLanguage_subset_of_two_axioms_one_rule {V : Finset α}
    {S : Language α} {ctx₀ : List α × List α} {ax1 ax2 : List α} {P : List α → Prop}
    (h1 : P ax1) (h2 : P ax2)
    (hstep : ∀ x : List α, P x → x ∈ S → P (ctx₀.1 ++ x ++ ctx₀.2)) :
    ∀ w ∈ extLanguage (⟨V, [⟨S, [ctx₀]⟩], [ax1, ax2]⟩ : ContextualGrammar α), P w := by
  apply extLanguage_induction
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  · intro x y _ hxP hst
    rw [extStep_iff] at hst
    rcases hst with ⟨p, hp, hxS, ctx, hctx, rfl⟩
    simp only [List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hctx; subst hctx
    exact hstep x hxP hxS

theorem ec_comb_nil_not_mon {a b : α} (hab : a ≠ b) :
    ∃ L : Language α, L ∈ EC COMB ∧ L ∈ EC NIL ∧ L ∉ EC MON := by
  classical
  let L : Language α := {w : List α | (∃ n : ℕ, 2 ≤ n ∧ w = wordPow [a] n ++ [b]) ∨ w = [b, a]}
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hAxV : ∀ w ∈ ([[a, a, b], [b, a]] : List (List α)), w ∈ alphabetStar V := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      exact mem_alphabetStar.mpr (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [V])
  have hCtxV : ∀ ctx ∈ ([([a], ([] : List α))] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := by
    intro ctx hctx
    simp only [List.mem_singleton] at hctx
    subst hctx
    exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
      simp only [List.mem_singleton] at hc; exact hc ▸ haV), nil_mem_alphabetStar V⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · let S : Language α := {w : List α | ∃ u ∈ alphabetStar V, ∃ x ∈ ({b} : Finset α), w = u ++ [x]}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [])]⟩], [[a, a, b], [b, a]]⟩
    have hSComb : S ∈ COMB :=
      mem_comb_iff.mpr ⟨V, isCombinationalOn_iff.mpr ⟨{b}, by simp [V], rfl⟩⟩
    have hSOver : OverAlphabet V S := isCombinationalOn_overAlphabet
      (isCombinationalOn_iff.mpr ⟨{b}, by simp [V], rfl⟩)
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨hSOver, hSComb, hCtxV⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ L))
          (Or.inl ⟨2, le_refl 2, by simp⟩) (Or.inr rfl) (fun x hxL hxS ↦ ?_) w
        rcases hxL with ⟨n, hn, rfl⟩ | rfl
        · exact Or.inl ⟨n + 1, by omega, by simp [wordPow_succ]⟩
        · exfalso
          rcases hxS with ⟨u, _, c, hc, hEq⟩
          simp only [Finset.mem_singleton] at hc
          rw [hc] at hEq
          have hlast := congrArg List.getLast? hEq
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_cons_cons, Option.some.injEq] at hlast
          exact hab hlast
      · rintro (⟨n, hn, rfl⟩ | rfl)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (2 + (d + 1)) ++ [b] =
                [a] ++ (wordPow [a] (2 + d) ++ [b]) ++ [] := by
              rw [show 2 + (d + 1) = (2 + d) + 1 by omega, wordPow_succ]
              simp
            rw [hEq]
            exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [])]⟩, by simp [G],
              ⟨wordPow [a] (2 + d), wordPow_singleton_mem_alphabetStar haV _, b, by simp, rfl⟩,
              ([a], []), by simp, rfl⟩)
        · exact axiom_mem_extLanguage (by simp [G])
  · let S : Language α := {w : List α | w ∈ alphabetStar V ∧ 3 ≤ w.length}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [])]⟩], [[a, a, b], [b, a]]⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), langGeLen_mem_nil V 3, hCtxV⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ L))
          (Or.inl ⟨2, le_refl 2, by simp⟩) (Or.inr rfl) (fun x hxL hxS ↦ ?_) w
        rcases hxL with ⟨n, hn, rfl⟩ | rfl
        · exact Or.inl ⟨n + 1, by omega, by simp [wordPow_succ]⟩
        · exfalso; have := hxS.2; simp at this
      · rintro (⟨n, hn, rfl⟩ | rfl)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (2 + (d + 1)) ++ [b] =
                [a] ++ (wordPow [a] (2 + d) ++ [b]) ++ [] := by
              rw [show 2 + (d + 1) = (2 + d) + 1 by omega, wordPow_succ]
              simp
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [])]⟩, by simp [G],
              ⟨append_mem_alphabetStar.mpr ⟨wordPow_singleton_mem_alphabetStar haV _,
                mem_alphabetStar.mpr (fun c hc ↦ by
                  simp only [List.mem_singleton] at hc; exact hc ▸ hbV)⟩,
                by simp [wordPow_singleton]⟩,
              ([a], []), by simp, rfl⟩)
        · exact axiom_mem_extLanguage (by simp [G])
  · intro hMon
    rw [mem_ec_iff] at hMon
    rcases hMon with ⟨G, hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let N : ℕ := grammarMaxSize G + 3
    let w := wordPow [a] N ++ [b]
    have hwG : w ∈ extLanguage G := by rw [hEq]; exact Or.inl ⟨N, by omega, rfl⟩
    have hgt : ∀ ax ∈ G.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = N + 1 := by simp [w, wordPow_singleton]
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hpMon := (hValid.2 p hp).2.1
    rw [mem_mon_iff] at hpMon
    rcases hpMon with ⟨U, hU⟩
    rcases isMonoidalOn_iff.mp hU with ⟨_, hU⟩
    rw [hU] at hxS
    have hxlen : 3 ≤ x.length := by
      have hlen := congrArg List.length hwx
      have hwl : w.length = N + 1 := by simp [w, wordPow_singleton]
      simp only [List.length_append] at hlen
      omega
    have hxL : x ∈ L := hEq ▸ hxG
    rcases hxL with ⟨m, hm, rfl⟩ | rfl
    · have haU : a ∈ U := mem_alphabetStar.mp hxS a (by
        exact List.mem_append_left _ (mem_wordPow_singleton.mpr ⟨by omega, rfl⟩))
      have hbU : b ∈ U := mem_alphabetStar.mp hxS b (by simp)
      have hbaS : [b, a] ∈ p.selection := by
        rw [hU]
        exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption)
      have hbaG : [b, a] ∈ extLanguage G := by rw [hEq]; exact Or.inr rfl
      have hbadL : ctx.1 ++ [b, a] ++ ctx.2 ∈ L := by
        rw [← hEq]
        exact extStep_mem_extLanguage hbaG (extStep_iff.mpr ⟨p, hp, hbaS, ctx, hctx, rfl⟩)
      have hctxPos : 1 ≤ ctx.1.length + ctx.2.length := by
        have hlen := congrArg List.length hwx
        simp only [List.length_append] at hlen hlt
        omega
      rcases hbadL with ⟨r, hr, hbadEq⟩ | hbadEq
      · have hidx : ctx.1.length + 1 < (ctx.1 ++ [b, a] ++ ctx.2).length := by simp
        have hlenEq := congrArg List.length hbadEq
        simp only [List.length_append, List.length_cons, List.length_nil, wordPow_singleton,
          List.length_replicate] at hlenEq
        have hgetB := congrArg (fun l ↦ l[ctx.1.length]?) hbadEq
        have hgetA := congrArg (fun l ↦ l[ctx.1.length + 1]?) hbadEq
        have hlB : (ctx.1 ++ [b, a] ++ ctx.2)[ctx.1.length]? = some b := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have hlA : (ctx.1 ++ [b, a] ++ ctx.2)[ctx.1.length + 1]? = some a := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
          have hsub : ctx.1.length + 1 - ctx.1.length = 1 := by omega
          rw [hsub]; rfl
        rw [hlB] at hgetB
        rw [hlA] at hgetA
        have hlt_r : ctx.1.length < r := by omega
        rw [wordPow_singleton, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate] at hgetB
        simp only [hlt_r, ↓reduceIte, Option.some.injEq] at hgetB
        exact hab hgetB.symm
      · have hlenEq := congrArg List.length hbadEq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlenEq
        omega
    · simp at hxlen

/-! ## `{a^n b | n ≥ 1} ∪ {b a^n | n ≥ 1} ∈ EC COMB \ EC CIRC` -/

theorem ec_comb_not_circ {a b : α} (hab : a ≠ b) :
    ∃ L : Language α, L ∈ EC COMB ∧ L ∉ EC CIRC := by
  classical
  let L : Language α :=
    {w : List α | (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ [b]) ∨
                  (∃ n : ℕ, 1 ≤ n ∧ w = [b] ++ wordPow [a] n)}
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  let Sb : Language α := {w : List α | ∃ u ∈ alphabetStar V, ∃ x ∈ ({b} : Finset α), w = u ++ [x]}
  let Sa : Language α := {w : List α | ∃ u ∈ alphabetStar V, ∃ x ∈ ({a} : Finset α), w = u ++ [x]}
  let p1 : SelectionPair α := ⟨Sb, [([a], [])]⟩
  let p2 : SelectionPair α := ⟨Sa, [([], [a])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b], [b, a]]⟩
  refine ⟨L, ?_, ?_⟩
  · refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h
          · exact h ▸ haV
          · exact h ▸ hbV)
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h
          · exact h ▸ hbV
          · exact h ▸ haV)
    · intro p hp
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨isCombinationalOn_overAlphabet
            (isCombinationalOn_iff.mpr ⟨{b}, Finset.singleton_subset_iff.mpr hbV, rfl⟩),
          mem_comb_iff.mpr ⟨V, isCombinationalOn_iff.mpr ⟨{b},
            Finset.singleton_subset_iff.mpr hbV, rfl⟩⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ haV), nil_mem_alphabetStar V⟩
      · refine ⟨isCombinationalOn_overAlphabet
            (isCombinationalOn_iff.mpr ⟨{a}, Finset.singleton_subset_iff.mpr haV, rfl⟩),
          mem_comb_iff.mpr ⟨V, isCombinationalOn_iff.mpr ⟨{a},
            Finset.singleton_subset_iff.mpr haV, rfl⟩⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨nil_mem_alphabetStar V, mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ haV)⟩
    · ext w
      constructor
      · apply extLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl ⟨1, le_refl 1, by simp⟩
          · exact Or.inr ⟨1, le_refl 1, by simp⟩
        · intro x y _ hxL hstep
          rw [extStep_iff] at hstep
          rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [p1, List.mem_singleton] at hctx; subst hctx
            rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
            · exact Or.inl ⟨n + 1, by omega, by simp [wordPow_succ]⟩
            · exfalso
              rcases hxS with ⟨u, _, c, hc, hEq⟩
              simp only [Finset.mem_singleton] at hc
              rw [hc] at hEq
              have hlast := congrArg List.getLast? hEq
              obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
              rw [Nat.add_comm 1 n', wordPow_succ_right, ← List.append_assoc] at hlast
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.some.injEq] at hlast
              exact hab hlast
          · simp only [p2, List.mem_singleton] at hctx; subst hctx
            rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
            · exfalso
              rcases hxS with ⟨u, _, c, hc, hEq⟩
              simp only [Finset.mem_singleton] at hc
              rw [hc] at hEq
              have hlast := congrArg List.getLast? hEq
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.some.injEq] at hlast
              exact hab hlast.symm
            · exact Or.inr ⟨n + 1, by omega, by rw [wordPow_succ_right]; simp⟩
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (1 + (d + 1)) ++ [b] =
                [a] ++ (wordPow [a] (1 + d) ++ [b]) ++ [] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ]
              simp
            rw [hEq]
            exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G],
              ⟨wordPow [a] (1 + d), wordPow_singleton_mem_alphabetStar haV _, b, by simp, rfl⟩,
              ([a], []), by simp [p1], rfl⟩)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : [b] ++ wordPow [a] (1 + (d + 1)) =
                [] ++ ([b] ++ wordPow [a] (1 + d)) ++ [a] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ_right]
              simp
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p2, by simp [G], ?_,
              ([], [a]), by simp [p2], rfl⟩)
            refine ⟨[b] ++ wordPow [a] d, append_mem_alphabetStar.mpr
              ⟨mem_alphabetStar.mpr (fun c hc ↦ by
                  simp only [List.mem_singleton] at hc; exact hc ▸ hbV),
                wordPow_singleton_mem_alphabetStar haV d⟩, a, by simp, ?_⟩
            rw [Nat.add_comm 1 d, wordPow_succ_right, List.append_assoc]
  · intro hCirc
    rw [mem_ec_iff] at hCirc
    rcases hCirc with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let N : ℕ := grammarMaxSize G' + 2
    let w := wordPow [a] N ++ [b]
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inl ⟨N, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = N + 1 := by simp [w, wordPow_singleton]
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hpCirc := (hValid.2 p hp).2.1
    rw [mem_circ_iff] at hpCirc
    rcases hpCirc with ⟨_, hCircOn⟩
    have hrot := (isCircularOn_iff.mp hCircOn).2
    have hxL : x ∈ L := hEq ▸ hxG
    have hb_cnt_w : w.count b = 1 := by
      simp [w, wordPow_singleton, List.count_replicate, hab]
    have hxlen : 2 ≤ x.length := by
      have hlen := congrArg List.length hwx
      have hwl : w.length = N + 1 := by simp [w, wordPow_singleton]
      simp only [List.length_append] at hlen
      omega
    have hctx2_nil : ctx.2 = [] := by
      by_contra hne
      have hlast := congrArg List.getLast? hwx
      cases hct : ctx.2 using List.reverseRecOn with
      | nil => exact hne hct
      | append_singleton ds d =>
        rw [hct] at hlast
        have hLw : w.getLast? = some b := by
          simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton]
        have hRw : (ctx.1 ++ x ++ (ds ++ [d])).getLast? = some d := by
          rw [← List.append_assoc]
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton]
        rw [hLw, hRw, Option.some.injEq] at hlast
        have hb2 : b ∈ ctx.2 := by rw [hct, hlast]; simp
        have hbx : b ∈ x := by
          rcases hxL with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
        have hcnt := congrArg (fun l ↦ l.count b) hwx
        rw [hb_cnt_w, List.count_append, List.count_append] at hcnt
        have h1 : 1 ≤ x.count b := List.count_pos_iff.mpr hbx
        have h2 : 1 ≤ ctx.2.count b := List.count_pos_iff.mpr hb2
        omega
    have hctx1_pos : 1 ≤ ctx.1.length := by
      have hlen := congrArg List.length hwx
      simp only [hctx2_nil, List.append_nil, List.length_append] at hlen
      omega
    have hlast_x : x.getLast? = some b := by
      have hlast := congrArg List.getLast? hwx
      have hLw : w.getLast? = some b := by
        simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]
      rw [hLw, hctx2_nil, List.append_nil] at hlast
      cases hx : x using List.reverseRecOn with
      | nil => simp [hx] at hxlen
      | append_singleton xs d =>
        rw [hx, ← List.append_assoc] at hlast
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton] at hlast ⊢
        exact hlast.symm
    rcases hxL with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · have hrotS : [b] ++ wordPow [a] m ∈ p.selection := hrot (wordPow [a] m) [b] hxS
      have hrotG : [b] ++ wordPow [a] m ∈ extLanguage G' := by
        rw [hEq]; exact Or.inr ⟨m, hm, rfl⟩
      have hbadL : ctx.1 ++ ([b] ++ wordPow [a] m) ++ [] ∈ L := by
        rw [← hEq]
        exact extStep_mem_extLanguage hrotG (extStep_iff.mpr ⟨p, hp, hrotS, ctx, hctx, by
          simp [hctx2_nil]⟩)
      simp only [List.append_nil] at hbadL
      have hctx1_a : ∀ c ∈ ctx.1, c = a := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hlt_w : i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hget := congrArg (fun l ↦ l[i]?) hwx
        rw [List.getElem?_eq_getElem hlt_w, List.append_assoc, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, Option.some.injEq] at hget
        have hlt_N : i < N := by
          have hlen := congrArg List.length hwx
          simp only [hctx2_nil, List.append_nil, List.length_append, w, wordPow_singleton,
            List.length_replicate] at hlen
          omega
        simp only [w, wordPow_singleton] at hget
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hget
        exact hget.symm
      rcases hbadL with ⟨r, hr, hbadEq⟩ | ⟨r, hr, hbadEq⟩
      · have hlast := congrArg List.getLast? hbadEq
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [Nat.add_comm 1 m', wordPow_succ_right, ← List.append_assoc,
          ← List.append_assoc] at hlast
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        exact hab hlast
      · have hhead := congrArg List.head? hbadEq
        cases hc1 : ctx.1 with
        | nil => simp [hc1] at hctx1_pos
        | cons d ds =>
          simp only [hc1, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have hda : d = a := hctx1_a d (by rw [hc1]; simp)
          exact hab (hda.symm.trans hhead)
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm 1 m', wordPow_succ_right, ← List.append_assoc] at hlast_x
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast_x
      exact hab hlast_x

/-! ## `{[]} ∪ {a^n c b^n | n ≥ 1} ∈ (EC COMB ∩ EC NIL) \ EC SUF` -/

theorem ec_comb_nil_not_suf {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Language α, L ∈ EC COMB ∧ L ∈ EC NIL ∧ L ∉ EC SUF := by
  classical
  let L : Language α :=
    {w : List α | w = [] ∨ ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ [c] ++ wordPow [b] n}
  let V : Finset α := {a, b, c}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hAxV : ∀ w ∈ ([[], [a, c, b]] : List (List α)), w ∈ alphabetStar V := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact nil_mem_alphabetStar V
    · exact mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [V])
  have hCtxV : ∀ ctx ∈ ([([a], [b])] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := by
    intro ctx hctx
    simp only [List.mem_singleton] at hctx; subst hctx
    exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ haV),
      mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ hbV)⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · let S : Language α := {w : List α | ∃ u ∈ alphabetStar V, ∃ x ∈ ({b} : Finset α), w = u ++ [x]}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [b])]⟩], [[], [a, c, b]]⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨isCombinationalOn_overAlphabet
          (isCombinationalOn_iff.mpr ⟨{b}, Finset.singleton_subset_iff.mpr hbV, rfl⟩),
        mem_comb_iff.mpr ⟨V, isCombinationalOn_iff.mpr ⟨{b},
          Finset.singleton_subset_iff.mpr hbV, rfl⟩⟩, hCtxV⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ L))
          (Or.inl rfl) (Or.inr ⟨1, le_refl 1, by simp⟩) (fun x hxL hxS ↦ ?_) w
        rcases hxL with rfl | ⟨n, hn, rfl⟩
        · exfalso
          rcases hxS with ⟨u, _, d, _, hEq⟩
          have := congrArg List.length hEq; simp at this
        · exact Or.inr ⟨n + 1, by omega, by
            rw [wordPow_succ, wordPow_succ_right]; simp [List.append_assoc]⟩
      · rintro (rfl | ⟨n, hn, rfl⟩)
        · exact axiom_mem_extLanguage (by simp [G])
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (1 + (d + 1)) ++ [c] ++ wordPow [b] (1 + (d + 1)) =
                [a] ++ (wordPow [a] (1 + d) ++ [c] ++ wordPow [b] (1 + d)) ++ [b] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [b])]⟩, by simp [G], ?_,
              ([a], [b]), by simp, rfl⟩)
            refine ⟨wordPow [a] (1 + d) ++ [c] ++ wordPow [b] d,
              append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar haV _,
                  mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩,
                wordPow_singleton_mem_alphabetStar hbV _⟩, b, by simp, ?_⟩
            conv_lhs =>
              rw [show wordPow [b] (1 + d) = wordPow [b] d ++ [b] by
                rw [Nat.add_comm 1 d, wordPow_succ_right]]
            simp [List.append_assoc]
  · let S : Language α := {w : List α | w ∈ alphabetStar V ∧ 1 ≤ w.length}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [b])]⟩], [[], [a, c, b]]⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), langGeLen_mem_nil V 1, hCtxV⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ L))
          (Or.inl rfl) (Or.inr ⟨1, le_refl 1, by simp⟩) (fun x hxL hxS ↦ ?_) w
        rcases hxL with rfl | ⟨n, hn, rfl⟩
        · exfalso; have := hxS.2; simp at this
        · exact Or.inr ⟨n + 1, by omega, by
            rw [wordPow_succ, wordPow_succ_right]; simp [List.append_assoc]⟩
      · rintro (rfl | ⟨n, hn, rfl⟩)
        · exact axiom_mem_extLanguage (by simp [G])
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (1 + (d + 1)) ++ [c] ++ wordPow [b] (1 + (d + 1)) =
                [a] ++ (wordPow [a] (1 + d) ++ [c] ++ wordPow [b] (1 + d)) ++ [b] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [b])]⟩, by simp [G],
              ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar haV _,
                  mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩,
                wordPow_singleton_mem_alphabetStar hbV _⟩, by simp [wordPow_singleton]; omega⟩,
              ([a], [b]), by simp, rfl⟩)
  · intro hSuf
    rw [mem_ec_iff] at hSuf
    rcases hSuf with ⟨G, hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let N : ℕ := grammarMaxSize G + 2
    let w := wordPow [a] N ++ [c] ++ wordPow [b] N
    have hwG : w ∈ extLanguage G := by rw [hEq]; exact Or.inr ⟨N, by omega, rfl⟩
    have hgt : ∀ ax ∈ G.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * N + 1 := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hpSuf := (hValid.2 p hp).2.1
    rw [mem_suf_iff] at hpSuf
    rcases hpSuf with ⟨_, hSufOn⟩
    have hnilS : [] ∈ p.selection :=
      (isSuffixClosedOn_iff.mp hSufOn).2 x [] (by simpa using hxS)
    have hnilG : [] ∈ extLanguage G := by rw [hEq]; exact Or.inl rfl
    have hbadL : ctx.1 ++ ctx.2 ∈ L := by
      rw [← hEq]
      have h := extStep_mem_extLanguage hnilG (extStep_iff.mpr ⟨p, hp, hnilS, ctx, hctx, rfl⟩)
      simpa using h
    have hctxPos : 1 ≤ (ctx.1 ++ ctx.2).length := by
      have hlen := congrArg List.length hwx
      simp only [List.length_append] at hlen ⊢
      omega
    have hxL : x ∈ L := hEq ▸ hxG
    rcases hxL with rfl | ⟨m, hm, rfl⟩
    · have hlen := congrArg List.length hwx
      have hwl : w.length = 2 * N + 1 := by simp [w, wordPow_singleton]; omega
      simp only [List.length_append, List.length_nil] at hlen
      omega
    · have hc_cnt_w : w.count c = 1 := by
        simp [w, wordPow_singleton, List.count_replicate, hac, hbc]
      have hc_cnt_x : (wordPow [a] m ++ [c] ++ wordPow [b] m).count c = 1 := by
        simp [wordPow_singleton, List.count_replicate, hac, hbc]
      have hcnt := congrArg (fun l ↦ l.count c) hwx
      rw [hc_cnt_w, List.count_append, List.count_append, hc_cnt_x] at hcnt
      have hc12 : (ctx.1 ++ ctx.2).count c = 0 := by rw [List.count_append]; omega
      rcases hbadL with hnil | ⟨r, _, hbadEq⟩
      · rw [hnil] at hctxPos; simp at hctxPos
      · have hcmem : c ∈ ctx.1 ++ ctx.2 := by rw [hbadEq]; simp
        exact (List.count_pos_iff.mpr hcmem).ne' hc12

/-! ## `{a^n b^n | n ≥ 1} ∪ {b^n | n ≥ 1} ∈ EC (SLT 1) \ EC DEF` -/

theorem ec_slt1_not_def {a b : α} (hab : a ≠ b) :
    ∃ L : Language α, L ∈ EC (SLT 1) ∧ L ∉ EC DEF := by
  classical
  let L : Language α :=
    {w : List α | (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ wordPow [b] n) ∨
                  (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [b] n)}
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  let Sab : Language α :=
    sltLanguage 1 ({[a]} : Finset (List α)) ({[a], [b]} : Finset (List α))
      ({[b]} : Finset (List α)) (∅ : Finset (List α))
  let Sb : Language α :=
    sltLanguage 1 ({[b]} : Finset (List α)) ({[b]} : Finset (List α))
      ({[b]} : Finset (List α)) (∅ : Finset (List α))
  have hSabOver : OverAlphabet V Sab := by
    apply overAlphabet_iff.mpr
    intro w hw
    by_cases hlen : w.length < 1
    · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
    · rw [mem_sltLanguage_of_ge (Nat.le_of_not_lt hlen)] at hw
      apply mem_alphabetStar.mpr
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hi0 : i = 0
      · subst hi0
        have hB : w.take 1 = [a] := by simpa using hw.1
        have h0 := congrArg (fun l ↦ l[0]?) hB
        simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_eq_getElem hi,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm ▸ haV
      · by_cases hiLast : i = w.length - 1
        · have hE : w.drop (w.length - 1) = [b] := by simpa using hw.2.2
          have h0 := congrArg (fun l ↦ l[0]?) hE
          simp only [List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          have hwi : w[i]'hi = w[w.length - 1]'(by omega) := by congr 1
          exact (hwi.trans h0).symm ▸ hbV
        · have hI := hw.2.1 i (by omega) (by omega)
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hI
          rcases hI with ha' | hb'
          · have h0 := congrArg (fun l ↦ l[0]?) ha'
            simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
              Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
              Option.some.injEq] at h0
            exact h0.symm ▸ haV
          · have h0 := congrArg (fun l ↦ l[0]?) hb'
            simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
              Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
              Option.some.injEq] at h0
            exact h0.symm ▸ hbV
  have hSbOver : OverAlphabet V Sb := by
    apply overAlphabet_iff.mpr
    intro w hw
    by_cases hlen : w.length < 1
    · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
    · rw [mem_sltLanguage_of_ge (Nat.le_of_not_lt hlen)] at hw
      apply mem_alphabetStar.mpr
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hi0 : i = 0
      · subst hi0
        have hB : w.take 1 = [b] := by simpa using hw.1
        have h0 := congrArg (fun l ↦ l[0]?) hB
        simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_eq_getElem hi,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm ▸ hbV
      · by_cases hiLast : i = w.length - 1
        · have hE : w.drop (w.length - 1) = [b] := by simpa using hw.2.2
          have h0 := congrArg (fun l ↦ l[0]?) hE
          simp only [List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem (by omega : w.length - 1 < w.length),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          have hwi : w[i]'hi = w[w.length - 1]'(by omega) := by congr 1
          exact (hwi.trans h0).symm ▸ hbV
        · have hI : (w.drop i).take 1 = [b] := by simpa using hw.2.1 i (by omega) (by omega)
          have h0 := congrArg (fun l ↦ l[0]?) hI
          simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
            Nat.add_zero, List.getElem?_eq_getElem hi, List.getElem?_cons_zero,
            Option.some.injEq] at h0
          exact h0.symm ▸ hbV
  let p1 : SelectionPair α := ⟨Sab, [([a], [b])]⟩
  let p2 : SelectionPair α := ⟨Sb, [([], [b])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b], [b]]⟩
  refine ⟨L, ?_, ?_⟩
  · refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h
          · exact h ▸ haV
          · exact h ▸ hbV)
      · exact mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ hbV)
    · intro p hp
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨hSabOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨le_refl 1, hSabOver,
            {[a]}, {[a], [b]}, {[b]}, ∅, ?_, ?_, ?_, by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ haV), rfl⟩
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;>
            exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
              simp only [List.mem_singleton] at hc; subst hc; simp [V]), rfl⟩
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbV), rfl⟩
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
              simp only [List.mem_singleton] at hc; exact hc ▸ haV),
            mem_alphabetStar.mpr (fun c hc ↦ by
              simp only [List.mem_singleton] at hc; exact hc ▸ hbV)⟩
      · refine ⟨hSbOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨le_refl 1, hSbOver,
            {[b]}, {[b]}, {[b]}, ∅, ?_, ?_, ?_, by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbV), rfl⟩
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbV), rfl⟩
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
          exact ⟨mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbV), rfl⟩
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          exact ⟨nil_mem_alphabetStar V, mem_alphabetStar.mpr (fun c hc ↦ by
            simp only [List.mem_singleton] at hc; exact hc ▸ hbV)⟩
    · ext w
      constructor
      · apply extLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl ⟨1, le_refl 1, by simp⟩
          · exact Or.inr ⟨1, le_refl 1, by simp⟩
        · intro x y _ hxL hstep
          rw [extStep_iff] at hstep
          rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [p1, List.mem_singleton] at hctx; subst hctx
            rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
            · exact Or.inl ⟨n + 1, by omega, by
                rw [wordPow_succ, wordPow_succ_right]; simp [List.append_assoc]⟩
            · exfalso
              rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)] at hxS
              have hB : (wordPow [b] n).take 1 = [a] := by simpa using hxS.1
              have htk : (wordPow [b] n).take 1 = [b] := by
                simp [wordPow_singleton, List.take_replicate, min_eq_left hn]
              exact hab (List.singleton_inj.mp (hB.symm.trans htk))
          · simp only [p2, List.mem_singleton] at hctx; subst hctx
            rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
            · exfalso
              rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)] at hxS
              have hB : (wordPow [a] n ++ wordPow [b] n).take 1 = [b] := by simpa using hxS.1
              have htk : (wordPow [a] n ++ wordPow [b] n).take 1 = [a] := by
                rw [List.take_append_of_le_length (by simp [wordPow_singleton]; omega)]
                simp [wordPow_singleton, List.take_replicate, min_eq_left hn]
              exact hab (List.singleton_inj.mp (htk.symm.trans hB))
            · exact Or.inr ⟨n + 1, by omega, by rw [wordPow_succ_right]; simp⟩
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [a] (1 + (d + 1)) ++ wordPow [b] (1 + (d + 1)) =
                [a] ++ (wordPow [a] (1 + d) ++ wordPow [b] (1 + d)) ++ [b] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G], ?_,
              ([a], [b]), by simp [p1], rfl⟩)
            rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)]
            simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.coe_insert,
              Set.mem_insert_iff]
            refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
            · rw [List.take_append_of_le_length (by simp [wordPow_singleton])]
              simp [wordPow_singleton, List.take_replicate]
            · have hlt : j < (wordPow [a] (1 + d) ++ wordPow [b] (1 + d)).length := by omega
              have h1 : ((wordPow [a] (1 + d) ++ wordPow [b] (1 + d)).drop j).take 1 =
                  [(wordPow [a] (1 + d) ++ wordPow [b] (1 + d))[j]'hlt] := by
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop, List.length_singleton]; omega
                · intro i hi _; have hi0 : i = 0 := by simp at hi; omega
                  subst hi0; simp [List.getElem_take, List.getElem_drop]
              rw [h1]
              by_cases hja : j < 1 + d
              · left; congr 1
                simp only [wordPow_singleton]
                rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
              · right; congr 1
                simp only [wordPow_singleton]
                rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            · have hidx : (wordPow [a] (1 + d) ++ wordPow [b] (1 + d)).length - 1 =
                  (wordPow [a] (1 + d) ++ wordPow [b] d).length := by
                simp [wordPow_singleton]; omega
              have hsplit : wordPow [a] (1 + d) ++ wordPow [b] (1 + d) =
                  (wordPow [a] (1 + d) ++ wordPow [b] d) ++ [b] := by
                conv_lhs =>
                  rw [show wordPow [b] (1 + d) = wordPow [b] d ++ [b] by
                    rw [Nat.add_comm 1 d, wordPow_succ_right]]
                simp [List.append_assoc]
              rw [hidx, hsplit, List.drop_left]
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G])
          | succ d ih =>
            have hEq : wordPow [b] (1 + (d + 1)) = [] ++ wordPow [b] (1 + d) ++ [b] := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ_right]; simp
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p2, by simp [G], ?_,
              ([], [b]), by simp [p2], rfl⟩)
            rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
            simp only [Finset.coe_singleton, Set.mem_singleton_iff]
            refine ⟨by simp [wordPow_singleton, List.take_replicate],
              fun j _ hj2 ↦ by
                simp only [wordPow_singleton, List.drop_replicate, List.take_replicate]
                have hmin : min 1 (1 + d - j) = 1 := by
                  simp [wordPow_singleton] at hj2; omega
                rw [hmin]; rfl,
              by simp only [wordPow_singleton, List.length_replicate, List.drop_replicate]
                 have hsub : 1 + d - (1 + d - 1) = 1 := by omega
                 rw [hsub]; rfl⟩
  · intro hDef
    rw [mem_ec_iff] at hDef
    rcases hDef with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G'.rules → ∃ (U : Finset α) (A B : Finset (List α)),
          (∀ w ∈ A, w.length < k) ∧ (∀ w ∈ B, w.length < k) ∧
          p.selection = (A : Set (List α)) ∪
            {w : List α | ∃ u ∈ alphabetStar U, ∃ d ∈ B, w = u ++ d} := by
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
    let P : ℕ := grammarMaxSize G' + K + 2
    let N : ℕ := 2 * P
    let w := wordPow [a] N ++ wordPow [b] N
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inl ⟨N, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * N := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hxL : x ∈ L := hEq ▸ hxG
    rcases hxL with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · have hmge : P ≤ m := by
        have hlen := congrArg List.length hwx
        have hwl : w.length = 2 * N := by simp [w, wordPow_singleton]; omega
        simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlen
        omega
      have hmlt : m < N := by
        have hwl : w.length = 2 * N := by simp [w, wordPow_singleton]; omega
        simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlt
        omega
      obtain ⟨U, A, B, hA, hB, hSEq⟩ := hkFn p hp
      have hkle : kFn p ≤ K := hleK p hp
      rw [hSEq] at hxS
      rcases hxS with hxA | ⟨u, huU, d, hdB, hxd⟩
      · have := hA _ (Finset.mem_coe.mp hxA)
        simp [wordPow_singleton] at this; omega
      · have hdlt : d.length < kFn p := hB d hdB
        have hdm : d.length < m := by omega
        have hbU : b ∈ U := by
          have hget := congrArg (fun l ↦ l[m]?) hxd
          have hlt_u : m < u.length := by
            have hlen := congrArg List.length hxd
            simp [wordPow_singleton] at hlen; omega
          have hlt_x : m < (wordPow [a] m ++ wordPow [b] m).length := by
            simp [wordPow_singleton]; omega
          rw [List.getElem?_append_left hlt_u, List.getElem?_eq_getElem hlt_u,
            List.getElem?_eq_getElem hlt_x] at hget
          have hxm : (wordPow [a] m ++ wordPow [b] m)[m]'hlt_x = b := by
            simp only [wordPow_singleton]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hxm, Option.some.injEq] at hget
          exact hget ▸ mem_alphabetStar.mp huU u[m] (List.getElem_mem hlt_u)
        have hd_eq : d = wordPow [b] d.length := by
          rw [wordPow_singleton]
          apply List.ext_getElem (by simp)
          intro i hi _
          have hget := congrArg (fun l ↦ l[u.length + i]?) hxd
          have hlt_x : u.length + i < (wordPow [a] m ++ wordPow [b] m).length := by
            rw [hxd]; simp; omega
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt_x] at hget
          have hu_ge_m : m ≤ u.length := by
            have hlen := congrArg List.length hxd
            simp [wordPow_singleton] at hlen; omega
          have hxi : (wordPow [a] m ++ wordPow [b] m)[u.length + i]'hlt_x = b := by
            simp only [wordPow_singleton]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          rw [hxi, Option.some.injEq] at hget
          simp [hget.symm]
        have hbmS : wordPow [b] m ∈ p.selection := by
          rw [hSEq]
          refine Or.inr ⟨wordPow [b] (m - d.length),
            wordPow_singleton_mem_alphabetStar hbU _, d, hdB, ?_⟩
          have hlen_d : (wordPow [b] d.length).length = d.length := by simp [wordPow_singleton]
          conv_rhs => rw [hd_eq]
          rw [← wordPow_add, hlen_d, Nat.sub_add_cancel (by omega)]
        have hbmG : wordPow [b] m ∈ extLanguage G' := by rw [hEq]; exact Or.inr ⟨m, hm, rfl⟩
        have hbadL : ctx.1 ++ wordPow [b] m ++ ctx.2 ∈ L := by
          rw [← hEq]
          exact extStep_mem_extLanguage hbmG (extStep_iff.mpr ⟨p, hp, hbmS, ctx, hctx, rfl⟩)
        have hca : (ctx.1 ++ wordPow [a] m ++ wordPow [b] m ++ ctx.2).count a = N := by
          have hwx' : w = ctx.1 ++ wordPow [a] m ++ wordPow [b] m ++ ctx.2 := by
            simpa [List.append_assoc] using hwx
          rw [← hwx']
          simp [w, wordPow_singleton, List.count_replicate, hab.symm]
        have hcb : (ctx.1 ++ wordPow [a] m ++ wordPow [b] m ++ ctx.2).count b = N := by
          have hwx' : w = ctx.1 ++ wordPow [a] m ++ wordPow [b] m ++ ctx.2 := by
            simpa [List.append_assoc] using hwx
          rw [← hwx']
          simp [w, wordPow_singleton, List.count_replicate, hab]
        simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_iff_eq,
          ↓reduceIte, hab, hab.symm] at hca hcb
        have hca_bad : (ctx.1 ++ wordPow [b] m ++ ctx.2).count a = N - m := by
          simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_iff_eq,
            hab.symm, ↓reduceIte]
          omega
        have hcb_bad : (ctx.1 ++ wordPow [b] m ++ ctx.2).count b = N := by
          simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_iff_eq,
            ↓reduceIte]
          omega
        rcases hbadL with ⟨r, _, hbadEq⟩ | ⟨r, _, hbadEq⟩
        · have hra : (wordPow [a] r ++ wordPow [b] r).count a = r := by
            simp [wordPow_singleton, List.count_replicate, hab.symm]
          have hrb : (wordPow [a] r ++ wordPow [b] r).count b = r := by
            simp [wordPow_singleton, List.count_replicate, hab]
          rw [hbadEq] at hca_bad hcb_bad
          omega
        · have hra : (wordPow [b] r).count a = 0 := by
            simp [wordPow_singleton, List.count_replicate, hab.symm]
          rw [hbadEq] at hca_bad
          omega
    · have hca : w.count a = N := by simp [w, wordPow_singleton, List.count_replicate, hab.symm]
      have hca2 := congrArg (fun l ↦ l.count a) hwx
      rw [hca, List.count_append, List.count_append] at hca2
      have hma : (wordPow [b] m).count a = 0 := by
        simp [wordPow_singleton, List.count_replicate, hab.symm]
      have hle1 : ctx.1.count a ≤ ctx.1.length := List.count_le_length
      have hle2 : ctx.2.count a ≤ ctx.2.length := List.count_le_length
      omega

/-! ## `L_n ∈ (EC (SLT n) ∩ EC NIL) \ EC (SLT (n - 1))` -/

/-- Witness language `L_n = {a^m b^{2n} c^m | m ≥ n} ∪ {a^{n-1} b^n c^{n-1}}` (`n ≥ 2`). -/
def langECSLTStep (a b c : α) (n : ℕ) : Language α :=
  {w : List α |
    (∃ m : ℕ, n ≤ m ∧ w = wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m) ∨
    w = wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)}

theorem mem_langECSLTStep_iff {a b c : α} {n : ℕ} {w : List α} :
    w ∈ langECSLTStep a b c n ↔
      (∃ m : ℕ, n ≤ m ∧ w = wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m) ∨
      w = wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1) :=
  Iff.rfl

theorem ec_sltn_nil_not_slt_pred {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    {n : ℕ} (hn : 2 ≤ n) :
    langECSLTStep a b c n ∈ EC (SLT n) ∧
    langECSLTStep a b c n ∈ EC NIL ∧
    langECSLTStep a b c n ∉ EC (SLT (n - 1)) := by
  classical
  let V : Finset α := {a, b, c}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  let ax1 := wordPow [a] n ++ wordPow [b] (2 * n) ++ wordPow [c] n
  let ax2 := wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)
  have hAxV : ∀ w ∈ ([ax1, ax2] : List (List α)), w ∈ alphabetStar V := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
        ⟨wordPow_singleton_mem_alphabetStar haV _, wordPow_singleton_mem_alphabetStar hbV _⟩,
        wordPow_singleton_mem_alphabetStar hcV _⟩
  have hCtxV : ∀ ctx ∈ ([([a], [c])] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := by
    intro ctx hctx
    simp only [List.mem_singleton] at hctx; subst hctx
    exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ haV),
      mem_alphabetStar.mpr (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩
  refine ⟨?_, ?_, ?_⟩
  · let S : Language α :=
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
        · have hB : w.take n = wordPow [a] n := by simpa using hw.1
          have hget := congrArg (fun l ↦ l[i]?) hB
          simp only [List.getElem?_take_of_lt hin, List.getElem?_eq_getElem hi,
            wordPow_singleton, List.getElem?_replicate, hin, ↓reduceIte,
            Option.some.injEq] at hget
          exact hget.symm ▸ haV
        · by_cases hiE : w.length - n ≤ i
          · have hE : w.drop (w.length - n) = wordPow [c] n := by simpa using hw.2.2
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
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [c])]⟩], [ax1, ax2]⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      refine ⟨hSOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨by omega, hSOver,
          {wordPow [a] n}, wordsOfLength V n, {wordPow [c] n}, ∅, ?_,
          fun _ hw ↦ mem_wordsOfLength.mp hw, ?_, by simp, rfl⟩⟩, hCtxV⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨wordPow_singleton_mem_alphabetStar haV n, by simp [wordPow_singleton]⟩
      · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨wordPow_singleton_mem_alphabetStar hcV n, by simp [wordPow_singleton]⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ langECSLTStep a b c n))
          (Or.inl ⟨n, le_refl n, rfl⟩) (Or.inr rfl) (fun x hxL hxS ↦ ?_) w
        rcases hxL with ⟨m, hm, rfl⟩ | rfl
        · exact Or.inl ⟨m + 1, by omega, by
            rw [wordPow_succ, wordPow_succ_right]; simp [List.append_assoc]⟩
        · exfalso
          rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)] at hxS
          have hB : ax2.take n = wordPow [a] n :=
            Finset.mem_singleton.mp (Finset.mem_coe.mp hxS.1)
          have hget := congrArg (fun l ↦ l[n - 1]?) hB
          rw [List.getElem?_take_of_lt (by omega : n - 1 < n)] at hget
          have hax : ax2[n - 1]? = some b := by
            simp only [ax2, wordPow_singleton]
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp),
              List.length_replicate, Nat.sub_self, List.getElem?_replicate]
            simp [show 0 < n by omega]
          rw [hax, wordPow_singleton, List.getElem?_replicate] at hget
          simp only [show n - 1 < n by omega, ↓reduceIte, Option.some.injEq] at hget
          exact hab hget.symm
      · rintro (⟨m, hm, rfl⟩ | rfl)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G, ax1])
          | succ d ih =>
            have hEq : wordPow [a] (n + (d + 1)) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + (d +
              1)) =
                [a] ++ (wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n +
                  d)) ++ [c] := by
              rw [show n + (d + 1) = (n + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            refine extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [c])]⟩, by simp [G], ?_,
              ([a], [c]), by simp, rfl⟩)
            rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton]; omega)]
            simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe,
              mem_wordsOfLength]
            have hwV : wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + d) ∈
                alphabetStar V :=
              append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar haV _,
                  wordPow_singleton_mem_alphabetStar hbV _⟩,
                wordPow_singleton_mem_alphabetStar hcV _⟩
            refine ⟨?_, fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr (fun x hx ↦
                mem_alphabetStar.mp hwV x (List.mem_of_mem_drop (List.mem_of_mem_take hx))),
              by simp only [List.length_take, List.length_drop]; omega⟩, ?_⟩
            · rw [List.append_assoc,
                List.take_append_of_le_length (by simp [wordPow_singleton])]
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
        · exact axiom_mem_extLanguage (by simp [G, ax2])
  · let S : Language α := {w : List α | w ∈ alphabetStar V ∧ 4 * n ≤ w.length}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [c])]⟩], [ax1, ax2]⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), langGeLen_mem_nil V (4 * n), hCtxV⟩
    · ext w
      constructor
      · refine extLanguage_subset_of_two_axioms_one_rule (P := (· ∈ langECSLTStep a b c n))
          (Or.inl ⟨n, le_refl n, rfl⟩) (Or.inr rfl) (fun x hxL hxS ↦ ?_) w
        rcases hxL with ⟨m, hm, rfl⟩ | rfl
        · exact Or.inl ⟨m + 1, by omega, by
            rw [wordPow_succ, wordPow_succ_right]; simp [List.append_assoc]⟩
        · exfalso; have := hxS.2; simp [wordPow_singleton] at this; omega
      · rintro (⟨m, hm, rfl⟩ | rfl)
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm
          induction d with
          | zero => exact axiom_mem_extLanguage (by simp [G, ax1])
          | succ d ih =>
            have hEq : wordPow [a] (n + (d + 1)) ++ wordPow [b] (2 * n) ++ wordPow [c] (n + (d +
              1)) =
                [a] ++ (wordPow [a] (n + d) ++ wordPow [b] (2 * n) ++ wordPow [c] (n +
                  d)) ++ [c] := by
              rw [show n + (d + 1) = (n + d) + 1 by omega, wordPow_succ, wordPow_succ_right]
              simp [List.append_assoc]
            rw [hEq]
            exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨⟨S, [([a], [c])]⟩, by simp [G],
              ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar haV _,
                  wordPow_singleton_mem_alphabetStar hbV _⟩,
                wordPow_singleton_mem_alphabetStar hcV _⟩, by simp [wordPow_singleton]; omega⟩,
              ([a], [c]), by simp, rfl⟩)
        · exact axiom_mem_extLanguage (by simp [G, ax2])
  · intro hSLT
    rw [mem_ec_iff] at hSLT
    rcases hSLT with ⟨G', hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    let M : ℕ := grammarMaxSize G' + 2 * n
    let w := wordPow [a] M ++ wordPow [b] (2 * n) ++ wordPow [c] M
    have hwG : w ∈ extLanguage G' := by rw [hEq]; exact Or.inl ⟨M, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + 2 * n := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hpSLT := (hValid.2 p hp).2.1
    rw [mem_slt_iff] at hpSLT
    rcases hpSLT with ⟨_, hOn⟩
    rcases isSLTOn_iff.mp hOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
    have hxL : x ∈ langECSLTStep a b c n := hEq ▸ hxG
    rcases hxL with ⟨m, hm, rfl⟩ | rfl
    · have hge_x : n - 1 ≤ (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).length := by
        simp [wordPow_singleton]; omega
      rw [hSEq, mem_sltLanguage_of_ge hge_x] at hxS
      have hax2S : ax2 ∈ p.selection := by
        rw [hSEq, mem_sltLanguage_of_ge (by simp [ax2, wordPow_singleton])]
        refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
        · have h1 : ax2.take (n - 1) =
              (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).take (n - 1) := by
            simp only [ax2]
            rw [List.append_assoc, List.append_assoc,
              List.take_append_of_le_length (by simp [wordPow_singleton]),
              List.take_append_of_le_length (by simp [wordPow_singleton]; omega)]
            simp [wordPow_singleton, List.take_replicate, min_eq_left (by omega : n - 1 ≤ m)]
          exact h1 ▸ hxS.1
        · have hax2len : ax2.length = 3 * n - 2 := by simp [ax2, wordPow_singleton]; omega
          have hj_lt : j + (n - 1) < 3 * n - 2 := by omega
          by_cases h1 : j < n - 1
          · have hsub : (ax2.drop j).take (n - 1) =
                ((wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).drop
                  (m - (n - 1) + j)).take (n - 1) := by
              apply List.ext_getElem
              · simp [ax2, wordPow_singleton]; omega
              · intro i hi1 hi2
                have hi_lt : i < n - 1 := by simp [ax2, wordPow_singleton] at hi1; omega
                simp only [List.getElem_take, List.getElem_drop, ax2, wordPow_singleton]
                by_cases hji : j + i < n - 1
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
            exact hxS.2.1 (m - (n - 1) + j) (by omega) (by simp [wordPow_singleton]; omega)
          · by_cases h2 : j ≤ n
            · have hsub : (ax2.drop j).take (n - 1) =
                  ((wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).drop m).take (n -
                    1) := by
                apply List.ext_getElem
                · simp [ax2, wordPow_singleton]; omega
                · intro i hi1 hi2
                  have hi_lt : i < n - 1 := by simp [ax2, wordPow_singleton] at hi1; omega
                  simp only [List.getElem_take, List.getElem_drop, ax2, wordPow_singleton]
                  rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega),
                    List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp)]
                  simp
              rw [hsub]
              exact hxS.2.1 m (by omega) (by simp [wordPow_singleton]; omega)
            · have hsub : (ax2.drop j).take (n - 1) =
                  ((wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).drop
                    (m + n + j - (n - 1))).take (n - 1) := by
                apply List.ext_getElem
                · simp [ax2, wordPow_singleton]; omega
                · intro i hi1 hi2
                  have hi_lt : i < n - 1 := by simp [ax2, wordPow_singleton] at hi1; omega
                  simp only [List.getElem_take, List.getElem_drop, ax2, wordPow_singleton]
                  by_cases hji : j + i < 2 * n - 1
                  · rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega),
                      List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega)]
                    simp
                  · rw [List.getElem_append_right (by simp; omega),
                      List.getElem_append_right (by simp; omega)]
                    simp
              rw [hsub]
              exact hxS.2.1 (m + n + j - (n - 1)) (by omega) (by simp [wordPow_singleton]; omega)
        · have h2 : ax2.drop (ax2.length - (n - 1)) =
              (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).drop
                ((wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).length - (n - 1)) := by
            have hL : ax2.drop (ax2.length - (n - 1)) = wordPow [c] (n - 1) := by
              have hidx : ax2.length - (n - 1) =
                  (wordPow [a] (n - 1) ++ wordPow [b] n).length := by
                simp [ax2, wordPow_singleton]; omega
              rw [hidx]; exact List.drop_left
            have hR : (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).drop
                ((wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).length - (n - 1)) =
                wordPow [c] (n - 1) := by
              have hsplit : wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m =
                  (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] (m - (n - 1))) ++
                    wordPow [c] (n - 1) := by
                rw [List.append_assoc (wordPow [a] m ++ wordPow [b] (2 * n)), ← wordPow_add,
                  Nat.sub_add_cancel (by omega)]
              have hidx : (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).length - (n - 1) =
                  (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] (m - (n - 1))).length := by
                simp [wordPow_singleton]; omega
              rw [hidx, hsplit, List.drop_left]
            rw [hL, hR]
          exact h2 ▸ hxS.2.2
      have hax2G : ax2 ∈ extLanguage G' := by rw [hEq]; exact Or.inr rfl
      have hbadL : ctx.1 ++ ax2 ++ ctx.2 ∈ langECSLTStep a b c n := by
        rw [← hEq]
        exact extStep_mem_extLanguage hax2G (extStep_iff.mpr ⟨p, hp, hax2S, ctx, hctx, rfl⟩)
      have hcb_w : w.count b = 2 * n := by
        simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm]
      have hcb_x : (wordPow [a] m ++ wordPow [b] (2 * n) ++ wordPow [c] m).count b = 2 * n := by
        simp [wordPow_singleton, List.count_replicate, hab, hbc.symm]
      have hcntb := congrArg (fun l ↦ l.count b) hwx
      rw [hcb_w, List.count_append, List.count_append, hcb_x] at hcntb
      have hcb_bad : (ctx.1 ++ ax2 ++ ctx.2).count b = n := by
        simp only [List.count_append, ax2, wordPow_singleton, List.count_replicate, beq_iff_eq,
          hab, hbc.symm, ↓reduceIte]
        omega
      have hlen_bad : ax2.length < (ctx.1 ++ ax2 ++ ctx.2).length := by
        have hlen := congrArg List.length hwx
        simp only [List.length_append] at hlen hlt ⊢
        omega
      rcases hbadL with ⟨r, _, hbadEq⟩ | hbadEq
      · rw [hbadEq] at hcb_bad
        have hrb : (wordPow [a] r ++ wordPow [b] (2 * n) ++ wordPow [c] r).count b = 2 * n := by
          simp [wordPow_singleton, List.count_replicate, hab, hbc.symm]
        omega
      · rw [hbadEq] at hlen_bad
        exact Nat.lt_irrefl _ hlen_bad
    · have hlen := congrArg List.length hwx
      have hwl : w.length = 2 * M + 2 * n := by simp [w, wordPow_singleton]; omega
      have haxl : (wordPow [a] (n - 1) ++ wordPow [b] n ++ wordPow [c] (n - 1)).length =
          3 * n - 2 := by simp [wordPow_singleton]; omega
      rw [hwl, List.length_append, List.length_append, haxl] at hlen
      omega

end Papers.arxiv_2208_14725
