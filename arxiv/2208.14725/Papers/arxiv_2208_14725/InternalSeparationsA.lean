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
# Internal Contextual Grammars: Lower Hierarchy Separations (Figure 3, Part A)

This module proves lower-hierarchy separations needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1117-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `ic_mon_subset_ic_comb`: `IC MON ⊆ IC COMB`.
- `ic_mon_not_fin`: `∃ L, L ∈ IC MON ∧ L ∉ IC FIN`.
- `ic_fin_comb_not_mon_not_suf`: `∃ L, L ∈ IC FIN ∧ L ∈ IC COMB ∧ L ∉ IC MON ∧ L ∉ IC SUF`.
- `ic_fin_not_circ`: `∃ L, L ∈ IC FIN ∧ L ∉ IC CIRC`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

private theorem alphabetStar_nonempty_mem_comb (U : Finset α) :
    ({w : List α | w ∈ alphabetStar U ∧ w ≠ []} : Language α) ∈ COMB := by
  classical
  refine mem_comb_iff.mpr ⟨U, isCombinationalOn_iff.mpr ⟨U, Finset.Subset.refl U, ?_⟩⟩
  ext w
  constructor
  · rintro ⟨hwU, hne⟩
    cases w using List.reverseRecOn with
    | nil => exact False.elim (hne rfl)
    | append_singleton u a =>
      have hu := append_mem_alphabetStar.mp hwU
      exact ⟨u, hu.1, a, mem_alphabetStar.mp hu.2 a (by simp), rfl⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    exact ⟨append_mem_alphabetStar.mpr ⟨hu, mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_singleton] at hz; exact hz ▸ ha)⟩,
      List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a [])⟩

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-! ## `IC MON ⊆ IC COMB` -/

/-- Every internal contextual language with monoidal selection languages can be generated using
combinational selection languages (`DasManTru12b`, Figure 3, `main.tex:1144`). -/
theorem ic_mon_subset_ic_comb : (IC (α := α) MON) ⊆ IC COMB := by
  classical
  intro L hL
  rw [mem_ic_iff] at hL
  rcases hL with ⟨G, hValid, hEq⟩
  rw [validGrammar_iff] at hValid
  have hOverG : ∀ w ∈ intLanguage G, w ∈ alphabetStar G.alphabet := by
    apply intLanguage_induction hValid.1
    intro x y _ hx hstep
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, _, ctx, hctx, rfl⟩
    rw [hxEq] at hx
    have h12 := append_mem_alphabetStar.mp hx
    have h1 := append_mem_alphabetStar.mp h12.1
    have hc := (hValid.2 p hp).2.2 ctx hctx
    exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
      ⟨append_mem_alphabetStar.mpr ⟨h1.1, hc.1⟩, h1.2⟩, hc.2⟩, h12.2⟩
  have hRuleU : ∀ p : SelectionPair α, ∃ U : Finset α,
      p ∈ G.rules → p.selection = alphabetStar U ∧ U ⊆ G.alphabet := by
    intro p
    by_cases hp : p ∈ G.rules
    · have hpMon := (hValid.2 p hp).2.1
      rw [mem_mon_iff] at hpMon
      rcases hpMon with ⟨U, hU⟩
      rcases isMonoidalOn_iff.mp hU with ⟨_, hU⟩
      have hsub : U ⊆ G.alphabet := fun a ha ↦ by
        have hmem : [a] ∈ p.selection := by
          rw [hU]; exact mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ ha)
        have hG := overAlphabet_iff.mp (hValid.2 p hp).1 [a] hmem
        exact mem_alphabetStar.mp hG a (by simp)
      exact ⟨U, fun _ ↦ ⟨hU, hsub⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hp h)⟩
  choose UFn hUFn using hRuleU
  let Snonempty (U : Finset α) : Language α := {w : List α | w ∈ alphabetStar U ∧ w ≠ []}
  let emptyCtxs : List (List α × List α) :=
    G.rules.flatMap fun p ↦ p.contexts.flatMap fun ctx ↦
      [(ctx.1 ++ ctx.2, []), ([], ctx.1 ++ ctx.2)]
  let rules1 : List (SelectionPair α) :=
    G.rules.map fun p ↦ ⟨Snonempty (UFn p), p.contexts⟩
  let ruleEmpty : SelectionPair α := ⟨Snonempty G.alphabet, emptyCtxs⟩
  let extraAxioms : List (List α) :=
    if [] ∈ G.axioms then
      G.rules.flatMap fun p ↦ p.contexts.map fun ctx ↦ ctx.1 ++ ctx.2
    else []
  let G' : ContextualGrammar α := ⟨G.alphabet, ruleEmpty :: rules1, G.axioms ++ extraAxioms⟩
  have hValid' : ValidGrammar COMB G' := by
    rw [validGrammar_iff]
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hwA | hwE
      · exact hValid.1 w hwA
      · simp only [extraAxioms] at hwE
        split_ifs at hwE with hnil
        · simp only [List.mem_flatMap, List.mem_map] at hwE
          rcases hwE with ⟨p, hp, ctx, hctx, rfl⟩
          have hc := (hValid.2 p hp).2.2 ctx hctx
          exact append_mem_alphabetStar.mpr hc
        · simp at hwE
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq1
      · refine ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), alphabetStar_nonempty_mem_comb G.alphabet,
          fun ctx hctx ↦ ?_⟩
        simp only [ruleEmpty, emptyCtxs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hctx
        rcases hctx with ⟨p, hp, c, hc, rfl | rfl⟩
        · have hcG := (hValid.2 p hp).2.2 c hc
          exact ⟨append_mem_alphabetStar.mpr hcG, nil_mem_alphabetStar G.alphabet⟩
        · have hcG := (hValid.2 p hp).2.2 c hc
          exact ⟨nil_mem_alphabetStar G.alphabet, append_mem_alphabetStar.mpr hcG⟩
      · simp only [rules1, List.mem_map] at hq1
        rcases hq1 with ⟨p, hp, rfl⟩
        obtain ⟨_, hsub⟩ := hUFn p hp
        refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun z hz ↦
            hsub (mem_alphabetStar.mp hw.1 z hz))),
          alphabetStar_nonempty_mem_comb (UFn p), (hValid.2 p hp).2.2⟩
  refine mem_ic_iff.mpr ⟨G', hValid', ?_⟩
  rw [← hEq]
  ext w
  constructor
  · apply intLanguage_induction
    · intro x hx
      rcases List.mem_append.mp hx with hxA | hxE
      · exact axiom_mem_intLanguage hxA
      · simp only [extraAxioms] at hxE
        split_ifs at hxE with hnil
        · simp only [List.mem_flatMap, List.mem_map] at hxE
          rcases hxE with ⟨p, hp, ctx, hctx, rfl⟩
          obtain ⟨hSp, _⟩ := hUFn p hp
          have h0 : [] ∈ intLanguage G := axiom_mem_intLanguage hnil
          exact intStep_mem_intLanguage h0 (intStep_iff.mpr ⟨[], [], [], rfl, p, hp,
            hSp ▸ nil_mem_alphabetStar (UFn p), ctx, hctx, by simp⟩)
        · simp at hxE
    · intro x y _ hxG hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      rcases List.mem_cons.mp hq with rfl | hq1
      · simp only [ruleEmpty, emptyCtxs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hctx
        rcases hctx with ⟨p, hp, c, hc, rfl | rfl⟩
        · obtain ⟨hSp, _⟩ := hUFn p hp
          exact intStep_mem_intLanguage hxG (intStep_iff.mpr ⟨x1, [], x2 ++ x3,
            by simpa [List.append_assoc] using hxEq, p, hp, hSp ▸ nil_mem_alphabetStar (UFn p),
            c, hc, by simp [List.append_assoc]⟩)
        · obtain ⟨hSp, _⟩ := hUFn p hp
          exact intStep_mem_intLanguage hxG (intStep_iff.mpr ⟨x1 ++ x2, [], x3,
            by simpa [List.append_assoc] using hxEq, p, hp, hSp ▸ nil_mem_alphabetStar (UFn p),
            c, hc, by simp [List.append_assoc]⟩)
      · simp only [rules1, List.mem_map] at hq1
        rcases hq1 with ⟨p, hp, rfl⟩
        obtain ⟨hSp, _⟩ := hUFn p hp
        exact intStep_mem_intLanguage hxG (intStep_iff.mpr ⟨x1, x2, x3, hxEq, p, hp,
          hSp ▸ hx2S.1, ctx, hctx, rfl⟩)
  · apply intLanguage_induction
    · intro x hx
      exact axiom_mem_intLanguage (List.mem_append_left _ hx)
    · intro x y hxG hxG' hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, rfl⟩
      by_cases hx2nil : x2 = []
      · subst hx2nil
        by_cases hxnil : x = []
        · have h0 : x1 ++ [] ++ x3 = [] := hxEq.symm.trans hxnil
          simp only [List.append_nil, List.append_eq_nil_iff] at h0
          rcases h0 with ⟨rfl, rfl⟩
          have hnilAx : [] ∈ G.axioms := by
            -- If `[] ∈ intLanguage G`, since every step only increases length, `[] ∈ G.axioms`.
            have hAux : ∀ z ∈ intLanguage G, z = [] → [] ∈ G.axioms := by
              apply intLanguage_induction
              · intro a ha h0; exact h0 ▸ ha
              · intro u v _ ih hst hv0
                rw [intStep_iff] at hst
                rcases hst with ⟨u1, u2, u3, huEq, _, _, _, c, _, hvc⟩
                have hl := congrArg List.length (hv0.symm.trans hvc)
                simp only [List.length_nil, List.length_append] at hl
                have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by
                  rw [huEq]; simp only [List.length_append]; omega)
                exact ih hu0
            exact hAux x hxG hxnil
          have hmem : ctx.1 ++ ctx.2 ∈ extraAxioms := by
            simp only [extraAxioms, hnilAx, ↓reduceIte, List.mem_flatMap, List.mem_map]
            exact ⟨p, hp, ctx, hctx, rfl⟩
          simpa using axiom_mem_intLanguage (G := G') (List.mem_append_right G.axioms hmem)
        · by_cases hx1nil : x1 = []
          · subst hx1nil
            have hx3ne : x3 ≠ [] := fun h3 ↦ hxnil (by simpa [h3] using hxEq)
            have hx3U : x3 ∈ alphabetStar G.alphabet := by
              have := hOverG x hxG; simpa [hxEq] using this
            have hctxIn : (ctx.1 ++ ctx.2, []) ∈ ruleEmpty.contexts := by
              simp only [ruleEmpty, emptyCtxs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false]
              exact ⟨p, hp, ctx, hctx, Or.inl rfl⟩
            have hres := intStep_mem_intLanguage hxG' (intStep_iff.mpr ⟨[], x3, [],
              by simpa using hxEq, ruleEmpty, by simp [G'], ⟨hx3U, hx3ne⟩,
              (ctx.1 ++ ctx.2, []), hctxIn, rfl⟩)
            simpa [List.append_assoc] using hres
          · have hx1U : x1 ∈ alphabetStar G.alphabet := by
              have h := hOverG x hxG; rw [hxEq] at h
              exact (append_mem_alphabetStar.mp (append_mem_alphabetStar.mp h).1).1
            have hctxIn : ([], ctx.1 ++ ctx.2) ∈ ruleEmpty.contexts := by
              simp only [ruleEmpty, emptyCtxs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false]
              exact ⟨p, hp, ctx, hctx, Or.inr rfl⟩
            have hres := intStep_mem_intLanguage hxG' (intStep_iff.mpr ⟨[], x1, x3,
              by simpa using hxEq, ruleEmpty, by simp [G'], ⟨hx1U, hx1nil⟩,
              ([], ctx.1 ++ ctx.2), hctxIn, rfl⟩)
            simpa [List.append_assoc] using hres
      · obtain ⟨hSp, _⟩ := hUFn p hp
        have hqIn : ⟨Snonempty (UFn p), p.contexts⟩ ∈ G'.rules :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact intStep_mem_intLanguage hxG' (intStep_iff.mpr ⟨x1, x2, x3, hxEq,
          ⟨Snonempty (UFn p), p.contexts⟩, hqIn, ⟨hSp ▸ hx2S, hx2nil⟩, ctx, hctx, rfl⟩)

/-! ## `IC MON \ IC FIN ≠ ∅` -/

/-- There exists a language in `IC MON \ IC FIN`
(`DasManTru12b`, Figure 3, `main.tex:1143-1145`). -/
theorem ic_mon_not_fin {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ L : Language α, L ∈ IC MON ∧ L ∉ IC FIN := by
  classical
  let V : Finset α := {a, b, c, d}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  let p1 : SelectionPair α := ⟨alphabetStar ({b} : Finset α), [([a], [c])]⟩
  let p2 : SelectionPair α := ⟨alphabetStar ({c} : Finset α), [([b], [d])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[]]⟩
  have hValid : ValidGrammar MON G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ by
        simp only [G, List.mem_singleton] at hw; subst hw; exact nil_mem_alphabetStar V,
      fun q hq ↦ ?_⟩
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun z hz ↦
          (Finset.mem_singleton.mp (mem_alphabetStar.mp hw z hz)) ▸ hbV)),
        mem_mon_iff.mpr ⟨{b}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty b, rfl⟩⟩,
        fun ctx hctx ↦ ?_⟩
      simp only [p1, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ haV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV)⟩
    · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun z hz ↦
          (Finset.mem_singleton.mp (mem_alphabetStar.mp hw z hz)) ▸ hcV)),
        mem_mon_iff.mpr ⟨{c}, isMonoidalOn_iff.mpr ⟨Finset.singleton_nonempty c, rfl⟩⟩,
        fun ctx hctx ↦ ?_⟩
      simp only [p2, List.mem_singleton] at hctx; subst hctx
      exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
        mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hdV)⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  have hInv : ∀ w ∈ intLanguage G, w.count a = w.count c ∧ w.count b = w.count d := by
    apply intLanguage_induction
    · intro x hx; simp only [G, List.mem_singleton] at hx; subst hx; simp
    · intro x y _ hxI hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, _, ctx, hctx, rfl⟩
      have hcnt : ∀ z : α, (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
          x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq; simp only [List.count_append] at h1 ⊢; omega
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [p1, List.mem_singleton] at hctx; subst hctx
        rw [hcnt a, hcnt c, hcnt b, hcnt d]
        refine ⟨by simp [hac, hac.symm]; omega, by simp [hab, hbc.symm, had, hcd]; omega⟩
      · simp only [p2, List.mem_singleton] at hctx; subst hctx
        rw [hcnt a, hcnt c, hcnt b, hcnt d]
        refine ⟨by simp [hab.symm, had.symm, hbc, hcd.symm]; omega,
          by simp [hbd, hbd.symm]; omega⟩
  intro hFin
  rw [mem_ic_iff] at hFin
  rcases hFin with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  have hK : ∀ p : SelectionPair α, ∃ k : ℕ, p ∈ G'.rules → ∀ u ∈ p.selection, u.length < k := by
    intro p
    by_cases hp : p ∈ G'.rules
    · obtain ⟨_, hOn⟩ := mem_fin_iff.mp (hValid'.2 p hp).2.1
      have hfin := (isFiniteOn_iff.mp hOn).2
      let F := hfin.toFinset
      refine ⟨F.sup List.length + 1, fun _ u hu ↦ Nat.lt_succ_of_le
        (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu))⟩
    · exact ⟨1, fun h ↦ False.elim (hp h)⟩
  choose kFn hkFn using hK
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
  let M : ℕ := grammarMaxSize G' + K + 5
  let w : List α := wordPow [a] M ++ wordPow [b] M ++ wordPow [c] M ++ wordPow [d] M
  have hwG : w ∈ intLanguage G := by
    have hbd_mem : ∀ n : ℕ, wordPow [b] n ++ wordPow [d] n ∈ intLanguage G := by
      intro n
      induction n with
      | zero => exact axiom_mem_intLanguage (by simp [G, wordPow_zero])
      | succ n ih =>
        have hrew : wordPow [b] (n + 1) ++ wordPow [d] (n + 1) =
            wordPow [b] n ++ [b] ++ [] ++ [d] ++ wordPow [d] n := by
          rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
        rw [hrew]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [b] n, [], wordPow [d] n,
          by simp, p2, by simp [G], nil_mem_alphabetStar _, ([b], [d]), by simp [p2], rfl⟩)
    have hall : ∀ n : ℕ,
        wordPow [a] n ++ wordPow [b] M ++ wordPow [c] n ++ wordPow [d] M ∈ intLanguage G := by
      intro n
      induction n with
      | zero => simpa [wordPow_zero] using hbd_mem M
      | succ n ih =>
        have hrew : wordPow [a] (n + 1) ++ wordPow [b] M ++ wordPow [c] (n + 1) ++ wordPow [d] M =
            wordPow [a] n ++ [a] ++ wordPow [b] M ++ [c] ++ (wordPow [c] n ++ wordPow [d] M) := by
          rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
        rw [hrew]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] n, wordPow [b] M,
          wordPow [c] n ++ wordPow [d] M, by simp [List.append_assoc], p1, by simp [G],
          wordPow_singleton_mem_alphabetStar (Finset.mem_singleton_self b) M,
          ([a], [c]), by simp [p1], rfl⟩)
    exact hall M
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hwG
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 4 * M := by
      simp only [w, List.length_append, wordPow_singleton, List.length_replicate]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hctxLen := context_length_le_grammarMaxSize hp hctx
  have hx2lt : x2.length < K := lt_of_lt_of_le (hkFn p hp x2 hx2S) (hleK p hp)
  have hxI := hInv x (hEq' ▸ hxG')
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = M := by
    simp [w, wordPow_singleton, List.count_replicate, hab.symm, hac.symm, had.symm]
  have hcb_w : w.count b = M := by
    simp [w, wordPow_singleton, List.count_replicate, hab, hbc.symm, hbd.symm]
  have hcc_w : w.count c = M := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hbc, hcd.symm]
  have hcd_w : w.count d = M := by
    simp [w, wordPow_singleton, List.count_replicate, had, hbd, hcd]
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then a else if i < 2 * M then b else if i < 3 * M then c else d := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i < 2 * M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; simp [h1, h2]
      · by_cases h3 : i < 3 * M
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2, h3]
  have hspan : ∀ {z1 z2 : α}, z1 ∈ ctx.1 ++ ctx.2 → z2 ∈ ctx.1 ++ ctx.2 →
      (∀ i (hi : i < w.length), w[i]'hi = z1 → i < M) →
      (∀ j (hj : j < w.length), w[j]'hj = z2 → 2 * M ≤ j) → False := by
    intro z1 z2 hz1 hz2 hlo hhi
    have hidx : ∀ {z : α}, z ∈ ctx.1 ++ ctx.2 →
        ∃ t : ℕ, ∃ ht : t < w.length, w[t]'ht = z ∧
          x1.length ≤ t ∧ t < (x1 ++ ctx.1 ++ x2 ++ ctx.2).length := by
      intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h1
        have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        refine ⟨x1.length + i, hltw, ?_, by omega, by simp only [List.length_append]; omega⟩
        have hg := congrArg (fun l ↦ l[x1.length + i]?)
          (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        exact hg.trans hiEq
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h2
        have hltw : (x1 ++ ctx.1 ++ x2).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        refine ⟨(x1 ++ ctx.1 ++ x2).length + i, hltw, ?_, by simp only [List.length_append]; omega,
          by simp only [List.length_append]; omega⟩
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + i]?)
          (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        exact hg.trans hiEq
    obtain ⟨t1, ht1, hw1, hlo1, _⟩ := hidx hz1
    obtain ⟨t2, ht2, hw2, _, hhi2⟩ := hidx hz2
    have := hlo t1 ht1 hw1
    have := hhi t2 ht2 hw2
    simp only [List.length_append] at hhi2
    omega
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
  have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
  simp only [w, List.mem_append, wordPow_singleton, List.mem_replicate] at hzw
  have hloc_a : ∀ i (hi : i < w.length), w[i]'hi = a → i < M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · omega
    · exact False.elim (hab hwi.symm)
    · exact False.elim (hac hwi.symm)
    · exact False.elim (had hwi.symm)
  have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → 2 * M ≤ i := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (hac hwi)
    · exact False.elim (hbc hwi)
    · omega
    · omega
  have hloc_b : ∀ i (hi : i < w.length), w[i]'hi = b → i < 2 * M := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · omega
    · omega
    · exact False.elim (hbc hwi.symm)
    · exact False.elim (hbd hwi.symm)
  have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → 3 * M ≤ i := fun i hi hwi ↦ by
    rw [hw_get] at hwi; split_ifs at hwi
    · exact False.elim (had hwi)
    · exact False.elim (hbd hwi)
    · exact False.elim (hcd hwi)
    · omega
  have hspan_bd : b ∈ ctx.1 ++ ctx.2 → d ∈ ctx.1 ++ ctx.2 → False := fun hb hd ↦ by
    have hidx : ∀ {u : α}, u ∈ ctx.1 ++ ctx.2 →
        ∃ t : ℕ, ∃ ht : t < w.length, w[t]'ht = u ∧
          x1.length ≤ t ∧ t < (x1 ++ ctx.1 ++ x2 ++ ctx.2).length := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h1
        have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
        refine ⟨x1.length + i, hltw, ?_, by omega, by simp only [List.length_append]; omega⟩
        have hg := congrArg (fun l ↦ l[x1.length + i]?)
          (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        exact hg.trans hiEq
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp h2
        have hltw : (x1 ++ ctx.1 ++ x2).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        refine ⟨(x1 ++ ctx.1 ++ x2).length + i, hltw, ?_, by simp only [List.length_append]; omega,
          by simp only [List.length_append]; omega⟩
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + i]?)
          (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        exact hg.trans hiEq
    obtain ⟨t1, ht1, hw1, hlo1, _⟩ := hidx hb
    obtain ⟨t2, ht2, hw2, _, hhi2⟩ := hidx hd
    have := hloc_b t1 ht1 hw1
    have := hloc_d t2 ht2 hw2
    simp only [List.length_append] at hhi2; omega
  rcases hzw with ((⟨_, hza⟩ | ⟨_, hzb⟩) | ⟨_, hzc⟩) | ⟨_, hzd⟩
  · rw [hza] at hz
    have hcIn : c ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt c; omega)
    exact hspan hz hcIn hloc_a hloc_c
  · rw [hzb] at hz
    have hdIn : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt b; have := hcnt d; omega)
    exact hspan_bd hz hdIn
  · rw [hzc] at hz
    have haIn : a ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt c; omega)
    exact hspan haIn hz hloc_a hloc_c
  · rw [hzd] at hz
    have hbIn : b ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      have h1 := List.count_pos_iff.mpr hz
      rw [List.count_append] at h1 ⊢; have := hcnt b; have := hcnt d; omega)
    exact hspan_bd hbIn hz

/-! ## `(IC FIN ∩ IC COMB) \ (IC MON ∪ IC SUF) ≠ ∅` -/

/-- `{[]} ∪ {a^n c b^n | n ≥ 1} ∈ (IC FIN ∩ IC COMB) \ (IC MON ∪ IC SUF)`
(`DasManTru12b`, Figure 3, `main.tex:1037, 1144-1146`). -/
theorem ic_fin_comb_not_mon_not_suf {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Language α, L ∈ IC FIN ∧ L ∈ IC COMB ∧ L ∉ IC MON ∧ L ∉ IC SUF := by
  classical
  let L : Language α :=
    {w : List α | w = [] ∨ ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ [c] ++ wordPow [b] n}
  let V : Finset α := {a, b, c}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hAxV : ∀ w ∈ ([[], [a, c, b]] : List (List α)), w ∈ alphabetStar V := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact nil_mem_alphabetStar V
    · exact mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp [V])
  have hCtxV : ∀ ctx ∈ ([([a], [b])] : List (List α × List α)),
      ctx.1 ∈ alphabetStar V ∧ ctx.2 ∈ alphabetStar V := fun ctx hctx ↦ by
    simp only [List.mem_singleton] at hctx; subst hctx
    exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_singleton] at hz; exact hz ▸ haV),
      mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩
  have hNotNilSel : ∀ {X : Set (Language α)},
      (∀ S ∈ X, ∀ w ∈ S, [] ∈ S) → L ∉ IC X := by
    intro X hEmpty hMem
    rw [mem_ic_iff] at hMem
    rcases hMem with ⟨G', hValid', hEq'⟩
    rw [validGrammar_iff] at hValid'
    let M : ℕ := grammarMaxSize G' + 2
    let w : List α := wordPow [a] M ++ [c] ++ wordPow [b] M
    have hwG : w ∈ intLanguage G' := hEq'.symm ▸ Or.inr ⟨M, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M + 1 := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hnilS : [] ∈ p.selection := hEmpty p.selection (hValid'.2 p hp).2.1 x2 hx2S
    have hnilG : [] ∈ intLanguage G' := hEq'.symm ▸ Or.inl rfl
    have hbad : ctx.1 ++ ctx.2 ∈ L := by
      rw [← hEq']
      simpa using intStep_mem_intLanguage hnilG (intStep_iff.mpr ⟨[], [], [], rfl, p, hp, hnilS,
        ctx, hctx, rfl⟩)
    have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
      have h1 := congrArg List.length hwx
      have h2 := congrArg List.length hxEq
      simp only [List.length_append] at h1 h2 ⊢; omega
    rcases hEq' ▸ hxG' with rfl | ⟨m, _, rfl⟩
    · have h1 := congrArg List.length hwx
      have h2 := congrArg List.length hxEq
      have hwl : w.length = 2 * M + 1 := by simp [w, wordPow_singleton]; omega
      simp only [List.length_append, List.length_nil] at h1 h2; omega
    · have hcw : w.count c = 1 := by simp [w, wordPow_singleton, List.count_replicate, hac, hbc]
      have hcx : (wordPow [a] m ++ [c] ++ wordPow [b] m).count c = 1 := by
        simp [wordPow_singleton, List.count_replicate, hac, hbc]
      have h1 := congrArg (List.count c) hwx
      have h2 := congrArg (List.count c) hxEq
      rw [hcw] at h1; rw [hcx] at h2
      simp only [List.count_append] at h1 h2
      have hc0 : (ctx.1 ++ ctx.2).count c = 0 := by rw [List.count_append]; omega
      rcases hbad with hnil | ⟨r, _, hbadEq⟩
      · rw [hnil] at hpos; simp at hpos
      · have hcm : c ∈ ctx.1 ++ ctx.2 := by rw [hbadEq]; simp
        exact (List.count_pos_iff.mpr hcm).ne' hc0
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · -- `L ∈ IC FIN`
    let G : ContextualGrammar α := ⟨V, [⟨{[c]}, [([a], [b])]⟩], [[], [a, c, b]]⟩
    refine mem_ic_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      have hOver : OverAlphabet V ({[c]} : Language α) := overAlphabet_iff.mpr (fun w hw ↦ by
        have hwc : w = [c] := hw; subst hwc
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_singleton] at hz; exact hz ▸ hcV))
      exact ⟨hOver, mem_fin_iff.mpr ⟨V, isFiniteOn_iff.mpr
        ⟨hOver, Set.finite_singleton [c]⟩⟩, hCtxV⟩
    · ext w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨1, le_refl 1, by simp⟩
        · intro x y _ hxL hstep
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hq; subst hq
          simp only [List.mem_singleton] at hctx; subst hctx
          have hx2c : x2 = [c] := hx2S; subst hx2c
          rcases hxL with rfl | ⟨n, hn, rfl⟩
          · have := congrArg List.length hxEq; simp at this
          · have hcx1 : c ∉ x1 := by
              have h1 := congrArg (List.count c) hxEq
              simp [wordPow_singleton, List.count_replicate, hac, hbc] at h1
              exact List.count_eq_zero.mp (by omega)
            have hx1_eq : x1 = wordPow [a] n := by
              have h1 := congrArg (List.takeWhile (· ≠ c)) hxEq
              have hL : (wordPow [a] n ++ [c] ++ wordPow [b] n).takeWhile (· ≠ c) =
                  wordPow [a] n := by
                rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
                  simp only [wordPow_singleton, List.mem_replicate] at hz; simp [hz.2, hac])]
                simp
              have hR : (x1 ++ [c] ++ x3).takeWhile (· ≠ c) = x1 := by
                rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
                  simp only [decide_eq_true_eq]; exact fun h ↦ hcx1 (h ▸ hz))]
                simp
              rw [hL, hR] at h1; exact h1.symm
            subst hx1_eq
            have hx3_eq : x3 = wordPow [b] n := by
              have h1 : (wordPow [a] n ++ [c]) ++ wordPow [b] n =
                  (wordPow [a] n ++ [c]) ++ x3 := hxEq
              exact (List.append_cancel_left h1).symm
            subst hx3_eq
            exact Or.inr ⟨n + 1, by omega, by
              rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]⟩
      · rintro (rfl | ⟨n, hn, rfl⟩)
        · exact axiom_mem_intLanguage (by simp [G])
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_intLanguage (by simp [G])
          | succ d ih =>
            have hrew : wordPow [a] (1 + (d + 1)) ++ [c] ++ wordPow [b] (1 + (d + 1)) =
                wordPow [a] (1 + d) ++ [a] ++ [c] ++ [b] ++ wordPow [b] (1 + d) := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ_right, wordPow_succ]
              simp [List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] (1 + d), [c],
              wordPow [b] (1 + d), rfl, ⟨{[c]}, [([a], [b])]⟩, by simp [G], rfl, ([a], [b]),
              by simp, rfl⟩)
  · -- `L ∈ IC COMB`
    let S : Language α := {w : List α | ∃ u ∈ alphabetStar V, ∃ x ∈ ({c} : Finset α), w = u ++ [x]}
    let G : ContextualGrammar α := ⟨V, [⟨S, [([a], [b])]⟩], [[], [a, c, b]]⟩
    refine mem_ic_iff.mpr ⟨G, validGrammar_iff.mpr ⟨hAxV, fun p hp ↦ ?_⟩, ?_⟩
    · simp only [G, List.mem_singleton] at hp; subst hp
      exact ⟨isCombinationalOn_overAlphabet
          (isCombinationalOn_iff.mpr ⟨{c}, Finset.singleton_subset_iff.mpr hcV, rfl⟩),
        mem_comb_iff.mpr ⟨V, isCombinationalOn_iff.mpr ⟨{c},
          Finset.singleton_subset_iff.mpr hcV, rfl⟩⟩, hCtxV⟩
    · ext w
      constructor
      · apply intLanguage_induction
        · intro x hx
          simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨1, le_refl 1, by simp⟩
        · intro x y _ hxL hstep
          rw [intStep_iff] at hstep
          rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
          simp only [G, List.mem_singleton] at hq; subst hq
          simp only [List.mem_singleton] at hctx; subst hctx
          rcases hx2S with ⟨u, _, e, he, rfl⟩
          have hec : e = c := Finset.mem_singleton.mp he
          rw [hec] at hxEq ⊢
          clear hec he e
          rcases hxL with rfl | ⟨n, hn, rfl⟩
          · have := congrArg List.length hxEq; simp at this
          · have hcx : c ∉ x1 ++ u := by
              have h1 := congrArg (List.count c) hxEq
              simp only [List.count_append, List.count_singleton, wordPow_singleton,
                List.count_replicate, beq_self_eq_true, beq_iff_eq, hac, hbc, ↓reduceIte] at h1
              exact List.count_eq_zero.mp (by rw [List.count_append]; omega)
            have hxu_eq : x1 ++ u = wordPow [a] n := by
              have h1 := congrArg (List.takeWhile (· ≠ c))
                (show wordPow [a] n ++ [c] ++ wordPow [b] n = (x1 ++ u) ++ [c] ++ x3 by
                  simpa [List.append_assoc] using hxEq)
              have hL : (wordPow [a] n ++ [c] ++ wordPow [b] n).takeWhile (· ≠ c) =
                  wordPow [a] n := by
                rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
                  simp only [wordPow_singleton, List.mem_replicate] at hz; simp [hz.2, hac])]
                simp
              have hR : ((x1 ++ u) ++ [c] ++ x3).takeWhile (· ≠ c) = x1 ++ u := by
                rw [List.append_assoc, List.takeWhile_append_of_pos (fun z hz ↦ by
                  simp only [decide_eq_true_eq]; exact fun h ↦ hcx (h ▸ hz))]
                simp
              rw [hL, hR] at h1; exact h1.symm
            have hx3_eq : x3 = wordPow [b] n := by
              have h1 : (wordPow [a] n ++ [c]) ++ wordPow [b] n =
                  (wordPow [a] n ++ [c]) ++ x3 := by
                have h2 : x1 ++ (u ++ [c]) ++ x3 = ((x1 ++ u) ++ [c]) ++ x3 := by
                  simp [List.append_assoc]
                rw [h2, hxu_eq] at hxEq; exact hxEq
              exact (List.append_cancel_left h1).symm
            subst hx3_eq
            have h1u : x1 ++ [a] ++ u = wordPow [a] (n + 1) := by
              have ha1 : ∀ z ∈ x1 ++ u, z = a := fun z hz ↦ by
                rw [hxu_eq, wordPow_singleton] at hz; exact (List.mem_replicate.mp hz).2
              have hlen : (x1 ++ [a] ++ u).length = n + 1 := by
                have := congrArg List.length hxu_eq
                simp only [List.length_append, List.length_singleton, wordPow_singleton,
                  List.length_replicate] at this ⊢; omega
              rw [wordPow_singleton]
              exact List.eq_replicate_iff.mpr ⟨hlen, fun z hz ↦ by
                simp only [List.mem_append, List.mem_singleton] at hz
                rcases hz with (h | rfl) | h
                · exact ha1 z (List.mem_append_left u h)
                · rfl
                · exact ha1 z (List.mem_append_right x1 h)⟩
            refine Or.inr ⟨n + 1, by omega, ?_⟩
            calc x1 ++ [a] ++ (u ++ [c]) ++ [b] ++ wordPow [b] n
                = (x1 ++ [a] ++ u) ++ [c] ++ ([b] ++ wordPow [b] n) := by simp [List.append_assoc]
              _ = wordPow [a] (n + 1) ++ [c] ++ wordPow [b] (n + 1) := by rw [h1u, ← wordPow_succ]
      · rintro (rfl | ⟨n, hn, rfl⟩)
        · exact axiom_mem_intLanguage (by simp [G])
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          clear hn
          induction d with
          | zero => exact axiom_mem_intLanguage (by simp [G])
          | succ d ih =>
            have hrew : wordPow [a] (1 + (d + 1)) ++ [c] ++ wordPow [b] (1 + (d + 1)) =
                wordPow [a] (1 + d) ++ [a] ++ [c] ++ [b] ++ wordPow [b] (1 + d) := by
              rw [show 1 + (d + 1) = (1 + d) + 1 by omega, wordPow_succ_right, wordPow_succ]
              simp [List.append_assoc]
            rw [hrew]
            exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] (1 + d), [c],
              wordPow [b] (1 + d), rfl, ⟨S, [([a], [b])]⟩, by simp [G],
              ⟨[], nil_mem_alphabetStar V, c, by simp, rfl⟩, ([a], [b]), by simp, rfl⟩)
  · exact hNotNilSel (fun S hS _ _ ↦ by
      obtain ⟨U, hU⟩ := mem_mon_iff.mp hS
      rw [(isMonoidalOn_iff.mp hU).2]; exact nil_mem_alphabetStar U)
  · exact hNotNilSel (fun S hS w hw ↦ by
      obtain ⟨U, hU⟩ := mem_suf_iff.mp hS
      exact (isSuffixClosedOn_iff.mp hU).2 w [] (by simpa using hw))

/-! ## `IC FIN \ IC CIRC ≠ ∅` -/

/-- `{a^n b^n | n ≥ 1} ∪ {b^n a^n | n ≥ 1} ∈ IC FIN \ IC CIRC`
(`DasManTru12b`, Figure 3, `main.tex:1143, 1155`). -/
theorem ic_fin_not_circ {a b : α} (hab : a ≠ b) :
    ∃ L : Language α, L ∈ IC FIN ∧ L ∉ IC CIRC := by
  classical
  let L : Language α :=
    {w : List α | (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] n ++ wordPow [b] n) ∨
                  (∃ n : ℕ, 1 ≤ n ∧ w = wordPow [b] n ++ wordPow [a] n)}
  let V : Finset α := {a, b}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  let p1 : SelectionPair α := ⟨{[a, b]}, [([a], [b])]⟩
  let p2 : SelectionPair α := ⟨{[b, a]}, [([b], [a])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2], [[a, b], [b, a]]⟩
  have hNoBA : ∀ u v : α, u ≠ v → ∀ n : ℕ, ∀ x1 x3 : List α,
      wordPow [u] n ++ wordPow [v] n = x1 ++ [v, u] ++ x3 → False := by
    intro u v huv n x1 x3 hEq
    have hlt1 : x1.length < (wordPow [u] n ++ wordPow [v] n).length := by
      rw [hEq]; simp
    have hlt2 : x1.length + 1 < (wordPow [u] n ++ wordPow [v] n).length := by
      rw [hEq]; simp
    have hB : (wordPow [u] n ++ wordPow [v] n)[x1.length]'hlt1 = v := by
      have hg := congrArg (fun l ↦ l[x1.length]?) (show _ = x1 ++ ([v, u] ++ x3) by
        simpa [List.append_assoc] using hEq)
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    have hA : (wordPow [u] n ++ wordPow [v] n)[x1.length + 1]'hlt2 = u := by
      have hg := congrArg (fun l ↦ l[x1.length + 1]?) (show _ = x1 ++ ([v, u] ++ x3) by
        simpa [List.append_assoc] using hEq)
      rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_succ _),
        show x1.length + 1 - x1.length = 1 by omega, List.cons_append, List.cons_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
      exact hg
    by_cases hlt : x1.length < n
    · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega)] at hB
      simp only [wordPow_singleton, List.getElem_replicate] at hB
      exact huv hB
    · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hA
      simp only [wordPow_singleton, List.getElem_replicate] at hA
      exact huv hA.symm
  refine ⟨L, ?_, ?_⟩
  · have hValid : ValidGrammar FIN G := by
      rw [validGrammar_iff]
      refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
      · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          exact mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> first | exact haV | exact hbV)
      · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have hO : OverAlphabet V ({[a, b]} : Language α) := overAlphabet_iff.mpr (fun w hw ↦ by
            have h : w = [a, b] := hw; subst h
            exact mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> first | exact haV | exact hbV))
          refine ⟨hO, mem_fin_iff.mpr ⟨V, isFiniteOn_iff.mpr ⟨hO, Set.finite_singleton _⟩⟩,
            fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ haV),
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩
        · have hO : OverAlphabet V ({[b, a]} : Language α) := overAlphabet_iff.mpr (fun w hw ↦ by
            have h : w = [b, a] := hw; subst h
            exact mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> first | exact haV | exact hbV))
          refine ⟨hO, mem_fin_iff.mpr ⟨V, isFiniteOn_iff.mpr ⟨hO, Set.finite_singleton _⟩⟩,
            fun ctx hctx ↦ ?_⟩
          simp only [p2, List.mem_singleton] at hctx; subst hctx
          exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
            mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_singleton] at hz; exact hz ▸ haV)⟩
    refine mem_ic_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply intLanguage_induction
      · intro x hx
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨1, le_refl 1, by simp⟩
        · exact Or.inr ⟨1, le_refl 1, by simp⟩
      · intro x y _ hxL hstep
        rw [intStep_iff] at hstep
        rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp only [p1, List.mem_singleton] at hctx; subst hctx
          have hx2ab : x2 = [a, b] := hx2S; subst hx2ab
          rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
          · have hlen1 : x1.length = n - 1 := by
              by_contra hne
              rcases Nat.lt_or_gt.mp hne with hlt | hgt
              · have hB := congrArg (fun l ↦ l[x1.length + 1]?)
                  (show _ = x1 ++ ([a, b] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_append_right (Nat.le_succ _),
                  show x1.length + 1 - x1.length = 1 by omega, List.cons_append, List.cons_append,
                  List.getElem?_cons_succ, List.getElem?_cons_zero,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  wordPow_singleton, List.getElem?_replicate] at hB
                simp only [show x1.length + 1 < n by omega, ↓reduceIte, Option.some.injEq] at hB
                exact hab hB
              · have hlt_w : x1.length < (wordPow [a] n ++ wordPow [b] n).length := by
                  rw [hxEq]; simp
                have hA := congrArg (fun l ↦ l[x1.length]?)
                  (show _ = x1 ++ ([a, b] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.cons_append,
                  List.getElem?_cons_zero,
                  List.getElem?_append_right (by simp [wordPow_singleton]; omega)] at hA
                simp only [wordPow_singleton, List.length_replicate, List.getElem?_replicate,
                  show x1.length - n < n by
                    simp [wordPow_singleton] at hlt_w; omega, ↓reduceIte, Option.some.injEq] at hA
                exact hab hA.symm
            have hx1_eq : x1 = wordPow [a] (n - 1) := by
              have h1 := congrArg (List.take (n - 1)) hxEq
              rw [List.take_append_of_le_length (by simp [wordPow_singleton]),
                wordPow_singleton, List.take_replicate, min_eq_left (by omega),
                List.append_assoc x1, List.take_append_of_le_length (by omega),
                ← hlen1, List.take_length] at h1
              rw [wordPow_singleton, ← hlen1]; exact h1.symm
            have hx3_eq : x3 = wordPow [b] (n - 1) := by
              have h1 : (wordPow [a] (n - 1) ++ [a, b]) ++ wordPow [b] (n - 1) =
                  (wordPow [a] (n - 1) ++ [a, b]) ++ x3 := by
                have ha : wordPow [a] n = wordPow [a] (n - 1) ++ [a] := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ_right]
                have hb : wordPow [b] n = [b] ++ wordPow [b] (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ]
                rw [ha, hb] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
              exact (List.append_cancel_left h1).symm
            refine Or.inl ⟨n + 1, by omega, ?_⟩
            rw [hx1_eq, hx3_eq]
            have ha : wordPow [a] (n + 1) = wordPow [a] (n - 1) ++ [a, a] := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right]
              simp [List.append_assoc]
            have hb : wordPow [b] (n + 1) = [b, b] ++ wordPow [b] (n - 1) := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ, wordPow_succ]
              simp
            rw [ha, hb]; simp [List.append_assoc]
          · exact False.elim (hNoBA b a hab.symm n x1 x3 (by simpa using hxEq))
        · simp only [p2, List.mem_singleton] at hctx; subst hctx
          have hx2ba : x2 = [b, a] := hx2S; subst hx2ba
          rcases hxL with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
          · exact False.elim (hNoBA a b hab n x1 x3 hxEq)
          · have hlen1 : x1.length = n - 1 := by
              by_contra hne
              rcases Nat.lt_or_gt.mp hne with hlt | hgt
              · have hA := congrArg (fun l ↦ l[x1.length + 1]?)
                  (show _ = x1 ++ ([b, a] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_append_right (Nat.le_succ _),
                  show x1.length + 1 - x1.length = 1 by omega, List.cons_append, List.cons_append,
                  List.getElem?_cons_succ, List.getElem?_cons_zero,
                  List.getElem?_append_left (by simp [wordPow_singleton]; omega),
                  wordPow_singleton, List.getElem?_replicate] at hA
                simp only [show x1.length + 1 < n by omega, ↓reduceIte, Option.some.injEq] at hA
                exact hab hA.symm
              · have hlt_w : x1.length < (wordPow [b] n ++ wordPow [a] n).length := by
                  rw [hxEq]; simp
                have hB := congrArg (fun l ↦ l[x1.length]?)
                  (show _ = x1 ++ ([b, a] ++ x3) by simpa [List.append_assoc] using hxEq)
                rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.cons_append,
                  List.getElem?_cons_zero,
                  List.getElem?_append_right (by simp [wordPow_singleton]; omega)] at hB
                simp only [wordPow_singleton, List.length_replicate, List.getElem?_replicate,
                  show x1.length - n < n by
                    simp [wordPow_singleton] at hlt_w; omega, ↓reduceIte, Option.some.injEq] at hB
                exact hab hB
            have hx1_eq : x1 = wordPow [b] (n - 1) := by
              have h1 := congrArg (List.take (n - 1)) hxEq
              rw [List.take_append_of_le_length (by simp [wordPow_singleton]),
                wordPow_singleton, List.take_replicate, min_eq_left (by omega),
                List.append_assoc x1, List.take_append_of_le_length (by omega),
                ← hlen1, List.take_length] at h1
              rw [wordPow_singleton, ← hlen1]; exact h1.symm
            have hx3_eq : x3 = wordPow [a] (n - 1) := by
              have h1 : (wordPow [b] (n - 1) ++ [b, a]) ++ wordPow [a] (n - 1) =
                  (wordPow [b] (n - 1) ++ [b, a]) ++ x3 := by
                have hb : wordPow [b] n = wordPow [b] (n - 1) ++ [b] := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ_right]
                have ha : wordPow [a] n = [a] ++ wordPow [a] (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ]
                rw [hb, ha] at hxEq; simpa [hx1_eq, List.append_assoc] using hxEq
              exact (List.append_cancel_left h1).symm
            refine Or.inr ⟨n + 1, by omega, ?_⟩
            rw [hx1_eq, hx3_eq]
            have hb : wordPow [b] (n + 1) = wordPow [b] (n - 1) ++ [b, b] := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right]
              simp [List.append_assoc]
            have ha : wordPow [a] (n + 1) = [a, a] ++ wordPow [a] (n - 1) := by
              rw [show n + 1 = (n - 1) + 1 + 1 by omega, wordPow_succ, wordPow_succ]
              simp
            rw [hb, ha]; simp [List.append_assoc]
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => exact axiom_mem_intLanguage (by simp [G])
        | succ d ih =>
          have hsplit : wordPow [a] (1 + d) ++ wordPow [b] (1 + d) =
              wordPow [a] d ++ [a, b] ++ wordPow [b] d := by
            rw [Nat.add_comm 1 d, wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
          have hrew : wordPow [a] (1 + (d + 1)) ++ wordPow [b] (1 + (d + 1)) =
              wordPow [a] d ++ [a] ++ [a, b] ++ [b] ++ wordPow [b] d := by
            rw [show 1 + (d + 1) = d + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right,
              wordPow_succ, wordPow_succ]
            simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] d, [a, b], wordPow [b] d,
            hsplit, p1, by simp [G], rfl, ([a], [b]), by simp [p1], rfl⟩)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => exact axiom_mem_intLanguage (by simp [G])
        | succ d ih =>
          have hsplit : wordPow [b] (1 + d) ++ wordPow [a] (1 + d) =
              wordPow [b] d ++ [b, a] ++ wordPow [a] d := by
            rw [Nat.add_comm 1 d, wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
          have hrew : wordPow [b] (1 + (d + 1)) ++ wordPow [a] (1 + (d + 1)) =
              wordPow [b] d ++ [b] ++ [b, a] ++ [a] ++ wordPow [a] d := by
            rw [show 1 + (d + 1) = d + 1 + 1 by omega, wordPow_succ_right, wordPow_succ_right,
              wordPow_succ, wordPow_succ]
            simp [List.append_assoc]
          rw [hrew]
          exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [b] d, [b, a], wordPow [a] d,
            hsplit, p2, by simp [G], rfl, ([b], [a]), by simp [p2], rfl⟩)
  · -- `L ∉ IC CIRC`
    intro hCirc
    rw [mem_ic_iff] at hCirc
    rcases hCirc with ⟨G', hValid', hEq'⟩
    rw [validGrammar_iff] at hValid'
    let M : ℕ := grammarMaxSize G' + 2
    let w : List α := wordPow [a] M ++ wordPow [b] M
    have hwG : w ∈ intLanguage G' := hEq'.symm ▸ Or.inl ⟨M, by omega, rfl⟩
    have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
      have hle := axiom_length_le_grammarMaxSize hax
      have hwl : w.length = 2 * M := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG hgt
    rw [intStep_iff] at hstep
    rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hrot := (isCircularOn_iff.mp (mem_circ_iff.mp (hValid'.2 p hp).2.1).choose_spec).2
    have hxL : x ∈ L := hEq' ▸ hxG'
    have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
      have h1 := congrArg (List.count z) hwx
      have h2 := congrArg (List.count z) hxEq
      simp only [List.count_append] at h1 h2; omega
    have hca_w : w.count a = M := by simp [w, wordPow_singleton, List.count_replicate, hab.symm]
    have hcb_w : w.count b = M := by simp [w, wordPow_singleton, List.count_replicate, hab]
    have hca_x : x.count a = x.count b := by
      rcases hxL with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩ <;>
        simp [wordPow_singleton, List.count_replicate, hab, hab.symm]
    have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
      have h1 := congrArg List.length hwx
      have h2 := congrArg List.length hxEq
      simp only [List.length_append] at h1 h2 ⊢; omega
    have hw_ab : ∀ z ∈ w, z = a ∨ z = b := fun z hz ↦ by
      simp only [w, List.mem_append, wordPow_singleton, List.mem_replicate] at hz
      rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hab_ctx : a ∈ ctx.1 ++ ctx.2 ∧ b ∈ ctx.1 ++ ctx.2 := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
      have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
      rcases hw_ab z hzw with hza | hzb
      · rw [hza] at hz
        exact ⟨hz, List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt b; omega)⟩
      · rw [hzb] at hz
        exact ⟨List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢; have := hcnt a; have := hcnt b; omega), hz⟩
    -- Every `x2` is `a^{p0} ++ b^{q0}` with `p0, q0 ≤ M`.
    have hx2_split : ∃ p0 q0 : ℕ, p0 ≤ M ∧ q0 ≤ M ∧ x2 = wordPow [a] p0 ++ wordPow [b] q0 := by
      let p0 := min M (x1 ++ ctx.1 ++ x2).length - min M (x1 ++ ctx.1).length
      let q0 := (x1 ++ ctx.1 ++ x2).length - max M (x1 ++ ctx.1).length
      have hlenW : w.length = 2 * M := by simp [w, wordPow_singleton]; omega
      have hlenAll := congrArg List.length hwx
      rw [hlenW] at hlenAll; simp only [List.length_append] at hlenAll
      refine ⟨p0, q0, by simp only [p0]; omega,
        by simp only [q0, List.length_append] at hlenAll ⊢; omega, ?_⟩
      apply List.ext_getElem
      · simp only [p0, q0, List.length_append, wordPow_singleton, List.length_replicate]
          at hlenAll ⊢
        omega
      · intro i hi1 _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
          (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        rw [← hg]
        by_cases hiL : i < p0
        · conv_rhs =>
            rw [List.getElem_append_left
              (by simp only [wordPow_singleton, List.length_replicate]; omega)]
          conv_lhs =>
            simp only [w]
            rw [List.getElem_append_left (by
              simp only [p0, wordPow_singleton, List.length_append, List.length_replicate] at hiL ⊢
              omega)]
          simp only [wordPow_singleton, List.getElem_replicate]
        · conv_rhs =>
            rw [List.getElem_append_right
              (by simp only [wordPow_singleton, List.length_replicate]; omega)]
          conv_lhs =>
            simp only [w]
            rw [List.getElem_append_right (by
              have := hi1
              simp only [p0, wordPow_singleton, List.length_append, List.length_replicate] at hiL ⊢
              omega)]
          simp only [wordPow_singleton, List.getElem_replicate]
    rcases hx2_split with ⟨p0, q0, hp0M, hq0M, hx2Eq⟩
    have hy2S : wordPow [b] q0 ++ wordPow [a] p0 ∈ p.selection := by
      rw [hx2Eq] at hx2S; exact hrot (wordPow [a] p0) (wordPow [b] q0) hx2S
    let z : List α := wordPow [b] (M + 1) ++ wordPow [a] (M + 1)
    have hzG' : z ∈ intLanguage G' := hEq'.symm ▸ Or.inr ⟨M + 1, by omega, rfl⟩
    have hzSplit : z = wordPow [b] (M + 1 - q0) ++ (wordPow [b] q0 ++ wordPow [a] p0) ++
        wordPow [a] (M + 1 - p0) := by
      have hB : wordPow [b] (M + 1 - q0) ++ wordPow [b] q0 = wordPow [b] (M + 1) := by
        rw [← wordPow_add]; congr 1; omega
      have hA : wordPow [a] p0 ++ wordPow [a] (M + 1 - p0) = wordPow [a] (M + 1) := by
        rw [← wordPow_add]; congr 1; omega
      simp only [z]
      calc wordPow [b] (M + 1) ++ wordPow [a] (M + 1)
          = (wordPow [b] (M + 1 - q0) ++ wordPow [b] q0) ++
              (wordPow [a] p0 ++ wordPow [a] (M + 1 - p0)) := by rw [hB, hA]
        _ = _ := by simp [List.append_assoc]
    have hbadL : wordPow [b] (M + 1 - q0) ++ ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0) ++
        ctx.2 ++ wordPow [a] (M + 1 - p0) ∈ L := by
      rw [← hEq']
      exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨wordPow [b] (M + 1 - q0),
        wordPow [b] q0 ++ wordPow [a] p0, wordPow [a] (M + 1 - p0), hzSplit, p, hp, hy2S,
        ctx, hctx, rfl⟩)
    -- `bad` starts with `b` (since `M + 1 - q0 ≥ 1`) and ends with `a` (since `M + 1 - p0 ≥ 1`),
    -- so `bad` must be `b^r ++ a^r`; yet `a ∈ ctx.1 ∨ b ∈ ctx.2`, which yields an `a` before `b`
    -- or `b` after `a`!
    rcases hbadL with ⟨r, hr, hbadEq⟩ | ⟨r, hr, hbadEq⟩
    · have h0 := congrArg List.head? hbadEq
      rw [show M + 1 - q0 = (M - q0) + 1 by omega, wordPow_succ,
        show r = (r - 1) + 1 by omega, wordPow_succ] at h0
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
      exact hab h0.symm
    · have hnoAB : ∀ i j (hi : i < (wordPow [b] r ++ wordPow [a] r).length)
          (hj : j < (wordPow [b] r ++ wordPow [a] r).length),
          (wordPow [b] r ++ wordPow [a] r)[i]'hi = a →
          (wordPow [b] r ++ wordPow [a] r)[j]'hj = b → j < i := by
        intro i j hi hj hai hbj
        by_cases hiR : i < r
        · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega)] at hai
          simp only [wordPow_singleton, List.getElem_replicate] at hai
          exact False.elim (hab hai.symm)
        · by_cases hjR : j < r
          · omega
          · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)] at hbj
            simp only [wordPow_singleton, List.getElem_replicate] at hbj
            exact False.elim (hab hbj)
      -- Either `a ∈ ctx.1` (before `b^{q0}` or before `b` in `ctx.1`) or `b ∈ ctx.2`!
      by_cases ha1 : a ∈ ctx.1
      · by_cases hq0_pos : 1 ≤ q0
        · obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
          let L1 := wordPow [b] (M + 1 - q0)
          have hltA : L1.length + ia < (wordPow [b] r ++ wordPow [a] r).length := by
            rw [← hbadEq]; simp only [L1, List.length_append]; omega
          have hltB : (L1 ++ ctx.1).length < (wordPow [b] r ++ wordPow [a] r).length := by
            rw [← hbadEq]; simp only [L1, List.length_append, wordPow_singleton,
              List.length_replicate]; omega
          have hgetA : (wordPow [b] r ++ wordPow [a] r)[L1.length + ia]'hltA = a := by
            have hg := congrArg (fun l ↦ l[L1.length + ia]?) (show _ =
                L1 ++ (ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0 ++ ctx.2 ++
                  wordPow [a] (M + 1 - p0))) by simpa [L1, List.append_assoc] using hbadEq.symm)
            rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hia, List.getElem?_eq_getElem hia,
              Option.some.injEq] at hg
            exact hg.trans hiaEq
          have hgetB : (wordPow [b] r ++ wordPow [a] r)[(L1 ++ ctx.1).length]'hltB = b := by
            have hqB : wordPow [b] q0 = [b] ++ wordPow [b] (q0 - 1) := by
              conv_lhs => rw [show q0 = (q0 - 1) + 1 by omega, wordPow_succ]
            have hrewB : wordPow [b] r ++ wordPow [a] r =
                (L1 ++ ctx.1) ++ ([b] ++ (wordPow [b] (q0 - 1) ++ wordPow [a] p0 ++ ctx.2 ++
                  wordPow [a] (M + 1 - p0))) := by
              have h' := hbadEq.symm
              rw [hqB] at h'
              simpa [L1, List.append_assoc] using h'
            have hg := congrArg (fun l ↦ l[(L1 ++ ctx.1).length]?) hrewB
            rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
            exact hg
          have := hnoAB _ _ hltA hltB hgetA hgetB
          simp only [List.length_append] at this; omega
        · -- `q0 = 0`, so `ctx.2` contains `b` OR `b ∈ ctx.1` after `a`!
          have hq00 : q0 = 0 := by omega
          rcases List.mem_append.mp hab_ctx.2 with hb1 | hb2
          · -- Both `a` and `b` in `ctx.1`: `ctx.1` is a subword of `a^M b^M`, so `a` precedes `b`.
            obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
            obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
            have hiab : ia < ib := by
              have hlt1 : x1.length + ia < w.length := by
                rw [hwx]; simp only [List.length_append]; omega
              have hlt2 : x1.length + ib < w.length := by
                rw [hwx]; simp only [List.length_append]; omega
              have hwa : w[x1.length + ia]'hlt1 = a := by
                have hg := congrArg (fun l ↦ l[x1.length + ia]?)
                  (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by
                    simpa [List.append_assoc] using hwx)
                rw [List.getElem?_eq_getElem hlt1,
                  List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, List.getElem?_append_left hia,
                  List.getElem?_eq_getElem hia, Option.some.injEq] at hg
                exact hg.trans hiaEq
              have hwb : w[x1.length + ib]'hlt2 = b := by
                have hg := congrArg (fun l ↦ l[x1.length + ib]?)
                  (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by
                    simpa [List.append_assoc] using hwx)
                rw [List.getElem?_eq_getElem hlt2,
                  List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, List.getElem?_append_left hib,
                  List.getElem?_eq_getElem hib, Option.some.injEq] at hg
                exact hg.trans hibEq
              have h1 : x1.length + ia < M := by
                by_contra hge
                simp only [w, wordPow_singleton] at hwa
                rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hwa
                exact hab hwa.symm
              have h2 : M ≤ x1.length + ib := by
                by_contra hlt'
                simp only [w, wordPow_singleton] at hwb
                rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hwb
                exact hab hwb
              omega
            let L1 := wordPow [b] (M + 1 - q0)
            have hltA : L1.length + ia < (wordPow [b] r ++ wordPow [a] r).length := by
              rw [← hbadEq]; simp only [L1, List.length_append]; omega
            have hltB : L1.length + ib < (wordPow [b] r ++ wordPow [a] r).length := by
              rw [← hbadEq]; simp only [L1, List.length_append]; omega
            have hgetA : (wordPow [b] r ++ wordPow [a] r)[L1.length + ia]'hltA = a := by
              have hg := congrArg (fun l ↦ l[L1.length + ia]?) (show _ =
                  L1 ++ (ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0 ++ ctx.2 ++
                    wordPow [a] (M + 1 - p0))) by simpa [L1, List.append_assoc] using hbadEq.symm)
              rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hia,
                List.getElem?_eq_getElem hia, Option.some.injEq] at hg
              exact hg.trans hiaEq
            have hgetB : (wordPow [b] r ++ wordPow [a] r)[L1.length + ib]'hltB = b := by
              have hg := congrArg (fun l ↦ l[L1.length + ib]?) (show _ =
                  L1 ++ (ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0 ++ ctx.2 ++
                    wordPow [a] (M + 1 - p0))) by simpa [L1, List.append_assoc] using hbadEq.symm)
              rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hib,
                List.getElem?_eq_getElem hib, Option.some.injEq] at hg
              exact hg.trans hibEq
            have := hnoAB _ _ hltA hltB hgetA hgetB; omega
          · -- `a ∈ ctx.1` and `b ∈ ctx.2`!
            obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
            obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb2
            let L1 := wordPow [b] (M + 1 - q0)
            let L2 := L1 ++ ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0)
            have hltA : L1.length + ia < (wordPow [b] r ++ wordPow [a] r).length := by
              rw [← hbadEq]; simp only [L1, List.length_append]; omega
            have hltB : L2.length + ib < (wordPow [b] r ++ wordPow [a] r).length := by
              rw [← hbadEq]; simp only [L2, L1, List.length_append]; omega
            have hgetA : (wordPow [b] r ++ wordPow [a] r)[L1.length + ia]'hltA = a := by
              have hg := congrArg (fun l ↦ l[L1.length + ia]?) (show _ =
                  L1 ++ (ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0 ++ ctx.2 ++
                    wordPow [a] (M + 1 - p0))) by simpa [L1, List.append_assoc] using hbadEq.symm)
              rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hia,
                List.getElem?_eq_getElem hia, Option.some.injEq] at hg
              exact hg.trans hiaEq
            have hgetB : (wordPow [b] r ++ wordPow [a] r)[L2.length + ib]'hltB = b := by
              have hg := congrArg (fun l ↦ l[L2.length + ib]?) (show _ =
                  L2 ++ (ctx.2 ++ wordPow [a] (M + 1 - p0)) by
                simpa [L2, L1, List.append_assoc] using hbadEq.symm)
              rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hib,
                List.getElem?_eq_getElem hib, Option.some.injEq] at hg
              exact hg.trans hibEq
            have := hnoAB _ _ hltA hltB hgetA hgetB
            simp only [L2, L1, List.length_append] at this; omega
      · -- `a ∉ ctx.1`, so `a ∈ ctx.2`, and `b ∉ ctx.1` (`ctx.1` precedes `ctx.2` in `a^M b^M`),
        -- so `b ∈ ctx.2`, and `a` precedes `b` inside `ctx.2`!
        have ha2 : a ∈ ctx.2 := (List.mem_append.mp hab_ctx.1).resolve_left ha1
        have hb2 : b ∈ ctx.2 := by
          rcases List.mem_append.mp hab_ctx.2 with hb1 | hb2
          · exfalso
            obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb1
            obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha2
            have hlt1 : x1.length + ib < w.length := by
              rw [hwx]; simp only [List.length_append]; omega
            have hlt2 : (x1 ++ ctx.1 ++ x2).length + ia < w.length := by
              rw [hwx]; simp only [List.length_append]; omega
            have hwb : w[x1.length + ib]'hlt1 = b := by
              have hg := congrArg (fun l ↦ l[x1.length + ib]?)
                (show w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) by
                  simpa [List.append_assoc] using hwx)
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hib,
                List.getElem?_eq_getElem hib, Option.some.injEq] at hg
              exact hg.trans hibEq
            have hwa : w[(x1 ++ ctx.1 ++ x2).length + ia]'hlt2 = a := by
              have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ia]?)
                (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by
                  simpa [List.append_assoc] using hwx)
              rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.getElem?_append_left hia,
                List.getElem?_eq_getElem hia, Option.some.injEq] at hg
              exact hg.trans hiaEq
            have h1 : M ≤ x1.length + ib := by
              by_contra hlt'
              simp only [w, wordPow_singleton] at hwb
              rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hwb
              exact hab hwb
            have h2 : (x1 ++ ctx.1 ++ x2).length + ia < M := by
              by_contra hge
              simp only [w, wordPow_singleton] at hwa
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hwa
              exact hab hwa.symm
            simp only [List.length_append] at h2; omega
          · exact hb2
        obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha2
        obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb2
        have hiab : ia < ib := by
          have hlt1 : (x1 ++ ctx.1 ++ x2).length + ia < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hlt2 : (x1 ++ ctx.1 ++ x2).length + ib < w.length := by
            rw [hwx]; simp only [List.length_append]; omega
          have hwa : w[(x1 ++ ctx.1 ++ x2).length + ia]'hlt1 = a := by
            have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ia]?)
              (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hia,
              List.getElem?_eq_getElem hia, Option.some.injEq] at hg
            exact hg.trans hiaEq
          have hwb : w[(x1 ++ ctx.1 ++ x2).length + ib]'hlt2 = b := by
            have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + ib]?)
              (show w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) by simpa [List.append_assoc] using hwx)
            rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_append_left hib,
              List.getElem?_eq_getElem hib, Option.some.injEq] at hg
            exact hg.trans hibEq
          have h1 : (x1 ++ ctx.1 ++ x2).length + ia < M := by
            by_contra hge
            simp only [w, wordPow_singleton] at hwa
            rw [List.getElem_append_right (by rw [List.length_replicate]; omega),
              List.getElem_replicate] at hwa
            exact hab hwa.symm
          have h2 : M ≤ (x1 ++ ctx.1 ++ x2).length + ib := by
            by_contra hlt'
            simp only [w, wordPow_singleton] at hwb
            rw [List.getElem_append_left (by rw [List.length_replicate]; omega),
              List.getElem_replicate] at hwb
            exact hab hwb
          omega
        let L2 := wordPow [b] (M + 1 - q0) ++ ctx.1 ++ (wordPow [b] q0 ++ wordPow [a] p0)
        have hltA : L2.length + ia < (wordPow [b] r ++ wordPow [a] r).length := by
          rw [← hbadEq]; simp only [L2, List.length_append]; omega
        have hltB : L2.length + ib < (wordPow [b] r ++ wordPow [a] r).length := by
          rw [← hbadEq]; simp only [L2, List.length_append]; omega
        have hgetA : (wordPow [b] r ++ wordPow [a] r)[L2.length + ia]'hltA = a := by
          have hg := congrArg (fun l ↦ l[L2.length + ia]?) (show _ =
              L2 ++ (ctx.2 ++ wordPow [a] (M + 1 - p0)) by
            simpa [L2, List.append_assoc] using hbadEq.symm)
          rw [List.getElem?_eq_getElem hltA, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hia, List.getElem?_eq_getElem hia,
            Option.some.injEq] at hg
          exact hg.trans hiaEq
        have hgetB : (wordPow [b] r ++ wordPow [a] r)[L2.length + ib]'hltB = b := by
          have hg := congrArg (fun l ↦ l[L2.length + ib]?) (show _ =
              L2 ++ (ctx.2 ++ wordPow [a] (M + 1 - p0)) by
            simpa [L2, List.append_assoc] using hbadEq.symm)
          rw [List.getElem?_eq_getElem hltB, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hib, List.getElem?_eq_getElem hib,
            Option.some.injEq] at hg
          exact hg.trans hibEq
        have := hnoAB _ _ hltA hltB hgetA hgetB; omega


end Papers.arxiv_2208_14725
