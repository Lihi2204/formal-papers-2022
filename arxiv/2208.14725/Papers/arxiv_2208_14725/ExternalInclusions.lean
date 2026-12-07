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
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14725.OrderedAutomata
import Papers.arxiv_2208_14725.SubregularInclusions
import Papers.arxiv_2208_14725.SubregularWitnesses

/-!
# External Contextual Grammars: Structural Inclusions and Lemma `l-ec-35` (Section 3.2)

This module proves the structural external contextual grammar inclusions needed for Figure 2 of
Dassow and Truthe (`arXiv:2208.14725`, `main.tex:632-760`), together with Lemma 3.1 (`l-ec-35`),
Lemma 3.2 (`l-ec-slt1-ord`), and Conjecture 3.3 (`main.tex:691`):

- `ec_absorb_finite_split`: eliminating a finite subset `D_p` from each external selection
  language by absorbing one-step outputs `{u w v | w ∈ D_p ∩ L_ex(G), (u, v) ∈ C_p}` into the
  axioms.
- `ec_fin_eq_fin`: `EC FIN = FIN` and `ec_fin_subset_ec_mon`: `EC FIN ⊆ EC MON`.
- `ec_mon_subset_ec_comb`: `EC MON ⊆ EC COMB`.
- `ec_nil_subset_ec_comm`: `EC NIL ⊆ EC COMM`.
- `ec_slt_subset_succ`: `EC (SLT k) ⊆ EC (SLT (k + 1))` for all `k ≥ 1` (showing that the
  external hierarchy Figure 2 remains completely valid even though `SLT k ⊈ SLT (k + 1)`).
- `ec_reg_eq_ec_uf` & `ic_reg_eq_ic_uf`: `EC REG = EC UF` and `IC REG = IC UF`.
- `lemma_ec_ord_not_slt` (`l-ec-35`), `lemma_ec_slt1_ord` (`l-ec-slt1-ord`), and
  `ecSlt2NotOrdConjecture` (Conjecture 3.3).
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

/-! ## Finite-Selection Absorption and Rule-Union Splitting -/

/-- Replacing each rule `(S_p, C_p)` of an external contextual grammar `G` by `(S'_p, C_p)`
where `S'_p ⊆ S_p` and `S_p \ S'_p ⊆ D_p` for a finite set `D_p`, while adding all generated
one-step outputs from `D_p ∩ L_ex(G)` to the axioms, preserves the externally generated
language exactly. -/
theorem ec_absorb_finite_split {X : Set (Language α)} (G : ContextualGrammar α)
    (hAx : ∀ w ∈ G.axioms, w ∈ alphabetStar G.alphabet)
    (hCtx : ∀ p ∈ G.rules, ∀ c ∈ p.contexts,
      c.1 ∈ alphabetStar G.alphabet ∧ c.2 ∈ alphabetStar G.alphabet)
    (hSplit : ∀ p ∈ G.rules, ∃ (S' : Language α) (D : Finset (List α)),
      OverAlphabet G.alphabet S' ∧ S' ∈ X ∧ S' ≤ p.selection ∧
      (∀ w ∈ D, w ∈ p.selection) ∧
      (∀ w ∈ p.selection, w ∈ S' ∨ w ∈ D)) :
    extLanguage G ∈ EC X := by
  classical
  have hChoice : ∀ p : SelectionPair α, ∃ (S' : Language α) (D : Finset (List α)),
      p ∈ G.rules →
        OverAlphabet G.alphabet S' ∧ S' ∈ X ∧ S' ≤ p.selection ∧
        (∀ w ∈ D, w ∈ p.selection) ∧
        (∀ w ∈ p.selection, w ∈ S' ∨ w ∈ D) := by
    intro p
    by_cases hp : p ∈ G.rules
    · obtain ⟨S', D, h1, h2, h3, h4, h5⟩ := hSplit p hp
      exact ⟨S', D, fun _ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, ∅, fun h ↦ False.elim (hp h)⟩
  choose S' D hSD using hChoice
  have hOverG : ∀ w ∈ extLanguage G, w ∈ alphabetStar G.alphabet := by
    apply extLanguage_induction hAx
    intro x y _ hx hstep
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, _, c, hc, rfl⟩
    have hcU := hCtx p hp c hc
    exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨hcU.1, hx⟩, hcU.2⟩
  let extraAxioms : List (List α) :=
    G.rules.flatMap fun p ↦
      ((D p).toList.filter (fun w ↦ decide (w ∈ extLanguage G))).flatMap fun w ↦
        p.contexts.map fun c ↦ c.1 ++ w ++ c.2
  let G' : ContextualGrammar α :=
    { alphabet := G.alphabet
      rules := G.rules.map fun p ↦ ⟨S' p, p.contexts⟩
      axioms := G.axioms ++ extraAxioms }
  have hValid' : ValidGrammar X G' := by
    rw [validGrammar_iff]
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hwa | hwe
      · exact hAx w hwa
      · simp only [extraAxioms, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
          decide_eq_true_eq, List.mem_map] at hwe
        rcases hwe with ⟨p, hp, u, ⟨_, huG⟩, c, hc, rfl⟩
        have hcU := hCtx p hp c hc
        exact append_mem_alphabetStar.mpr
          ⟨append_mem_alphabetStar.mpr ⟨hcU.1, hOverG u huG⟩, hcU.2⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hspec := hSD p hp
      exact ⟨hspec.1, hspec.2.1, hCtx p hp⟩
  refine mem_ec_iff.mpr ⟨G', hValid', ?_⟩
  ext w
  constructor
  · intro hw
    have hsub : ∀ z ∈ extLanguage G', z ∈ extLanguage G := by
      apply extLanguage_induction
      · intro a ha
        rcases List.mem_append.mp ha with haG | haE
        · exact axiom_mem_extLanguage haG
        · simp only [extraAxioms, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
            decide_eq_true_eq, List.mem_map] at haE
          rcases haE with ⟨p, hp, u, ⟨huD, huG⟩, c, hc, rfl⟩
          exact extStep_mem_extLanguage huG
            (extStep_iff.mpr ⟨p, hp, (hSD p hp).2.2.2.1 u huD, c, hc, rfl⟩)
      · intro x y _ hxG hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨q, hq, hxS', c, hc, rfl⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact extStep_mem_extLanguage hxG
          (extStep_iff.mpr ⟨p, hp, (hSD p hp).2.2.1 hxS', c, hc, rfl⟩)
    exact hsub w hw
  · intro hw
    have hsup : ∀ z ∈ extLanguage G, z ∈ extLanguage G' := by
      apply extLanguage_induction
      · intro a ha
        exact axiom_mem_extLanguage (List.mem_append_left extraAxioms ha)
      · intro x y hxG hxG' hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hxS, c, hc, rfl⟩
        rcases (hSD p hp).2.2.2.2 x hxS with hxS' | hxD
        · exact extStep_mem_extLanguage hxG'
            (extStep_iff.mpr ⟨⟨S' p, p.contexts⟩, List.mem_map.mpr ⟨p, hp, rfl⟩, hxS', c, hc, rfl⟩)
        · apply axiom_mem_extLanguage
          refine List.mem_append_right G.axioms ?_
          simp only [extraAxioms, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
            decide_eq_true_eq, List.mem_map]
          exact ⟨p, hp, x, ⟨hxD, hxG⟩, c, hc, rfl⟩
    exact hsup w hw

/-! ## `EC FIN = FIN`, `EC FIN ⊆ EC MON ⊆ EC COMB`, `EC NIL ⊆ EC COMM`, `EC (SLT k)` -/

theorem ec_fin_eq_fin : EC (FIN (α := α)) = FIN := by
  classical
  ext L
  constructor
  · intro hL
    rw [mem_ec_iff] at hL
    rcases hL with ⟨G, hValid, rfl⟩
    rw [validGrammar_iff] at hValid
    have hEmpty : extLanguage G ∈ EC ({(0 : Language α)} : Set (Language α)) := by
      apply ec_absorb_finite_split G hValid.1 (fun p hp ↦ (hValid.2 p hp).2.2)
      intro p hp
      have hpFin := (hValid.2 p hp).2.1
      rw [mem_fin_iff] at hpFin
      rcases hpFin with ⟨U, hU⟩
      have hfin : (p.selection : Set (List α)).Finite := (isFiniteOn_iff.mp hU).2
      refine ⟨0, hfin.toFinset,
        overAlphabet_iff.mpr (fun w h ↦ False.elim (Language.notMem_zero w h)),
        rfl, fun w h ↦ False.elim (Language.notMem_zero w h),
        fun w hw ↦ hfin.mem_toFinset.mp hw,
        fun w hw ↦ Or.inr (hfin.mem_toFinset.mpr hw)⟩
    rw [mem_ec_iff] at hEmpty
    rcases hEmpty with ⟨G', hValid', hEq'⟩
    rw [validGrammar_iff] at hValid'
    have hEqAx : extLanguage G' = ({w : List α | w ∈ G'.axioms} : Language α) := by
      ext w
      constructor
      · apply extLanguage_induction (fun a ha ↦ ha)
        intro x _ _ _ hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hx, _⟩
        have hpe : p.selection = 0 := (hValid'.2 p hp).2.1
        rw [hpe] at hx
        exact False.elim (Language.notMem_zero x hx)
      · intro hw; exact axiom_mem_extLanguage hw
    rw [← hEq', hEqAx]
    refine mem_fin_iff.mpr ⟨G'.alphabet, isFiniteOn_iff.mpr ⟨overAlphabet_iff.mpr hValid'.1, ?_⟩⟩
    exact G'.axioms.finite_toSet
  · intro hL
    rw [mem_fin_iff] at hL
    rcases hL with ⟨U, hOn⟩
    rcases isFiniteOn_iff.mp hOn with ⟨hOver, hfin⟩
    let G : ContextualGrammar α := ⟨U, [], hfin.toFinset.toList⟩
    refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨?_, by simp [G]⟩, ?_⟩
    · intro w hw
      exact overAlphabet_iff.mp hOver w (hfin.mem_toFinset.mp (Finset.mem_toList.mp hw))
    · ext w
      constructor
      · apply extLanguage_induction
        · intro a ha; exact hfin.mem_toFinset.mp (Finset.mem_toList.mp ha)
        · intro _ _ _ _ hstep
          rw [extStep_iff] at hstep; rcases hstep with ⟨_, hp, _⟩; simp [G] at hp
      · intro hw
        exact axiom_mem_extLanguage (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hw))

theorem ec_fin_subset_ec_mon : EC (FIN (α := α)) ⊆ EC MON := by
  classical
  intro L hL
  rw [ec_fin_eq_fin, mem_fin_iff] at hL
  rcases hL with ⟨U, hOn⟩
  rcases isFiniteOn_iff.mp hOn with ⟨hOver, hfin⟩
  let G : ContextualGrammar α := ⟨U, [], hfin.toFinset.toList⟩
  refine mem_ec_iff.mpr ⟨G, validGrammar_iff.mpr ⟨?_, by simp [G]⟩, ?_⟩
  · intro w hw
    exact overAlphabet_iff.mp hOver w (hfin.mem_toFinset.mp (Finset.mem_toList.mp hw))
  · ext w
    constructor
    · apply extLanguage_induction
      · intro a ha; exact hfin.mem_toFinset.mp (Finset.mem_toList.mp ha)
      · intro _ _ _ _ hstep; rw [extStep_iff] at hstep; rcases hstep with ⟨_, hp, _⟩; simp [G] at hp
    · intro hw
      exact axiom_mem_extLanguage (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hw))

theorem ec_mon_subset_ec_comb : EC (MON (α := α)) ⊆ EC COMB := by
  classical
  intro L hL
  rw [mem_ec_iff] at hL
  rcases hL with ⟨G, hValid, rfl⟩
  rw [validGrammar_iff] at hValid
  apply ec_absorb_finite_split G hValid.1 (fun p hp ↦ (hValid.2 p hp).2.2)
  intro p hp
  have ⟨hOver, hMon, _⟩ := hValid.2 p hp
  rw [mem_mon_iff] at hMon
  rcases hMon with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, hU⟩
  let S' : Language α := {w : List α | ∃ u ∈ alphabetStar U, ∃ a ∈ U, w = u ++ [a]}
  have hS'Sub : S' ≤ p.selection := by
    rintro w ⟨u, hu, a, ha, rfl⟩
    rw [hU]
    exact append_mem_alphabetStar.mpr
      ⟨hu, mem_alphabetStar.mpr (fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ ha)⟩
  refine ⟨S', {[]}, overAlphabet_iff.mpr (fun w hw ↦ overAlphabet_iff.mp hOver w (hS'Sub hw)),
    mem_comb_iff.mpr ⟨U, isCombinationalOn_iff.mpr ⟨U, Finset.Subset.refl U, rfl⟩⟩,
    hS'Sub, fun w hw ↦ by
      simp only [Finset.mem_singleton] at hw; subst hw; rw [hU]; exact nil_mem_alphabetStar U,
    fun w hw ↦ ?_⟩
  rw [hU] at hw
  cases w using List.reverseRecOn with
  | nil => exact Or.inr (Finset.mem_singleton_self [])
  | append_singleton u a =>
    left
    have hsplit := append_mem_alphabetStar.mp hw
    exact ⟨u, hsplit.1, a, mem_alphabetStar.mp hsplit.2 a (by simp), rfl⟩

theorem ec_nil_subset_ec_comm : EC (NIL (α := α)) ⊆ EC COMM := by
  classical
  intro L hL
  rw [mem_ec_iff] at hL
  rcases hL with ⟨G, hValid, rfl⟩
  rw [validGrammar_iff] at hValid
  apply ec_absorb_finite_split G hValid.1 (fun p hp ↦ (hValid.2 p hp).2.2)
  intro p hp
  have ⟨hOver, hNil, _⟩ := hValid.2 p hp
  rw [mem_nil_iff] at hNil
  rcases hNil with ⟨U, hOn⟩
  rcases isNilpotentOn_iff.mp hOn with ⟨hOverU, hfin | hcofin⟩
  · have hEmptyComm : (0 : Language α) ∈ COMM :=
      mem_comm_iff.mpr ⟨∅, isCommutativeOn_iff.mpr
        ⟨isRegularOn_iff.mpr
            ⟨overAlphabet_iff.mpr (fun w h ↦ False.elim (Language.notMem_zero w h)),
              Cslib.Language.IsRegular.zero⟩,
          fun w _ _ h ↦ False.elim (Language.notMem_zero w h)⟩⟩
    exact ⟨0, hfin.toFinset, overAlphabet_iff.mpr (fun w h ↦ False.elim (Language.notMem_zero w h)),
      hEmptyComm, fun w h ↦ False.elim (Language.notMem_zero w h),
      fun w hw ↦ hfin.mem_toFinset.mp hw,
      fun w hw ↦ Or.inr (hfin.mem_toFinset.mpr hw)⟩
  · let C : Finset (List α) := hcofin.toFinset
    let m : ℕ := C.sup List.length + 1
    let S' : Language α := {w : List α | w ∈ alphabetStar U ∧ m ≤ w.length}
    let D : Finset (List α) := (wordsOfLengthLt U m).filter (fun w ↦ w ∈ p.selection)
    have hS'Sub : S' ≤ p.selection := by
      rintro w ⟨hwU, hge⟩
      by_contra hnot
      have hmemC : w ∈ C := hcofin.mem_toFinset.mpr ⟨hwU, hnot⟩
      have hlt : w.length < m := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hmemC)
      omega
    have hS'Reg : S'.IsRegular := by
      let Wlt : Language α := (wordsOfLengthLt U m : Set (List α))
      have hEq : S' = alphabetStar U ⊓ Wltᶜ := by
        ext w
        change (w ∈ alphabetStar U ∧ m ≤ w.length) ↔
          w ∈ alphabetStar U ∧ ¬ (w ∈ wordsOfLengthLt U m)
        rw [mem_wordsOfLengthLt]
        constructor
        · rintro ⟨hwU, hge⟩; exact ⟨hwU, fun h ↦ by omega⟩
        · rintro ⟨hwU, hnot⟩; exact ⟨hwU, by by_contra hlt; exact hnot ⟨hwU, by omega⟩⟩
      rw [hEq]
      exact Cslib.Language.IsRegular.inf (isRegular_alphabetStar U)
        (Cslib.Language.IsRegular.compl (isRegular_of_finite (L := Wlt) (Finset.finite_toSet _)))
    have hS'Comm : S' ∈ COMM := by
      refine mem_comm_iff.mpr ⟨U, isCommutativeOn_iff.mpr
        ⟨isRegularOn_iff.mpr ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw.1), hS'Reg⟩,
          fun w₁ w₂ hperm ⟨hw₁U, hge⟩ ↦ ⟨mem_alphabetStar.mpr (fun a ha ↦
            mem_alphabetStar.mp hw₁U a (hperm.mem_iff.mpr ha)), hperm.length_eq ▸ hge⟩⟩⟩
    refine ⟨S', D, overAlphabet_iff.mpr (fun w hw ↦ overAlphabet_iff.mp hOver w (hS'Sub hw)),
      hS'Comm, hS'Sub, fun w hw ↦ (Finset.mem_filter.mp hw).2, fun w hw ↦ ?_⟩
    have hwU := overAlphabet_iff.mp hOverU w hw
    by_cases hlt : w.length < m
    · exact Or.inr (Finset.mem_filter.mpr ⟨mem_wordsOfLengthLt.mpr ⟨hwU, hlt⟩, hw⟩)
    · exact Or.inl ⟨hwU, Nat.le_of_not_lt hlt⟩

/-- **External SLT step inclusion**: for every `k ≥ 1`, `EC (SLT k) ⊆ EC (SLT (k + 1))`.
Even though `SLT k ⊈ SLT (k + 1)` as language classes, every `SLT k` selection language splits
as `S_core ∪ D` with `S_core ∈ SLT (k + 1)` and `D` finite (`slt_decompose_succ`), and finite
selection languages are absorbed into the axioms in external contextual grammars. -/
theorem ec_slt_subset_succ {k : ℕ} : EC (SLT (α := α) k) ⊆ EC (SLT (k + 1)) := by
  classical
  intro L hL
  rw [mem_ec_iff] at hL
  rcases hL with ⟨G, hValid, rfl⟩
  rw [validGrammar_iff] at hValid
  apply ec_absorb_finite_split G hValid.1 (fun p hp ↦ (hValid.2 p hp).2.2)
  intro p hp
  have ⟨hOver, hSLT, _⟩ := hValid.2 p hp
  rw [mem_slt_iff] at hSLT
  rcases hSLT with ⟨U, hOn⟩
  obtain ⟨L_core, D, hCoreOn, _, hEq⟩ := slt_decompose_succ hOn
  have hCoreSub : L_core ≤ p.selection := fun w hw ↦ by rw [hEq]; exact Or.inl hw
  refine ⟨L_core, D, overAlphabet_iff.mpr (fun w hw ↦ overAlphabet_iff.mp hOver w (hCoreSub hw)),
    mem_slt_iff.mpr ⟨U, hCoreOn⟩, hCoreSub, fun w hw ↦ by rw [hEq]; exact Or.inr hw,
    fun w hw ↦ by rw [hEq] at hw; exact hw⟩

/-! ## `EC REG = EC UF` and `IC REG = IC UF` -/

theorem ec_reg_eq_ec_uf : EC (REG (α := α)) = EC UF := by
  classical
  apply Set.Subset.antisymm _ (ec_mono uf_subset_reg)
  intro L hL
  rw [mem_ec_iff] at hL
  rcases hL with ⟨G, hValid, rfl⟩
  rw [validGrammar_iff] at hValid
  have hDecomp : ∀ p : SelectionPair α, ∃ Ls : List (Language α),
      p ∈ G.rules →
        (∀ M ∈ Ls, OverAlphabet G.alphabet M ∧ M ∈ UF) ∧
        p.selection = {w : List α | ∃ M ∈ Ls, w ∈ M} := by
    intro p
    by_cases hp : p ∈ G.rules
    · have ⟨hOver, hReg, _⟩ := hValid.2 p hp
      rw [mem_reg_iff] at hReg
      rcases hReg with ⟨U, hRegOn⟩
      obtain ⟨Ls, hLsUF, hEq⟩ := regular_eq_finite_union_uf hRegOn
      refine ⟨Ls, fun _ ↦ ⟨fun M hM ↦ ⟨overAlphabet_iff.mpr (fun w hw ↦
          overAlphabet_iff.mp hOver w (by rw [hEq]; exact ⟨M, hM, hw⟩)),
        mem_uf_iff.mpr ⟨U, hLsUF M hM⟩⟩, hEq⟩⟩
    · exact ⟨[], fun h ↦ False.elim (hp h)⟩
  choose Ls hLs using hDecomp
  let G' : ContextualGrammar α :=
    { alphabet := G.alphabet
      rules := G.rules.flatMap fun p ↦ (Ls p).map fun M ↦ ⟨M, p.contexts⟩
      axioms := G.axioms }
  have hStepIff : ∀ x y : List α, ExtStep G' x y ↔ ExtStep G x y := by
    intro x y
    simp only [extStep_iff, G', List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, M, hM, rfl⟩, hxM, c, hc, rfl⟩
      exact ⟨p, hp, by rw [(hLs p hp).2]; exact ⟨M, hM, hxM⟩, c, hc, rfl⟩
    · rintro ⟨p, hp, hxS, c, hc, rfl⟩
      rw [(hLs p hp).2] at hxS
      rcases hxS with ⟨M, hM, hxM⟩
      exact ⟨⟨M, p.contexts⟩, ⟨p, hp, M, hM, rfl⟩, hxM, c, hc, rfl⟩
  refine mem_ec_iff.mpr ⟨G', validGrammar_iff.mpr ⟨hValid.1, fun q hq ↦ ?_⟩, ?_⟩
  · simp only [G', List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨p, hp, M, hM, rfl⟩
    have hMspec := (hLs p hp).1 M hM
    exact ⟨hMspec.1, hMspec.2, (hValid.2 p hp).2.2⟩
  · ext w
    simp only [mem_extLanguage_iff, extDerives_iff]
    refine exists_congr (fun a ↦ and_congr Iff.rfl ?_)
    have hRel : ExtStep G' = ExtStep G := by
      funext x y; exact propext (hStepIff x y)
    rw [hRel]

theorem ic_reg_eq_ic_uf : IC (REG (α := α)) = IC UF := by
  classical
  apply Set.Subset.antisymm _ (ic_mono uf_subset_reg)
  intro L hL
  rw [mem_ic_iff] at hL
  rcases hL with ⟨G, hValid, rfl⟩
  rw [validGrammar_iff] at hValid
  have hDecomp : ∀ p : SelectionPair α, ∃ Ls : List (Language α),
      p ∈ G.rules →
        (∀ M ∈ Ls, OverAlphabet G.alphabet M ∧ M ∈ UF) ∧
        p.selection = {w : List α | ∃ M ∈ Ls, w ∈ M} := by
    intro p
    by_cases hp : p ∈ G.rules
    · have ⟨hOver, hReg, _⟩ := hValid.2 p hp
      rw [mem_reg_iff] at hReg
      rcases hReg with ⟨U, hRegOn⟩
      obtain ⟨Ls, hLsUF, hEq⟩ := regular_eq_finite_union_uf hRegOn
      refine ⟨Ls, fun _ ↦ ⟨fun M hM ↦ ⟨overAlphabet_iff.mpr (fun w hw ↦
          overAlphabet_iff.mp hOver w (by rw [hEq]; exact ⟨M, hM, hw⟩)),
        mem_uf_iff.mpr ⟨U, hLsUF M hM⟩⟩, hEq⟩⟩
    · exact ⟨[], fun h ↦ False.elim (hp h)⟩
  choose Ls hLs using hDecomp
  let G' : ContextualGrammar α :=
    { alphabet := G.alphabet
      rules := G.rules.flatMap fun p ↦ (Ls p).map fun M ↦ ⟨M, p.contexts⟩
      axioms := G.axioms }
  have hStepIff : ∀ x y : List α, IntStep G' x y ↔ IntStep G x y := by
    intro x y
    simp only [intStep_iff, G', List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x₁, x₂, x₃, rfl, _, ⟨p, hp, M, hM, rfl⟩, hxM, c, hc, rfl⟩
      exact ⟨x₁, x₂, x₃, rfl, p, hp, by rw [(hLs p hp).2]; exact ⟨M, hM, hxM⟩, c, hc, rfl⟩
    · rintro ⟨x₁, x₂, x₃, rfl, p, hp, hxS, c, hc, rfl⟩
      rw [(hLs p hp).2] at hxS
      rcases hxS with ⟨M, hM, hxM⟩
      exact ⟨x₁, x₂, x₃, rfl, ⟨M, p.contexts⟩, ⟨p, hp, M, hM, rfl⟩, hxM, c, hc, rfl⟩
  refine mem_ic_iff.mpr ⟨G', validGrammar_iff.mpr ⟨hValid.1, fun q hq ↦ ?_⟩, ?_⟩
  · simp only [G', List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨p, hp, M, hM, rfl⟩
    have hMspec := (hLs p hp).1 M hM
    exact ⟨hMspec.1, hMspec.2, (hValid.2 p hp).2.2⟩
  · ext w
    simp only [mem_intLanguage_iff, intDerives_iff]
    refine exists_congr (fun a ↦ and_congr Iff.rfl ?_)
    have hRel : IntStep G' = IntStep G := by
      funext x y; exact propext (hStepIff x y)
    rw [hRel]

/-! ## Lemma 3.1 (`l-ec-35`), Lemma 3.2 (`l-ec-slt1-ord`), and Conjecture 3.3 -/

/-- Witness language `L_{ORD, ¬SLT} = {a}^* ∪ {a}^* {b} {a}^* ∪ {c} {a}^* {b} {a}^* {c}`
of Lemma 3.1 (`l-ec-35`, `main.tex:652-674`). -/
def langECOrdNotSLT (a b c : α) : Language α :=
  {w : List α |
    (∃ m : ℕ, w = wordPow [a] m) ∨
    (∃ m n : ℕ, w = wordPow [a] m ++ [b] ++ wordPow [a] n) ∨
    (∃ m n : ℕ, w = [c] ++ wordPow [a] m ++ [b] ++ wordPow [a] n ++ [c])}

/-- Selection language `{a}^* {b} {a, b}^*` used in Lemma 3.1 (`l-ec-35`). -/
private def langHasB (a b : α) : Language α :=
  {w : List α | (∀ x ∈ w, x = a ∨ x = b) ∧ b ∈ w}

private theorem langHasB_mem_ord {a b : α} (hab : a ≠ b) : langHasB a b ∈ ORD := by
  classical
  let U : Finset α := {a, b}
  have hbU : b ∈ U := by simp [U]
  have hOver : OverAlphabet U (langHasB a b) :=
    overAlphabet_iff.mpr (fun _ hw ↦ mem_alphabetStar.mpr (fun c hc ↦ by
      rcases hw.1 c hc with rfl | rfl <;> simp [U]))
  let M : DFA (↑U) (Fin 2) :=
    { step := fun s x ↦ if x.1 = b then 1 else s
      start := 0
      accept := {1} }
  have hmono : ∀ x : ↑U, Monotone (fun s : Fin 2 ↦ M.step s x) := by
    intro x s t hst
    simp only [M]
    split_ifs <;> [exact le_refl 1; exact hst]
  have heval : ∀ u : List ↑U, M.evalFrom 0 u = 1 ↔ ∃ x ∈ u, x.1 = b := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u x ih =>
      rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton]
      simp only [M, List.mem_append, List.mem_singleton]
      by_cases hxb : x.1 = b
      · simp [hxb]
      · simp only [hxb, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨y, hyu, hyb⟩; exact ⟨y, Or.inl hyu, hyb⟩
        · rintro ⟨y, hyu | hyx, hyb⟩
          · exact ⟨y, hyu, hyb⟩
          · exact False.elim (hxb (hyx ▸ hyb))
  rw [mem_ord_iff]
  refine ⟨U, isOrderedOn_iff.mpr ⟨hOver, Fin 2, inferInstance, inferInstance, M, hmono, ?_⟩⟩
  ext w
  constructor
  · rintro ⟨hwAB, hbw⟩
    have hwU : w ∈ alphabetStar U :=
      mem_alphabetStar.mpr (fun c hc ↦ by rcases hwAB c hc with rfl | rfl <;> simp [U])
    let u : List ↑U := w.pmap (fun x hx ↦ ⟨x, hx⟩) (mem_alphabetStar.mp hwU)
    have hmap : u.map Subtype.val = w := by
      have haux : ∀ (l : List α) (hl : ∀ x ∈ l, x ∈ U),
          (l.pmap (fun x hx ↦ (⟨x, hx⟩ : ↑U)) hl).map Subtype.val = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.map_cons]
          exact congrArg (List.cons x) (ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)))
      exact haux w (mem_alphabetStar.mp hwU)
    refine ⟨u, ?_, hmap⟩
    change M.evalFrom 0 u = 1
    rw [heval]
    rw [← hmap] at hbw
    obtain ⟨x, hxu, hxb⟩ := List.mem_map.mp hbw
    exact ⟨x, hxu, hxb⟩
  · rintro ⟨u, hu, rfl⟩
    change M.evalFrom 0 u = 1 at hu
    obtain ⟨x, hxu, hxb⟩ := (heval u).mp hu
    refine ⟨fun y hy ↦ ?_, List.mem_map.mpr ⟨x, hxu, hxb⟩⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact (Finset.mem_insert.mp z.2).imp id Finset.mem_singleton.mp

/-- **Lemma 3.1 (`l-ec-35`, `main.tex:652-674`)**:
`L_{ORD, ¬SLT} = {a}^* ∪ {a}^* {b} {a}^* ∪ {c} {a}^* {b} {a}^* {c} ∈ EC ORD \ EC SLTAll`. -/
theorem lemma_ec_ord_not_slt {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    langECOrdNotSLT a b c ∈ EC ORD ∧ langECOrdNotSLT a b c ∉ EC SLTAll := by
  classical
  constructor
  · let V : Finset α := {a, b, c}
    let U : Finset α := {a, b}
    have haV : a ∈ V := by simp [V]
    have hbV : b ∈ V := by simp [V]
    have hcV : c ∈ V := by simp [V]
    let p1 : SelectionPair α := ⟨alphabetStar U, [([], [a]), ([a], [])]⟩
    let p2 : SelectionPair α := ⟨langHasB a b, [([c], [c])]⟩
    let G : ContextualGrammar α := ⟨V, [p1, p2], [[], [b]]⟩
    have hMonOrd : alphabetStar U ∈ ORD :=
      def_subset_ord (nil_subset_def (mon_subset_nil
        (mem_mon_iff.mpr ⟨U, isMonoidalOn_iff.mpr ⟨by simp [U], rfl⟩⟩)))
    have hValid : ValidGrammar ORD G := by
      rw [validGrammar_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact nil_mem_alphabetStar V
        · exact mem_alphabetStar.mpr (fun x hx ↦ by
            simp only [List.mem_singleton] at hx; exact hx ▸ hbV)
      · intro p hp
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              have hxU := mem_alphabetStar.mp hw x hx
              simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
              rcases hxU with rfl | rfl
              · exact haV
              · exact hbV)),
            hMonOrd, fun ctx hctx ↦ ?_⟩
          simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hctx
          rcases hctx with rfl | rfl
          · exact ⟨nil_mem_alphabetStar V, mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ haV)⟩
          · exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ haV), nil_mem_alphabetStar V⟩
        · refine ⟨overAlphabet_iff.mpr (fun w hw ↦ mem_alphabetStar.mpr (fun x hx ↦ by
              rcases hw.1 x hx with rfl | rfl
              · exact haV
              · exact hbV)),
            langHasB_mem_ord hab, fun ctx hctx ↦ ?_⟩
          simp only [p2, List.mem_cons, List.not_mem_nil, or_false] at hctx
          subst hctx
          exact ⟨mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ hcV),
            mem_alphabetStar.mpr (fun x hx ↦ by
              simp only [List.mem_singleton] at hx; exact hx ▸ hcV)⟩
    refine mem_ec_iff.mpr ⟨G, hValid, ?_⟩
    ext w
    constructor
    · apply extLanguage_induction
      · intro x hx
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨0, by simp [wordPow_zero]⟩
        · exact Or.inr (Or.inl ⟨0, 0, by simp [wordPow_zero]⟩)
      · intro x y _ hxL hstep
        rw [extStep_iff] at hstep
        rcases hstep with ⟨p, hp, hxS, ctx, hctx, rfl⟩
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hctx
          rcases hxL with ⟨m, rfl⟩ | ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
          · rcases hctx with rfl | rfl
            · exact Or.inl ⟨m + 1, by rw [wordPow_succ_right]; simp⟩
            · exact Or.inl ⟨m + 1, by rw [wordPow_succ]; simp⟩
          · rcases hctx with rfl | rfl
            · exact Or.inr (Or.inl ⟨m, n + 1, by rw [wordPow_succ_right]; simp [List.append_assoc]⟩)
            · exact Or.inr (Or.inl ⟨m + 1, n, by rw [wordPow_succ]; simp [List.append_assoc]⟩)
          · exfalso
            have hcU := mem_alphabetStar.mp hxS c (by simp)
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hcU
            rcases hcU with h | h
            · exact hac h.symm
            · exact hbc h.symm
        · simp only [p2, List.mem_cons, List.not_mem_nil, or_false] at hctx
          subst hctx
          rcases hxL with ⟨m, rfl⟩ | ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
          · exfalso
            have hbm := hxS.2
            exact hab (mem_wordPow_singleton.mp hbm).2.symm
          · exact Or.inr (Or.inr ⟨m, n, by simp [List.append_assoc]⟩)
          · exfalso
            rcases hxS.1 c (by simp) with h | h
            · exact hac h.symm
            · exact hbc h.symm
    · have hmidFn : ∀ r s : ℕ, wordPow [a] r ++ [b] ++ wordPow [a] s ∈ extLanguage G := by
        intro r s
        induction r with
        | zero =>
          induction s with
          | zero => exact axiom_mem_extLanguage (by simp [G, wordPow_zero])
          | succ s ihs =>
            rw [wordPow_succ_right]
            have hEq : wordPow [a] 0 ++ [b] ++ (wordPow [a] s ++ [a]) =
                [] ++ (wordPow [a] 0 ++ [b] ++ wordPow [a] s) ++ [a] := by simp
            rw [hEq]
            exact extStep_mem_extLanguage ihs (extStep_iff.mpr ⟨p1, by simp [G],
              append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
                ⟨wordPow_singleton_mem_alphabetStar (Finset.mem_insert_self a _) 0,
                  mem_alphabetStar.mpr (fun x hx ↦ by
                    simp only [List.mem_singleton] at hx
                    exact hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩,
                wordPow_singleton_mem_alphabetStar (Finset.mem_insert_self a _) s⟩,
              ([], [a]), by simp [p1], rfl⟩)
        | succ r ihr =>
          rw [wordPow_succ]
          have hEq : ([a] ++ wordPow [a] r) ++ [b] ++ wordPow [a] s =
              [a] ++ (wordPow [a] r ++ [b] ++ wordPow [a] s) ++ [] := by simp
          rw [hEq]
          exact extStep_mem_extLanguage ihr (extStep_iff.mpr ⟨p1, by simp [G],
            append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
              ⟨wordPow_singleton_mem_alphabetStar (Finset.mem_insert_self a _) r,
                mem_alphabetStar.mpr (fun x hx ↦ by
                  simp only [List.mem_singleton] at hx
                  exact hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩,
              wordPow_singleton_mem_alphabetStar (Finset.mem_insert_self a _) s⟩,
            ([a], []), by simp [p1], rfl⟩)
      rintro (⟨m, rfl⟩ | ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩)
      · induction m with
        | zero => exact axiom_mem_extLanguage (by simp [G, wordPow_zero])
        | succ m ih =>
          rw [wordPow_succ]
          exact extStep_mem_extLanguage ih (extStep_iff.mpr ⟨p1, by simp [G],
            wordPow_singleton_mem_alphabetStar (by simp [U]) m, ([a], []), by simp [p1],
            by simp⟩)
      · exact hmidFn m n
      · have hEq : [c] ++ wordPow [a] m ++ [b] ++ wordPow [a] n ++ [c] =
            [c] ++ (wordPow [a] m ++ [b] ++ wordPow [a] n) ++ [c] := by
          simp [List.append_assoc]
        rw [hEq]
        refine extStep_mem_extLanguage (hmidFn m n) (extStep_iff.mpr ⟨p2, by simp [G], ?_,
          ([c], [c]), by simp [p2], rfl⟩)
        refine ⟨fun x hx ↦ ?_, by simp⟩
        simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hx
        rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
  · intro hEC
    rw [mem_ec_iff] at hEC
    rcases hEC with ⟨G, hValid, hEq⟩
    rw [validGrammar_iff] at hValid
    have hK : ∀ p : SelectionPair α, ∃ k : ℕ,
        p ∈ G.rules → 1 ≤ k ∧ ∃ U : Finset α, IsSLTOn k U p.selection := by
      intro p
      by_cases hp : p ∈ G.rules
      · have hpAll := (hValid.2 p hp).2.1
        rw [mem_sltAll_iff] at hpAll
        rcases hpAll with ⟨U, hAll⟩
        rcases isSLTAllOn_iff.mp hAll with ⟨k, hk, hOn⟩
        exact ⟨k, fun _ ↦ ⟨hk, U, hOn⟩⟩
      · exact ⟨1, fun h ↦ False.elim (hp h)⟩
    choose kFn hkFn using hK
    let K : ℕ := G.rules.foldr (fun p m ↦ max (kFn p) m) 1
    have hleK : ∀ p ∈ G.rules, kFn p ≤ K := by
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
      exact haux G.rules hp
    let M : ℕ := grammarMaxSize G + K + 2
    let w : List α := [c] ++ wordPow [a] M ++ [b] ++ wordPow [a] M ++ [c]
    have hwG : w ∈ extLanguage G := by rw [hEq]; exact Or.inr (Or.inr ⟨M, M, rfl⟩)
    have hgt : ∀ ax ∈ G.axioms, ax.length < w.length := by
      intro ax hax
      have hle := axiom_length_le_grammarMaxSize hax
      have hlen : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
      omega
    obtain ⟨x, hxG, hstep, hlt⟩ := exists_strict_extStep_of_gt_axioms hwG hgt
    rw [extStep_iff] at hstep
    rcases hstep with ⟨p, hp, hxS, ctx, hctx, hwx⟩
    have hctxLen := context_length_le_grammarMaxSize hp hctx
    have hxL : x ∈ langECOrdNotSLT a b c := hEq ▸ hxG
    have hc_not_x : c ∉ x := by
      intro hcx
      rcases hxL with ⟨m, rfl⟩ | ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
      · exact hac (mem_wordPow_singleton.mp hcx).2.symm
      · simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hcx
        rcases hcx with (⟨_, h⟩ | h) | ⟨_, h⟩
        · exact hac h.symm
        · exact hbc h.symm
        · exact hac h.symm
      · have hcount := congrArg (fun l ↦ l.count c) hwx
        have hcw : w.count c = 2 := by
          simp only [w, wordPow_singleton, List.count_append, List.count_singleton,
            List.count_replicate, beq_iff_eq, beq_self_eq_true, ↓reduceIte, hac, hbc]
        have hcx2 : ([c] ++ wordPow [a] m ++ [b] ++ wordPow [a] n ++ [c]).count c = 2 := by
          simp only [wordPow_singleton, List.count_append, List.count_singleton,
            List.count_replicate, beq_iff_eq, beq_self_eq_true, ↓reduceIte, hac, hbc]
        rw [hcw, List.count_append, List.count_append, hcx2] at hcount
        have hc1 : ctx.1.count c = 0 := by omega
        have hc2 : ctx.2.count c = 0 := by omega
        have h1 : ctx.1 = [] := by
          by_contra hne
          have h0 := congrArg List.head? hwx
          cases hct : ctx.1 with
          | nil => exact hne hct
          | cons d ds =>
            simp only [hct, w, List.cons_append, List.head?_cons, Option.some.injEq] at h0
            have hd : c ∈ ctx.1 := by rw [hct, h0]; simp
            exact (List.count_pos_iff.mpr hd).ne' hc1
        have h2 : ctx.2 = [] := by
          by_contra hne
          have hlast := congrArg List.getLast? hwx
          cases hct : ctx.2 using List.reverseRecOn with
          | nil => exact hne hct
          | append_singleton ds d =>
            rw [hct] at hlast
            have hL : w.getLast? = some c := by
              simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
            have hR : (ctx.1 ++ ([c] ++ wordPow [a] m ++ [b] ++ wordPow [a] n ++ [c]) ++
                (ds ++ [d])).getLast? = some d := by
              rw [← List.append_assoc]
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
            rw [hL, hR, Option.some.injEq] at hlast
            have hd : c ∈ ctx.2 := by rw [hct, ← hlast]; simp
            exact (List.count_pos_iff.mpr hd).ne' hc2
        rw [h1, h2, List.nil_append, List.append_nil] at hwx
        exact hlt.ne (congrArg List.length hwx.symm)
    have hu_ne : ctx.1 ≠ [] := by
      intro hnil
      have h0 := congrArg List.head? hwx
      simp only [hnil, List.nil_append, w, List.cons_append, List.head?_cons] at h0
      cases hx : x with
      | nil =>
        have hlen := congrArg List.length hwx
        simp only [hnil, hx, List.nil_append, List.append_nil] at hlen
        have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
        omega
      | cons d ds =>
        rw [hx] at h0
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
        exact hc_not_x (by rw [hx, ← h0]; simp)
    have hv_ne : ctx.2 ≠ [] := by
      intro hnil
      have hlast := congrArg List.getLast? hwx
      have hL : w.getLast? = some c := by
        simp only [w, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]
      rw [hL, hnil, List.append_nil] at hlast
      cases hx : x using List.reverseRecOn with
      | nil =>
        have hlen := congrArg List.length hwx
        simp only [hnil, hx, List.append_nil] at hlen
        have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
        omega
      | append_singleton ds d =>
        rw [hx, ← List.append_assoc] at hlast
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        exact hc_not_x (by rw [hx, ← hlast]; simp)
    have hu_len_pos : 1 ≤ ctx.1.length := List.length_pos_of_ne_nil hu_ne
    have hv_len_pos : 1 ≤ ctx.2.length := List.length_pos_of_ne_nil hv_ne
    obtain ⟨hk, U', hSLTOn⟩ := hkFn p hp
    have hkle : kFn p ≤ K := hleK p hp
    rcases isSLTOn_iff.mp hSLTOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
    have hM : M = grammarMaxSize G + K + 2 := rfl
    have hxlen : 2 * K + 3 ≤ x.length := by
      have hlen := congrArg List.length hwx
      have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
      simp only [List.length_append] at hlen
      omega
    have hxtake : x.take (kFn p) = wordPow [a] (kFn p) := by
      rw [wordPow_singleton]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hik : i < kFn p := by simpa using hi2
        have hlt_x : i < x.length := by omega
        have hlt_w : ctx.1.length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hget := congrArg (fun l ↦ l[ctx.1.length + i]?) hwx
        rw [List.getElem?_eq_getElem hlt_w, List.append_assoc,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hlt_x, List.getElem?_eq_getElem hlt_x,
          Option.some.injEq] at hget
        have hwi : w[ctx.1.length + i]'hlt_w = a := by
          have hpos1 : 1 ≤ ctx.1.length + i := by omega
          have hpos2 : ctx.1.length + i < 1 + M := by
            have : i < kFn p := by simpa using hi2
            omega
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [List.getElem_take, ← hget, hwi, List.getElem_replicate]
    have hxdrop : x.drop (x.length - kFn p) = wordPow [a] (kFn p) := by
      rw [wordPow_singleton]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hik : i < kFn p := by simpa using hi2
        have hlt_x : x.length - kFn p + i < x.length := by omega
        have hlt_w : ctx.1.length + (x.length - kFn p + i) < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hget := congrArg (fun l ↦ l[ctx.1.length + (x.length - kFn p + i)]?) hwx
        rw [List.getElem?_eq_getElem hlt_w, List.append_assoc,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hlt_x, List.getElem?_eq_getElem hlt_x,
          Option.some.injEq] at hget
        have hwi : w[ctx.1.length + (x.length - kFn p + i)]'hlt_w = a := by
          have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
          have hlenEq : ctx.1.length + x.length + ctx.2.length = 2 * M + 3 := by
            have h := congrArg List.length hwx
            simp only [List.length_append] at h
            omega
          have hlo : 1 + M + 1 ≤ ctx.1.length + (x.length - kFn p + i) := by omega
          have hhi : ctx.1.length + (x.length - kFn p + i) < 1 + M + 1 + M := by omega
          simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [List.getElem_drop, ← hget, hwi, List.getElem_replicate]
    rw [hSEq, mem_sltLanguage_of_ge (by omega : kFn p ≤ x.length)] at hxS
    have hB : wordPow [a] (kFn p) ∈ (B : Set (List α)) := hxtake ▸ hxS.1
    have hE : wordPow [a] (kFn p) ∈ (E : Set (List α)) := hxdrop ▸ hxS.2.2
    have hakS : wordPow [a] (kFn p) ∈ p.selection := by
      rw [hSEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
      refine ⟨by simpa [wordPow_singleton] using hB,
        fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2,
        by simpa [wordPow_singleton] using hE⟩
    have hakG : wordPow [a] (kFn p) ∈ extLanguage G := by
      rw [hEq]; exact Or.inl ⟨kFn p, rfl⟩
    have hbadG : ctx.1 ++ wordPow [a] (kFn p) ++ ctx.2 ∈ extLanguage G :=
      extStep_mem_extLanguage hakG (extStep_iff.mpr ⟨p, hp, hakS, ctx, hctx, rfl⟩)
    have hbadL : ctx.1 ++ wordPow [a] (kFn p) ++ ctx.2 ∈ langECOrdNotSLT a b c := hEq ▸ hbadG
    have hc_in_bad : c ∈ ctx.1 ++ wordPow [a] (kFn p) ++ ctx.2 := by
      have h0 := congrArg List.head? hwx
      cases hct : ctx.1 with
      | nil => exact False.elim (hu_ne hct)
      | cons d ds =>
        rw [hct] at h0
        simp only [w, List.cons_append, List.head?_cons, Option.some.injEq] at h0
        rw [← h0]; simp
    have hb_not_ctx1 : b ∉ ctx.1 := by
      intro hb1
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb1
      have hlt_w : i < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hget := congrArg (fun l ↦ l[i]?) hwx
      rw [List.getElem?_eq_getElem hlt_w, List.append_assoc, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      have hwi : w[i]'hlt_w ≠ b := by
        have hlt_mid : i < 1 + M := by omega
        by_cases hi0 : i = 0
        · subst hi0; simp [w, hbc.symm]
        · simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simpa using hab
      exact hwi (hget.trans hiEq)
    have hb_not_ctx2 : b ∉ ctx.2 := by
      intro hb2
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hb2
      have hlt_w : ctx.1.length + x.length + i < w.length := by
        rw [hwx]; simp only [List.length_append]; omega
      have hget := congrArg (fun l ↦ l[ctx.1.length + x.length + i]?) hwx
      rw [List.getElem?_eq_getElem hlt_w,
        List.getElem?_append_right (by simp),
        show ctx.1.length + x.length + i - (ctx.1 ++ x).length = i by simp,
        List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      have hwi : w[ctx.1.length + x.length + i]'hlt_w ≠ b := by
        have hwl : w.length = 2 * M + 3 := by simp [w, wordPow_singleton]; omega
        have hlenEq : ctx.1.length + x.length + ctx.2.length = 2 * M + 3 := by
          have h := congrArg List.length hwx; simp only [List.length_append] at h; omega
        have hlo : 1 + M + 1 ≤ ctx.1.length + x.length + i := by omega
        by_cases hlast : ctx.1.length + x.length + i = 2 * M + 2
        · simp only [w, wordPow_singleton]
          rw [List.getElem_append_right (by simp; omega)]
          simpa using hbc.symm
        · simp only [w, wordPow_singleton]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simpa using hab
      exact hwi (hget.trans hiEq)
    rcases hbadL with ⟨m, hm⟩ | ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
    · rw [hm] at hc_in_bad
      exact hac (mem_wordPow_singleton.mp hc_in_bad).2.symm
    · rw [hmn] at hc_in_bad
      simp only [List.mem_append, List.mem_singleton, mem_wordPow_singleton] at hc_in_bad
      rcases hc_in_bad with (⟨_, h⟩ | h) | ⟨_, h⟩
      · exact hac h.symm
      · exact hbc h.symm
      · exact hac h.symm
    · have hbbad : b ∈ ctx.1 ++ wordPow [a] (kFn p) ++ ctx.2 := by rw [hmn]; simp
      simp only [List.mem_append, mem_wordPow_singleton] at hbbad
      rcases hbbad with (hb1 | ⟨_, hba⟩) | hb2
      · exact hb_not_ctx1 hb1
      · exact hab hba.symm
      · exact hb_not_ctx2 hb2

/-- **Lemma 3.2 (`l-ec-slt1-ord`, `main.tex:678-684`)**: `EC (SLT 1) ⊂ EC ORD`. -/
theorem lemma_ec_slt1_ord [Infinite α] : EC (SLT (α := α) 1) ⊂ EC ORD := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_distinct_three (α := α)
  have ⟨hOrd, hNotSLT⟩ := lemma_ec_ord_not_slt hab hac hbc
  refine ssubset_iff_subset_ne.mpr ⟨ec_mono slt1_subset_ord, fun hEq ↦ ?_⟩
  have hmem : langECOrdNotSLT a b c ∈ EC (SLT 1) := hEq.symm ▸ hOrd
  exact hNotSLT (ec_mono (slt_subset_sltAll (le_refl 1)) hmem)

/-- **Conjecture 3.3 (`main.tex:691-693`)**: open question whether `EC (SLT 2) \ EC ORD ≠ ∅`.
Kept strictly as a `Prop` definition (never an axiom). -/
def ecSlt2NotOrdConjecture (α : Type*) : Prop :=
  ∃ L : Language α, L ∈ EC (SLT 2) ∧ L ∉ EC ORD

end Papers.arxiv_2208_14725
