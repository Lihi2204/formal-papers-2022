module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Completeness
public import Papers.arxiv_2210_09630.FairTableau
public import Papers.arxiv_2210_09630.NonTermination

import Papers.arxiv_2210_09630.Soundness

/-!
# Two-Dimensional Hybrid Product Logic: Accessibility Distinction and Fair-Tableau Non-Vacuity

This module formalizes the `isAcc` operational distinction in `Step.dia2d` and joint non-vacuity
witnesses for `HplFormula.model_existence_hpl`, `HplFormula.model_existence_hdpl`, and
`HplFormula.isDecreasing_canonDepR2_tabDecBridge` on explicit open, saturated branches generated
by `HplFormula.fairTableau`:
- `HplFormula.exists_step_dia2d_isAcc_distinction`: `Step.dia2d` distinguishes `isAcc = true` on
  the newly introduced accessibility link from `isAcc = false` on the newly introduced subformula
  witness, allowing immediate nested `Step.dia2d` expansion.
- `HplFormula.exists_fairTableau_hpl_infinite_open_saturated_branch`: non-vacuity of
  `model_existence_hpl` on an infinite, open, saturated branch of `fairTableau .hpl` rooted at
  `infRootFormula 0 0 0 1 2` with nonempty `canonR1` and `canonR2Hpl`.
- `HplFormula.decWitnessBody`, `HplFormula.exists_fairTableau_hdpl_finite_open_saturated_branch`,
  and `HplFormula.exists_fairTableau_tabDecBridge_finite_open_saturated_decreasing_branch`:
  non-vacuity of `model_existence_hdpl` and `isDecreasing_canonDepR2_tabDecBridge` on finite,
  open, saturated branches of `fairTableau .hdpl` and `fairTableau .tabDecBridge` with nonempty
  `canonR1` and non-constant `canonDepR2`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2210.09630»`:
- `HplFormula.exists_step_dia2d_isAcc_distinction`: `isAcc` flag distinction in `Step.dia2d`.
- `HplFormula.exists_fairTableau_hpl_infinite_open_saturated_branch`: infinite open saturated
  `fairTableau .hpl` witness.
- `HplFormula.decWitnessBody`, `HplFormula.decWitnessBody_def`,
  `HplFormula.noms1_decWitnessBody`, `HplFormula.noms2_decWitnessBody`: witness body
  `◇₁ □₂ ¬1 ∧ ◇₂ 1` and its nominal occurrences.
- `HplFormula.exists_fairTableau_hdpl_finite_open_saturated_branch`: finite open saturated
  `fairTableau .hdpl` witness.
- `HplFormula.exists_fairTableau_tabDecBridge_finite_open_saturated_decreasing_branch`: finite
  open saturated decreasing `fairTableau .tabDecBridge` witness.

## Source correspondence

- `main.tex` (`Remark 6.4`, lines 841--849):
  `HplFormula.exists_step_dia2d_isAcc_distinction`.
- `main.tex` (`Subsection 7.1`, `Proposition 7.1`, `Lemma 5.13`,
  `Lemma 6.9`, repaired `Lemma 6.17`): non-vacuity witnesses on `HplFormula.fairTableau`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section Remark64AndFairTableauNonVacuity

/-- Accessibility-flag distinction in `Step.dia2d`: expanding `@_0 @_0 ◇₂ ◇₂ 1` with fresh nominal
`2` produces `⟨@_0 @_0 ◇₂ 2, true⟩` (not non-accessibility) and `⟨@_0 @_2 ◇₂ 1, false⟩` (not
accessibility), and `Step.dia2d` can immediately expand the latter entry again. -/
theorem exists_step_dia2d_isAcc_distinction (c : HybridCalculus) (hc : c ≠ .hpl) :
    ∃ (nd nd' : TableauNode ℕ ℕ ℕ),
      Step c nd [nd'] ∧
      ⟨.at1 0 (.at2 0 (.dia2 (.nom2 2))), true⟩ ∈ nd'.entries ∧
      ⟨.at1 0 (.at2 0 (.dia2 (.nom2 2))), false⟩ ∉ nd'.entries ∧
      ⟨.at1 0 (.at2 2 (.dia2 (.nom2 1))), false⟩ ∈ nd'.entries ∧
      ⟨.at1 0 (.at2 2 (.dia2 (.nom2 1))), true⟩ ∉ nd'.entries ∧
      (∃ nd'', Step c nd' [nd'']) := by
  let nd : TableauNode ℕ ℕ ℕ := ⟨[⟨.at1 0 (.at2 0 (.dia2 (.dia2 (.nom2 1)))), false⟩], [], []⟩
  let nd' : TableauNode ℕ ℕ ℕ :=
    ⟨nd.entries ++ [⟨.at1 0 (.at2 0 (.dia2 (.nom2 2))), true⟩,
        ⟨.at1 0 (.at2 2 (.dia2 (.nom2 1))), false⟩],
      nd.expandedDia1, .at1 0 (.at2 0 (.dia2 (.dia2 (.nom2 1)))) :: nd.expandedDia2⟩
  have hs₁ : Step c nd [nd'] :=
    .dia2d c nd 0 0 2 (.dia2 (.nom2 1)) hc (by simp [nd]) (by simp [nd]) (by
      simp only [mem_branchNoms2, nd, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨e, rfl, he⟩; simp at he)
  have hs₂ : Step c nd' [⟨nd'.entries ++
      [⟨.at1 0 (.at2 2 (.dia2 (.nom2 3))), true⟩, ⟨.at1 0 (.at2 3 (.nom2 1)), false⟩],
      nd'.expandedDia1, .at1 0 (.at2 2 (.dia2 (.nom2 1))) :: nd'.expandedDia2⟩] :=
    .dia2d c nd' 0 2 3 (.nom2 1) hc (by simp [nd']) (by simp [nd', nd]) (by
      simp only [mem_branchNoms2, nd', nd, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨e, rfl | rfl | rfl, he⟩ <;> simp at he)
  exact ⟨nd, nd', hs₁, by simp [nd'], by simp [nd', nd], by simp [nd'], by simp [nd', nd],
    ⟨_, hs₂⟩⟩

private def hasNom1B (j : ℕ) : HplFormula ℕ ℕ ℕ → Bool
  | .prop _ | .nom2 _ => false
  | .nom1 i => decide (i = j)
  | .neg φ | .dia1 φ | .dia2 φ | .at2 _ φ => hasNom1B j φ
  | .and φ ψ => hasNom1B j φ || hasNom1B j ψ
  | .at1 i φ => decide (i = j) || hasNom1B j φ

private def hasNom2B (b : ℕ) : HplFormula ℕ ℕ ℕ → Bool
  | .prop _ | .nom1 _ => false
  | .nom2 a => decide (a = b)
  | .neg φ | .dia1 φ | .dia2 φ | .at1 _ φ => hasNom2B b φ
  | .and φ ψ => hasNom2B b φ || hasNom2B b ψ
  | .at2 a φ => decide (a = b) || hasNom2B b φ

private lemma hasNom1B_eq_true_iff (j : ℕ) (φ : HplFormula ℕ ℕ ℕ) :
    hasNom1B j φ = true ↔ j ∈ φ.noms1 := by
  induction φ with
  | prop _ | nom2 _ => simp [hasNom1B]
  | nom1 i =>
    simp only [hasNom1B, decide_eq_true_eq, noms1_nom1, Set.mem_singleton_iff]
    exact eq_comm
  | neg ψ ih | dia1 ψ ih | dia2 ψ ih | at2 _ ψ ih => simpa [hasNom1B] using ih
  | and ψ χ ih₁ ih₂ => simp [hasNom1B, ih₁, ih₂]
  | at1 i ψ ih =>
    simp only [hasNom1B, Bool.or_eq_true, decide_eq_true_eq, ih, noms1_at1, Set.mem_insert_iff]
    exact or_congr_left eq_comm

private lemma hasNom2B_eq_true_iff (b : ℕ) (φ : HplFormula ℕ ℕ ℕ) :
    hasNom2B b φ = true ↔ b ∈ φ.noms2 := by
  induction φ with
  | prop _ | nom1 _ => simp [hasNom2B]
  | nom2 a =>
    simp only [hasNom2B, decide_eq_true_eq, noms2_nom2, Set.mem_singleton_iff]
    exact eq_comm
  | neg ψ ih | dia1 ψ ih | dia2 ψ ih | at1 _ ψ ih => simpa [hasNom2B] using ih
  | and ψ χ ih₁ ih₂ => simp [hasNom2B, ih₁, ih₂]
  | at2 a ψ ih =>
    simp only [hasNom2B, Bool.or_eq_true, decide_eq_true_eq, ih, noms2_at2, Set.mem_insert_iff]
    exact or_congr_left eq_comm

private lemma findIdx_append_left_of_exists {α : Type*} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), (∃ x ∈ l₁, p x = true) → (l₁ ++ l₂).findIdx p = l₁.findIdx p
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | a :: tl, l₂, h => by
    simp only [List.cons_append, List.findIdx_cons]
    cases ha : p a
    · rcases h with ⟨x, hx, hpx⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · simp [ha] at hpx
      · exact congrArg Nat.succ (findIdx_append_left_of_exists p tl l₂ ⟨x, htl, hpx⟩)
    · rfl

private lemma findIdx_lt_of_exists {α : Type*} (p : α → Bool) :
    ∀ (l : List α), (∃ x ∈ l, p x = true) → l.findIdx p < l.length
  | [], ⟨_, hm, _⟩ => by cases hm
  | a :: tl, h => by
    simp only [List.findIdx_cons, List.length_cons]
    cases ha : p a
    · rcases h with ⟨x, hx, hpx⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · simp [ha] at hpx
      · exact Nat.succ_lt_succ (findIdx_lt_of_exists p tl ⟨x, htl, hpx⟩)
    · exact Nat.zero_lt_succ _

private lemma findIdx_append_right_of_forall {α : Type*} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), (∀ x ∈ l₁, p x = false) →
      (l₁ ++ l₂).findIdx p = l₁.length + l₂.findIdx p
  | [], l₂, _ => by simp
  | a :: tl, l₂, h => by
    have ha : p a = false := h a List.mem_cons_self
    have ih := findIdx_append_right_of_forall p tl l₂ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, List.findIdx_cons, ha, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, ih]
    omega

private def firstPos1 (l : List (TabEntry ℕ ℕ ℕ)) (j : ℕ) : ℕ :=
  l.findIdx (fun e ↦ hasNom1B j e.formula)

private def firstPos2 (l : List (TabEntry ℕ ℕ ℕ)) (b : ℕ) : ℕ :=
  l.findIdx (fun e ↦ hasNom2B b e.formula)

private lemma infRootBody_no_sub_prop1_or_2 {φ : HplFormula ℕ ℕ ℕ}
    (hq : IsQuasiSubformula φ (infRootBody 0 1 2)) :
    (∀ ψ, φ = .neg (.neg ψ) → ψ ≠ .prop 1 ∧ ψ ≠ .prop 2) ∧
    (∀ ψ₁ ψ₂, φ = .and ψ₁ ψ₂ → ψ₁ ≠ .prop 1 ∧ ψ₁ ≠ .prop 2 ∧ ψ₂ ≠ .prop 1 ∧ ψ₂ ≠ .prop 2) ∧
    (∀ ψ, φ = .dia1 ψ → ψ ≠ .prop 1) ∧ (∀ ψ, φ = .dia2 ψ → ψ ≠ .prop 2) ∧
    (∀ j ψ, φ ≠ .at1 j ψ) ∧ (∀ b ψ, φ ≠ .at2 b ψ) := by
  have hsub : φ ∈ (infRootBody (0 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ).subformulas ∨
      ∃ χ, φ = .neg χ ∧ χ ∈ (infRootBody (0 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ).subformulas := hq
  rcases hsub with hs | ⟨χ, rfl, hs⟩ <;>
    · simp only [infRootBody_def, box1_def, box2_def, subformulas_and, subformulas_dia1,
        subformulas_neg, subformulas_dia2, subformulas_prop, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff, or_assoc] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma infRoot_pos_inv {T : List Bool → Option (TableauNode ℕ ℕ ℕ)}
    (hT : IsDerivationTableau .hpl (infRootFormula 0 0 0 1 2) T) :
    ∀ p nd, T p = some nd →
      (∀ j a, ⟨.at1 j (.at2 a (.prop 2)), false⟩ ∈ nd.entries →
        firstPos2 nd.entries a < firstPos1 nd.entries j ∧ j ∈ branchNoms1 nd.entries) ∧
      (∀ i b, ⟨.at1 i (.at2 b (.prop 1)), false⟩ ∈ nd.entries →
        firstPos1 nd.entries i < firstPos2 nd.entries b ∧ b ∈ branchNoms2 nd.entries) := by
  intro p nd hp
  induction p using List.reverseRecOn generalizing nd with
  | nil =>
    rw [((isDerivationTableau_def .hpl _ T).mp hT).1] at hp; cases hp
    refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩ <;> simp [infRootFormula_def, infRootBody_def] at h
  | append_singleton q b ih =>
    obtain ⟨nd₀, hq⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[b], rfl⟩ (by rw [hp]; rfl))
    obtain ⟨ih1, ih2⟩ := ih nd₀ hq
    obtain ⟨ch, hstep, hmem⟩ := derivation_step_of_succ hT hq hp
    have hpre : nd₀.entries <+: nd.entries := step_entries_isPrefix hstep hmem
    have hq_sub : ∀ {j a φ acc}, ⟨.at1 j (.at2 a φ), acc⟩ ∈ nd₀.entries →
        IsQuasiSubformula φ (infRootBody 0 1 2) := fun {j a φ acc} hm ↦
      (isQuasiSubformula_and_isAcc_false_of_mem_branchSet_hpl hT
        ((mem_branchSet_finite T q _).mpr ⟨q, List.prefix_refl q, nd₀, hq, hm⟩)).2
    have hno1 : ∀ {i k acc}, ⟨.at1 i (.nom1 k), acc⟩ ∈ nd₀.entries → False := by
      intro i k acc hm
      have hk := mem_noms1_of_entrySetHasFormula_at1_nom1 hT (b := .finite q)
        ⟨acc, (mem_branchSet_finite T q _).mpr ⟨q, List.prefix_refl q, nd₀, hq, hm⟩⟩
      simp at hk
    have hno2 : ∀ {a c' acc}, ⟨.at2 a (.nom2 c'), acc⟩ ∈ nd₀.entries → False :=
      fun {a c' acc} hm ↦ by
      have hc' := mem_noms2_of_entrySetHasFormula_at2_nom2 hT (b := .finite q)
        ⟨acc, (mem_branchSet_finite T q _).mpr ⟨q, List.prefix_refl q, nd₀, hq, hm⟩⟩
      simp at hc'
    have hfp1_pre : ∀ {l₁ l₂ : List (TabEntry ℕ ℕ ℕ)} {j},
        l₁ <+: l₂ → j ∈ branchNoms1 l₁ → firstPos1 l₂ j = firstPos1 l₁ j :=
      fun {l₁ l₂} j ⟨t, ht⟩ h ↦ by
      rw [← ht]
      rcases mem_branchNoms1.mp h with ⟨e, he, hin⟩
      dsimp only [firstPos1]
      exact findIdx_append_left_of_exists _ _ t ⟨e, he, (hasNom1B_eq_true_iff _ _).mpr hin⟩
    have hfp2_pre : ∀ {l₁ l₂ : List (TabEntry ℕ ℕ ℕ)} {a}, l₁ <+: l₂ → a ∈ branchNoms2 l₁ →
        firstPos2 l₂ a = firstPos2 l₁ a := fun {l₁ l₂} a ⟨t, ht⟩ h ↦ by
      rw [← ht]
      rcases mem_branchNoms2.mp h with ⟨e, he, han⟩
      dsimp only [firstPos2]
      exact findIdx_append_left_of_exists _ _ t ⟨e, he, (hasNom2B_eq_true_iff _ _).mpr han⟩
    have lift1 : ∀ j a, ⟨.at1 j (.at2 a (.prop 2)), false⟩ ∈ nd₀.entries →
        firstPos2 nd.entries a < firstPos1 nd.entries j ∧ j ∈ branchNoms1 nd.entries := by
      intro j a hm
      obtain ⟨hlt, hj⟩ := ih1 j a hm
      rw [hfp2_pre hpre (mem_branchNoms2.mpr ⟨_, hm, by simp⟩), hfp1_pre hpre hj]
      exact ⟨hlt, branchNoms1_mono hpre.subset hj⟩
    have lift2 : ∀ i b', ⟨.at1 i (.at2 b' (.prop 1)), false⟩ ∈ nd₀.entries →
        firstPos1 nd.entries i < firstPos2 nd.entries b' ∧ b' ∈ branchNoms2 nd.entries := by
      intro i b' hm
      obtain ⟨hlt, hb'⟩ := ih2 i b' hm
      rw [hfp1_pre hpre (mem_branchNoms1.mpr ⟨_, hm, by simp⟩), hfp2_pre hpre hb']
      exact ⟨hlt, branchNoms2_mono hpre.subset hb'⟩
    cases hstep with
    | negNeg _ _ φ _ hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have ⟨hne1, hne2⟩ := (infRootBody_no_sub_prop1_or_2 (hq_sub hm)).1 φ rfl
      refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
        · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hm'
          rcases hm' with hm' | hm'
          · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
          · cases hm'; first | exact False.elim (hne2 rfl) | exact False.elim (hne1 rfl)
    | and _ _ φ ψ _ hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have ⟨h1, h2, h3, h4⟩ := (infRootBody_no_sub_prop1_or_2 (hq_sub hm)).2.1 φ ψ rfl
      refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
        · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hm'
          rcases hm' with hm' | hm' | hm'
          · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
          · cases hm'; first | exact False.elim (h2 rfl) | exact False.elim (h1 rfl)
          · cases hm'; first | exact False.elim (h4 rfl) | exact False.elim (h3 rfl)
    | negAnd _ _ _ _ _ _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
        · refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
            · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hm'
              rcases hm' with hm' | hm'
              · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
              · cases hm'
    | dia1 i j a φ hm _ hfresh =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have hne1 := (infRootBody_no_sub_prop1_or_2 (hq_sub hm)).2.2.1 φ rfl
      have ha : a ∈ branchNoms2 nd₀.entries := mem_branchNoms2.mpr ⟨_, hm, by simp⟩
      refine ⟨fun j' a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm'
        · exact lift1 j' a' hm'
        · cases hm'
        · cases hm'
          have ha_lt : firstPos2 (nd₀.entries ++ [⟨.at1 i (.dia1 (.nom1 j)), true⟩,
              ⟨.at1 j (.at2 a (.prop 2)), false⟩]) a < nd₀.entries.length := by
            rw [hfp2_pre hpre ha]
            rcases mem_branchNoms2.mp ha with ⟨e, he, han⟩
            exact findIdx_lt_of_exists _ _ ⟨e, he, (hasNom2B_eq_true_iff _ _).mpr han⟩
          have hj_ge : nd₀.entries.length ≤ firstPos1 (nd₀.entries ++
              [⟨.at1 i (.dia1 (.nom1 j)), true⟩, ⟨.at1 j (.at2 a (.prop 2)), false⟩]) j := by
            have hfa : ∀ e ∈ nd₀.entries, hasNom1B j e.formula = false := fun e he ↦ by
              cases hv : hasNom1B j e.formula
              · rfl
              · exact False.elim (hfresh (mem_branchNoms1.mpr
                  ⟨e, he, (hasNom1B_eq_true_iff _ _).mp hv⟩))
            rw [firstPos1, findIdx_append_right_of_forall _ _ _ hfa]; exact Nat.le_add_right _ _
          exact ⟨lt_of_lt_of_le ha_lt hj_ge,
            mem_branchNoms1.mpr ⟨⟨.at1 j (.at2 a (.prop 2)), false⟩, by simp, by simp⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm'
        · exact lift2 i' b' hm'
        · cases hm'
        · cases hm'; exact False.elim (hne1 rfl)
    | dia2 i a b' φ _ hm _ hfresh =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have hne2 := (infRootBody_no_sub_prop1_or_2 (hq_sub hm)).2.2.2.1 φ rfl
      have hi : i ∈ branchNoms1 nd₀.entries := mem_branchNoms1.mpr ⟨_, hm, by simp⟩
      refine ⟨fun j' a' hm' ↦ ?_, fun i' b'' hm' ↦ ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm'
        · exact lift1 j' a' hm'
        · cases hm'
        · cases hm'; exact False.elim (hne2 rfl)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm'
        · exact lift2 i' b'' hm'
        · cases hm'
        · cases hm'
          have hi_lt : firstPos1 (nd₀.entries ++ [⟨.at2 a (.dia2 (.nom2 b')), false⟩,
              ⟨.at1 i (.at2 b' (.prop 1)), false⟩]) i < nd₀.entries.length := by
            rw [hfp1_pre hpre hi]
            rcases mem_branchNoms1.mp hi with ⟨e, he, hin⟩
            exact findIdx_lt_of_exists _ _ ⟨e, he, (hasNom1B_eq_true_iff _ _).mpr hin⟩
          have hb_ge : nd₀.entries.length ≤ firstPos2 (nd₀.entries ++
              [⟨.at2 a (.dia2 (.nom2 b')), false⟩, ⟨.at1 i (.at2 b' (.prop 1)), false⟩]) b' := by
            have hfa : ∀ e ∈ nd₀.entries, hasNom2B b' e.formula = false := fun e he ↦ by
              cases hv : hasNom2B b' e.formula
              · rfl
              · exact False.elim (hfresh (mem_branchNoms2.mpr
                  ⟨e, he, (hasNom2B_eq_true_iff _ _).mp hv⟩))
            rw [firstPos2, findIdx_append_right_of_forall _ _ _ hfa]; exact Nat.le_add_right _ _
          exact ⟨lt_of_lt_of_le hi_lt hb_ge,
            mem_branchNoms2.mpr ⟨⟨.at1 i (.at2 b' (.prop 1)), false⟩, by simp, by simp⟩⟩
    | dia2d _ _ _ _ hc => exact False.elim (hc rfl)
    | negDia2d _ _ _ _ _ _ hc => exact False.elim (hc rfl)
    | bridge1 _ _ _ _ hc => cases hc
    | dec _ _ _ _ hc => rcases hc with h | h <;> cases h
    | at1 _ j _ φ _ hm _ =>
      exact False.elim ((infRootBody_no_sub_prop1_or_2 (hq_sub hm)).2.2.2.2.1 j φ rfl)
    | at2 _ _ b' φ _ hm _ =>
      exact False.elim ((infRootBody_no_sub_prop1_or_2 (hq_sub hm)).2.2.2.2.2 b' φ rfl)
    | id1 _ _ _ _ _ _ _ hm₂ => exact False.elim (hno1 hm₂)
    | id1' _ _ _ _ _ _ _ hm₂ => exact False.elim (hno1 hm₂)
    | id2 _ _ _ _ _ _ _ hm₂ => exact False.elim (hno2 hm₂)
    | id2' _ _ _ _ _ _ _ hm₂ => exact False.elim (hno2 hm₂)
    | red1 _ _ _ _ hs _ _ =>
      rcases isNom1Lit_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
          refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
            · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hm'
              rcases hm' with hm' | hm'
              · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
              · cases hm'
    | red2 _ _ _ _ ht _ _ =>
      rcases isNom2Lit_iff.mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
          refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
            · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hm'
              rcases hm' with hm' | hm'
              · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
              · cases hm'
    | negDia1 _ _ _ _ _ _ _ _ _ | negDia2 _ _ _ _ _ _ _ _ _ _ | negAt1 _ _ _ _ _ _ _
    | negAt2 _ _ _ _ _ _ _ | neg1 _ _ _ _ _ | neg2 _ _ _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      refine ⟨fun j a' hm' ↦ ?_, fun i' b' hm' ↦ ?_⟩ <;>
        · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hm'
          rcases hm' with hm' | hm'
          · first | exact lift1 j a' hm' | exact lift2 i' b' hm'
          · cases hm'

/-- Joint non-vacuity of `model_existence_hpl` on an infinite, open, saturated maximal branch of
`fairTableau .hpl` rooted at `infRootFormula 0 0 0 1 2`, with nonempty `canonR1` and
`canonR2Hpl`. -/
theorem exists_fairTableau_hpl_infinite_open_saturated_branch :
    ∃ (f : ℕ → Bool),
      let T := fairTableau .hpl (infRootFormula (0 : ℕ) 0 0 1 2)
      IsDerivationTableau .hpl (infRootFormula (0 : ℕ) 0 0 1 2) T ∧
      IsMaximalBranch T (.infinite f) ∧ ¬ IsClosedBranch T (.infinite f) ∧
      IsSaturated .hpl (BranchSet T (.infinite f)) ∧
      (canonR1 (BranchSet T (.infinite f))).Nonempty ∧
      (canonR2Hpl (BranchSet T (.infinite f))).Nonempty ∧
      Satisfies (canonR1 (BranchSet T (.infinite f)))
        (canonR2Hpl (BranchSet T (.infinite f)))
        (canonValP (BranchSet T (.infinite f)))
        (canonValN1 T (.infinite f) (isDerivationTableau_fairTableau .hpl _))
        (canonValN2 T (.infinite f) (isDerivationTableau_fairTableau .hpl _))
        (canonW1Mk (mem_branchSetNoms1_root (isDerivationTableau_fairTableau .hpl _) (.infinite f)),
         canonW2Mk (mem_branchSetNoms2_root (isDerivationTableau_fairTableau .hpl _) (.infinite f)))
        (infRootBody 0 1 2) := by
  let r := infRootFormula (0 : ℕ) 0 0 1 2
  let T := fairTableau .hpl r
  have hT := isDerivationTableau_fairTableau .hpl r
  have hnot_cl : ¬ IsClosedTableau T := by
    intro hclosed
    have hsat_root : Satisfies (Set.univ : SetRel Unit Unit) Set.univ (fun (_ : ℕ) ↦ Set.univ)
        (fun (_ : ℕ) ↦ ()) (fun (_ : ℕ) ↦ ()) ((), ()) (infRootBody 0 1 2) := by
      simp [infRootBody_def, box1_def, box2_def]
    have hfin : ∀ b, IsMaximalBranch T b → ∃ p, b = .finite p :=
      fun _ hb ↦ closedTableau_branches_finite hT hclosed hb
    obtain ⟨p, nd, _, _, hmax, hp, hfaith⟩ := exists_maxBranch_faithful hT hfin hsat_root
    have hopen : ¬ IsClosedEntries nd.entries :=
      not_isClosedEntries_of_isFaithfulEntries (isDerivationTableau_isEntryShape hT p nd hp) hfaith
    exact hopen ((isClosedBranch_finite_iff hT hp).mp (hclosed (.finite p) hmax))
  rw [isClosedTableau_def] at hnot_cl; push Not at hnot_cl
  obtain ⟨b, hb, hopen⟩ := hnot_cl
  have hsat : IsSaturated .hpl (BranchSet T b) := isSaturated_branchSet_fairTableau .hpl r hb hopen
  have hinf : ∃ f, b = .infinite f := by
    cases b with
    | infinite f => exact ⟨f, rfl⟩
    | finite p =>
      exfalso
      obtain ⟨nd, hp⟩ := Option.isSome_iff_exists.mp hb.isBranch
      have hS := branchSet_finite_eq hT hp
      obtain ⟨hinv1, hinv2⟩ := infRoot_pos_inv hT p nd hp
      have hroot := root_mem_branchSet hT (.finite p)
      have h12 := hsat.and ⟨false, hroot⟩
      have h34 := hsat.and ⟨false, h12.1⟩
      obtain ⟨i₀, hi₀_acc, _⟩ := hsat.dia1 h34.1
      have hstep : ∀ i : ℕ, ⟨.at1 0 (.dia1 (.nom1 i)), true⟩ ∈ BranchSet T (.finite p) →
          ∃ j : ℕ, ⟨.at1 0 (.dia1 (.nom1 j)), true⟩ ∈ BranchSet T (.finite p) ∧
            firstPos1 nd.entries i < firstPos1 nd.entries j ∧ j ∈ branchNoms1 nd.entries := by
        intro i hi_acc
        obtain ⟨a, ha_acc, ha_prop⟩ := hsat.dia2 (hsat.box1 ⟨false, h34.2⟩ ⟨true, hi_acc⟩)
        obtain ⟨j, hj_acc, hj_prop⟩ := hsat.dia1 (hsat.box2 ⟨false, h12.2⟩ ⟨false, ha_acc⟩)
        have hj_nd : ⟨.at1 j (.at2 a (.prop 2)), false⟩ ∈ nd.entries := by
          rw [hS] at hj_prop; exact hj_prop
        have ha_nd : ⟨.at1 i (.at2 a (.prop 1)), false⟩ ∈ nd.entries := by
          rw [hS] at ha_prop; exact ha_prop
        obtain ⟨hlt2, hj_mem⟩ := hinv1 j a hj_nd
        exact ⟨j, hj_acc, lt_trans (hinv2 i a ha_nd).1 hlt2, hj_mem⟩
      let State := { j : ℕ // ⟨.at1 0 (.dia1 (.nom1 j)), true⟩ ∈ BranchSet T (.finite p) ∧
        j ∈ branchNoms1 nd.entries }
      let next (s : State) : State :=
        let h := hstep s.1 s.2.1
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
      let seq : ℕ → State := Nat.rec
        ⟨i₀, hi₀_acc, mem_branchNoms1.mpr ⟨⟨.at1 0 (.dia1 (.nom1 i₀)), true⟩,
          by rw [hS] at hi₀_acc; exact hi₀_acc, by simp⟩⟩
        (fun _ s ↦ next s)
      have hmono : ∀ n, n ≤ firstPos1 nd.entries (seq n).1 := by
        intro n; induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have hlt := (Classical.choose_spec (hstep (seq n).1 (seq n).2.1)).2.1
          change n + 1 ≤ firstPos1 nd.entries (next (seq n)).1
          change firstPos1 nd.entries (seq n).1 < firstPos1 nd.entries (next (seq n)).1 at hlt
          omega
      have hlt_len : firstPos1 nd.entries (seq nd.entries.length).1 < nd.entries.length := by
        rcases mem_branchNoms1.mp (seq nd.entries.length).2.2 with ⟨e, he, hin⟩
        exact findIdx_lt_of_exists _ _ ⟨e, he, (hasNom1B_eq_true_iff _ _).mpr hin⟩
      have hge_len := hmono nd.entries.length
      omega
  rcases hinf with ⟨f, rfl⟩
  let S := BranchSet T (.infinite f)
  have hroot_mem := root_mem_branchSet hT (.infinite f)
  have h12 := hsat.and ⟨false, hroot_mem⟩
  have h34 := hsat.and ⟨false, h12.1⟩
  obtain ⟨i₀, hi₀_acc, _⟩ := hsat.dia1 h34.1
  obtain ⟨a₀, ha₀_acc, _⟩ := hsat.dia2 (hsat.box1 ⟨false, h34.2⟩ ⟨true, hi₀_acc⟩)
  have hur1 : urfather1 S 0 = 0 := by
    apply urfather1_eq_self; rintro ⟨k, hk⟩; rw [mem_urSet1] at hk
    rcases hk with ⟨_, hmem, _⟩
    have hm := mem_noms1_of_entrySetHasFormula_at1_nom1 hT hmem; simp at hm
  have hur2 : urfather2 S 0 = 0 := by
    apply urfather2_eq_self; rintro ⟨c', hc'⟩; rw [mem_urSet2] at hc'
    rcases hc' with ⟨_, hmem, _⟩
    have hm := mem_noms2_of_entrySetHasFormula_at2_nom2 hT hmem; simp at hm
  have hr1 : (canonW1Mk (mem_branchSetNoms1_root hT (.infinite f)),
      canonW1Mk ((mem_branchSetNoms1 (i := i₀)).mpr ⟨_, hi₀_acc, by simp⟩)) ∈ canonR1 S := by
    rw [mem_canonR1]
    exact ⟨i₀, rfl, ⟨true, by rw [canonW1Mk_val, hur1]; exact hi₀_acc⟩⟩
  have hr2 : (canonW2Mk (mem_branchSetNoms2_root hT (.infinite f)),
      canonW2Mk ((mem_branchSetNoms2 (a := a₀)).mpr ⟨_, ha₀_acc, by simp⟩)) ∈ canonR2Hpl S := by
    rw [mem_canonR2Hpl]
    exact ⟨a₀, rfl, ⟨false, by rw [canonW2Mk_val, hur2]; exact ha₀_acc⟩⟩
  exact ⟨f, hT, hb, hopen, hsat, ⟨_, hr1⟩, ⟨_, hr2⟩,
    model_existence_hpl hT hopen hsat hroot_mem⟩

/-- Witness formula `◇₁ □₂ ¬1 ∧ ◇₂ 1` whose canonical dependent model on an open saturated
`fairTableau` branch is finite, open, saturated, and exhibits non-constant decreasingness. -/
def decWitnessBody : HplFormula ℕ ℕ ℕ :=
  .and (.dia1 (.box2 (.neg (.nom2 1)))) (.dia2 (.nom2 1))

/-- Definitional expansion of `HplFormula.decWitnessBody`. -/
lemma decWitnessBody_def :
    decWitnessBody = .and (.dia1 (.box2 (.neg (.nom2 1)))) (.dia2 (.nom2 1)) := rfl

/-- First-dimension nominal occurrences in `decWitnessBody` are empty. -/
@[simp, grind =]
theorem noms1_decWitnessBody : decWitnessBody.noms1 = ∅ := by
  simp [decWitnessBody_def, box2_def]

/-- Second-dimension nominal occurrences in `decWitnessBody` are `{1}`. -/
@[simp, grind =]
theorem noms2_decWitnessBody : decWitnessBody.noms2 = {1} := by
  simp [decWitnessBody_def, box2_def]

private lemma step_entries_toFinset_card_lt {P : Type u} {N₁ : Type v} {N₂ : Type w}
    [DecidableEq P] [DecidableEq N₁] [DecidableEq N₂]
    {c : HybridCalculus} {nd : TableauNode P N₁ N₂} {ch : List (TableauNode P N₁ N₂)}
    (hstep : Step c nd ch) {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ ch) :
    nd.entries.toFinset.card < nd'.entries.toFinset.card := by
  have hsub : nd.entries.toFinset ⊆ nd'.entries.toFinset := fun e he ↦ by
    rw [List.mem_toFinset] at he ⊢; exact hstep.entries_subset hmem e he
  have hnew : ∃ e ∈ nd'.entries, e ∉ nd.entries := by
    cases hstep with
    | and _ _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases hn with ⟨e, he, hnot⟩
      exact ⟨e, by simp only [appendNew_entries, List.mem_append]; exact Or.inr he, hnot⟩
    | negAnd _ _ _ _ _ _ hn₁ hn₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨_, by simp, hn₁⟩
      · exact ⟨_, by simp, hn₂⟩
    | dia1 i j _ _ _ _ hf =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨⟨.at1 i (.dia1 (.nom1 j)), true⟩, by simp,
        fun hm ↦ hf (mem_branchNoms1.mpr ⟨_, hm, by simp⟩)⟩
    | dia2 _ a b _ _ _ _ hf =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨⟨.at2 a (.dia2 (.nom2 b)), false⟩, by simp,
        fun hm ↦ hf (mem_branchNoms2.mpr ⟨_, hm, by simp⟩)⟩
    | dia2d i a b _ _ _ _ hf =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩, by simp,
        fun hm ↦ hf (mem_branchNoms2.mpr ⟨_, hm, by simp⟩)⟩
    | negNeg _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
    | at1 _ _ _ _ _ _ hn | at2 _ _ _ _ _ _ hn | negAt1 _ _ _ _ _ _ hn
    | negAt2 _ _ _ _ _ _ hn | red1 _ _ _ _ _ _ hn | red2 _ _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
    | neg1 _ _ _ _ hn | neg2 _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
    | negDia1 _ _ _ _ _ _ _ _ hn | id1' _ _ _ _ _ _ _ _ hn | id2' _ _ _ _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
    | negDia2 _ _ _ _ _ _ _ _ _ hn | negDia2d _ _ _ _ _ _ _ _ _ hn
    | id1 _ _ _ _ _ _ _ _ _ hn | id2 _ _ _ _ _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
    | dec _ _ _ _ _ _ _ hn | bridge1 _ _ _ _ _ _ _ hn =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ⟨_, by simp, hn⟩
  rcases hnew with ⟨e, he', he⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ he ?_⟩)
  rw [← List.mem_toFinset, hEq, List.mem_toFinset]; exact he'

private def DecWitnessEntry (l : List (TabEntry ℕ ℕ ℕ)) (e : TabEntry ℕ ℕ ℕ) : Prop :=
  e = ⟨.at1 0 (.at2 0 decWitnessBody), false⟩ ∨
  e = ⟨.at1 0 (.at2 0 (.dia1 (.box2 (.neg (.nom2 1))))), false⟩ ∨
  e = ⟨.at1 0 (.at2 0 (.dia2 (.nom2 1))), false⟩ ∨
  e = ⟨.at1 0 (.at2 1 (.nom2 1)), false⟩ ∨
  e = ⟨.at2 1 (.nom2 1), false⟩ ∨
  (∃ i₁, i₁ ≠ 0 ∧ ⟨.at1 0 (.dia1 (.nom1 i₁)), true⟩ ∈ l ∧
    (e = ⟨.at1 0 (.dia1 (.nom1 i₁)), true⟩ ∨
     e = ⟨.at1 i₁ (.at2 0 (.box2 (.neg (.nom2 1)))), false⟩)) ∨
  (∃ b₁, b₁ ≠ 0 ∧ b₁ ≠ 1 ∧ ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₁))), true⟩ ∈ l ∧
    (e = ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₁))), true⟩ ∨
     e = ⟨.at1 0 (.at2 b₁ (.nom2 1)), false⟩ ∨
     e = ⟨.at2 b₁ (.nom2 1), false⟩))

private def DecWitnessNodeInv (nd : TableauNode ℕ ℕ ℕ) : Prop :=
  ⟨.at1 0 (.at2 0 decWitnessBody), false⟩ ∈ nd.entries ∧
  ((∃ i₁, ⟨.at1 0 (.dia1 (.nom1 i₁)), true⟩ ∈ nd.entries) →
    .at1 0 (.at2 0 (.dia1 (.box2 (.neg (.nom2 1))))) ∈ nd.expandedDia1) ∧
  (∀ i₁ i₂, ⟨.at1 0 (.dia1 (.nom1 i₁)), true⟩ ∈ nd.entries →
    ⟨.at1 0 (.dia1 (.nom1 i₂)), true⟩ ∈ nd.entries → i₁ = i₂) ∧
  ((∃ b₁, ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₁))), true⟩ ∈ nd.entries) →
    .at1 0 (.at2 0 (.dia2 (.nom2 1))) ∈ nd.expandedDia2) ∧
  (∀ b₁ b₂, ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₁))), true⟩ ∈ nd.entries →
    ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₂))), true⟩ ∈ nd.entries → b₁ = b₂) ∧
  ∀ e ∈ nd.entries, DecWitnessEntry nd.entries e

private lemma decWitnessEntry_mono {l l' : List (TabEntry ℕ ℕ ℕ)}
    (hsub : ∀ e ∈ l, e ∈ l') {e : TabEntry ℕ ℕ ℕ} (h : DecWitnessEntry l e) :
    DecWitnessEntry l' e := by
  rcases h with h | h | h | h | h | ⟨i₁, hi₁, hm, h⟩ | ⟨b₁, hb₁0, hb₁1, hm, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, hsub _ hm, h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b₁, hb₁0, hb₁1, hsub _ hm, h⟩)))))

private lemma decWitnessNodeInv_appendNew {nd : TableauNode ℕ ℕ ℕ}
    {newE : List (TabEntry ℕ ℕ ℕ)} (hnd : DecWitnessNodeInv nd)
    (hno1 : ∀ e ∈ newE, ∀ i, e ≠ ⟨.at1 0 (.dia1 (.nom1 i)), true⟩)
    (hno2 : ∀ e ∈ newE, ∀ b, e ≠ ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b))), true⟩)
    (hnew : ∀ e ∈ newE, DecWitnessEntry nd.entries e) :
    DecWitnessNodeInv (appendNew nd newE) := by
  rcases hnd with ⟨hroot, hex1, huniq1, hex2, huniq2, hall⟩
  have hsub : ∀ e ∈ nd.entries, e ∈ (appendNew nd newE).entries := fun e he ↦ by
    simp only [appendNew_entries, List.mem_append]; exact Or.inl he
  refine ⟨hsub _ hroot, fun ⟨i', hm⟩ ↦ ?_, fun i₁ i₂ hm₁ hm₂ ↦ ?_,
    fun ⟨b', hm⟩ ↦ ?_, fun b₁ b₂ hm₁ hm₂ ↦ ?_, fun e he ↦ ?_⟩
  · simp only [appendNew_entries, List.mem_append] at hm
    exact hm.elim (fun h ↦ hex1 ⟨i', h⟩) fun h ↦ False.elim (hno1 _ h i' rfl)
  · simp only [appendNew_entries, List.mem_append] at hm₁ hm₂
    exact huniq1 i₁ i₂ (hm₁.resolve_right fun h ↦ hno1 _ h i₁ rfl)
      (hm₂.resolve_right fun h ↦ hno1 _ h i₂ rfl)
  · simp only [appendNew_entries, List.mem_append] at hm
    exact hm.elim (fun h ↦ hex2 ⟨b', h⟩) fun h ↦ False.elim (hno2 _ h b' rfl)
  · simp only [appendNew_entries, List.mem_append] at hm₁ hm₂
    exact huniq2 b₁ b₂ (hm₁.resolve_right fun h ↦ hno2 _ h b₁ rfl)
      (hm₂.resolve_right fun h ↦ hno2 _ h b₂ rfl)
  · simp only [appendNew_entries, List.mem_append] at he
    exact decWitnessEntry_mono hsub (he.elim (hall e) (hnew e))

private lemma decWitnessNodeInv_appendNew_singleton {nd : TableauNode ℕ ℕ ℕ}
    (hnd : DecWitnessNodeInv nd) {e₀ : TabEntry ℕ ℕ ℕ}
    (hno1 : ∀ i, e₀ ≠ ⟨.at1 0 (.dia1 (.nom1 i)), true⟩)
    (hno2 : ∀ b, e₀ ≠ ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b))), true⟩)
    (he₀ : DecWitnessEntry nd.entries e₀) :
    DecWitnessNodeInv (appendNew nd [e₀]) :=
  decWitnessNodeInv_appendNew hnd
    (fun _ he i ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact he ▸ hno1 i)
    (fun _ he b ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact he ▸ hno2 b)
    (fun _ he ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact he ▸ he₀)

private lemma decWitnessNodeInv_of_derivation {c : HybridCalculus} (hc : c ≠ .hpl)
    {T : List Bool → Option (TableauNode ℕ ℕ ℕ)}
    (hT : IsDerivationTableau c (.at1 0 (.at2 0 decWitnessBody)) T) :
    ∀ p nd, T p = some nd → DecWitnessNodeInv nd := by
  refine node_inv_of_derivation hT DecWitnessNodeInv ?_ ?_
  · refine ⟨List.mem_cons_self, fun ⟨_, hm⟩ ↦ ?_, fun _ _ hm _ ↦ ?_, fun ⟨_, hm⟩ ↦ ?_,
      fun _ _ hm _ ↦ ?_, fun e he ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp [decWitnessBody_def] at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp [decWitnessBody_def] at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp [decWitnessBody_def] at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp [decWitnessBody_def] at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact Or.inl he
  · intro nd ch nd' hstep hmem hnd
    have hsub := hstep.entries_subset hmem
    rcases hnd with ⟨hroot, hex1, huniq1, hex2, huniq2, hall⟩
    have hnd0 : DecWitnessNodeInv nd := ⟨hroot, hex1, huniq1, hex2, huniq2, hall⟩
    cases hstep with
    | and _ _ _ _ _ hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
        try (cases h; done)
      cases h
      refine decWitnessNodeInv_appendNew hnd0
        (fun e he i' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [box2_def])
        (fun e he b' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [box2_def])
        fun e he ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | dia1 _ j _ _ hm hun hfresh =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
        try (cases h; done)
      cases h
      have hj0 : j ≠ 0 := fun hEq ↦ hfresh (hEq ▸ mem_branchNoms1.mpr ⟨_, hroot, by simp⟩)
      have hnone : ∀ i', ⟨.at1 0 (.dia1 (.nom1 i')), true⟩ ∉ nd.entries :=
        fun i' hm' ↦ hun (hex1 ⟨i', hm'⟩)
      refine ⟨hsub _ hroot, fun _ ↦ List.mem_cons_self, fun i₁ i₂ hm₁ hm₂ ↦ ?_,
        fun ⟨b', hm'⟩ ↦ ?_, fun b₁ b₂ hm₁ hm₂ ↦ ?_, fun e he ↦ ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        rcases hm₁ with hm₁ | hm₁ | hm₁ <;>
          [exact False.elim (hnone i₁ hm₁); cases hm₁; cases hm₁]
        rcases hm₂ with hm₂ | hm₂ | hm₂ <;>
          [exact False.elim (hnone i₂ hm₂); (cases hm₂; rfl); cases hm₂]
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm' <;> [exact hex2 ⟨b', hm'⟩; cases hm'; cases hm']
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        rcases hm₁ with hm₁ | hm₁ | hm₁ <;> [skip; cases hm₁; cases hm₁]
        rcases hm₂ with hm₂ | hm₂ | hm₂ <;> [skip; cases hm₂; cases hm₂]
        exact huniq2 b₁ b₂ hm₁ hm₂
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · exact decWitnessEntry_mono hsub (hall e he)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj0, by simp, Or.inl rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj0, by simp, Or.inr rfl⟩)))))
    | dia2 _ _ _ _ hc' => exact False.elim (hc hc')
    | negDia2 _ _ _ _ _ _ hc' => exact False.elim (hc hc')
    | dia2d _ _ b _ _ hm hun hfresh =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
        try (cases h; done)
      cases h
      have hb0 : b ≠ 0 := fun hEq ↦ hfresh (hEq ▸ mem_branchNoms2.mpr ⟨_, hroot, by simp⟩)
      have hb1 : b ≠ 1 := fun hEq ↦ hfresh (hEq ▸ mem_branchNoms2.mpr
        ⟨_, hroot, by simp [decWitnessBody_def, box2_def]⟩)
      have hnone : ∀ b', ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b'))), true⟩ ∉ nd.entries :=
        fun b' hm' ↦ hun (hex2 ⟨b', hm'⟩)
      refine ⟨hsub _ hroot, fun ⟨i', hm'⟩ ↦ ?_, fun i₁ i₂ hm₁ hm₂ ↦ ?_,
        fun _ ↦ List.mem_cons_self, fun b₁ b₂ hm₁ hm₂ ↦ ?_, fun e he ↦ ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hm' | hm' | hm' <;> [exact hex1 ⟨i', hm'⟩; cases hm'; cases hm']
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        rcases hm₁ with hm₁ | hm₁ | hm₁ <;> [skip; cases hm₁; cases hm₁]
        rcases hm₂ with hm₂ | hm₂ | hm₂ <;> [skip; cases hm₂; cases hm₂]
        exact huniq1 i₁ i₂ hm₁ hm₂
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        rcases hm₁ with hm₁ | hm₁ | hm₁ <;>
          [exact False.elim (hnone b₁ hm₁); cases hm₁; cases hm₁]
        rcases hm₂ with hm₂ | hm₂ | hm₂ <;>
          [exact False.elim (hnone b₂ hm₂); (cases hm₂; rfl); cases hm₂]
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · exact decWitnessEntry_mono hsub (hall e he)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨b, hb0, hb1, by simp, Or.inl rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨b, hb0, hb1, by simp, Or.inr (Or.inl rfl)⟩)))))
    | negDia2d _ _ _ _ _ _ _ hm₁ hm₂ _ =>
      rcases hall _ hm₁ with h | h | h | h | h | ⟨i₁, hi₁, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
        try (cases h; done)
      cases h
      rcases hall _ hm₂ with h' | h' | h' | h' | h' | ⟨_, _, _, h' | h'⟩ |
        ⟨_, _, _, _, h' | h' | h'⟩ <;>
        try (cases h'; done)
      · cases h'; exact False.elim (hi₁ rfl)
      · cases h'; exact False.elim (hi₁ rfl)
    | red1 _ _ _ _ hs hm _ =>
      rcases isNom1Lit_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
          cases h)
    | red2 _ a _ _ ht hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases isNom2Lit_iff.mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ |
          ⟨b₁, hb₁0, hb₁1, hm₁, h | h | h⟩ <;>
          try (cases h; done)
        · cases h
          exact decWitnessNodeInv_appendNew_singleton hnd0 (fun _ ↦ by simp) (fun _ ↦ by simp)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · cases h
          exact decWitnessNodeInv_appendNew_singleton hnd0 (fun _ ↦ by simp) (fun _ ↦ by simp)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨a, hb₁0, hb₁1, hm₁, Or.inr (Or.inr rfl)⟩))))))
      · rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
          cases h
    | id2 i _ b φ _ _ hm₁ hm₂ hacc _ =>
      rcases hacc.elim (fun h ↦ False.elim (hc h)) id with ⟨rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have hφ : i = 0 ∧ φ = .nom2 1 ∧ b = 1 := by
        rcases hall _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂ | h₂⟩ |
          ⟨b₁, hb₁0, hb₁1, _, h₂ | h₂ | h₂⟩ <;>
          try (cases h₂; done)
        all_goals
          cases h₂
          rcases hall _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁ | h₁⟩ |
            ⟨_, _, _, _, h₁ | h₁ | h₁⟩ <;>
            first
            | (cases h₁; done)
            | (cases h₁; exact ⟨rfl, rfl, rfl⟩)
            | (cases h₁; exact False.elim (hb₁0 rfl))
      rcases hφ with ⟨rfl, rfl, rfl⟩
      exact decWitnessNodeInv_appendNew_singleton hnd0 (fun _ ↦ by simp) (fun _ ↦ by simp)
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | id2' _ b _ _ _ ht hm₁ hm₂ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases isNom2Lit_iff.mp ht with ⟨d', rfl⟩ | ⟨d', rfl⟩
      · have hdb : d' = 1 ∧ b = 1 := by
          rcases hall _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂ | h₂⟩ |
            ⟨_, _, _, _, h₂ | h₂ | h₂⟩ <;> try (cases h₂; done)
          all_goals
            cases h₂
            rcases hall _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁ | h₁⟩ |
              ⟨_, _, _, _, h₁ | h₁ | h₁⟩ <;>
              first | (cases h₁; done) | (cases h₁; exact ⟨rfl, rfl⟩)
        rcases hdb with ⟨rfl, rfl⟩
        exact decWitnessNodeInv_appendNew_singleton hnd0 (fun _ ↦ by simp) (fun _ ↦ by simp)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rcases hall _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂ | h₂⟩ |
          ⟨_, _, _, _, h₂ | h₂ | h₂⟩ <;> try (cases h₂; done)
        all_goals
          cases h₂
          rcases hall _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁ | h₁⟩ |
            ⟨_, _, _, _, h₁ | h₁ | h₁⟩ <;> cases h₁
    | dec _ _ _ _ _ hm₁ hm₂ _ =>
      rcases hall _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | ⟨i₁, hi₁, _, h₁ | h₁⟩ |
        ⟨_, _, _, _, h₁ | h₁ | h₁⟩ <;> try (cases h₁; done)
      cases h₁
      rcases hall _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂ | h₂⟩ |
        ⟨_, _, _, _, h₂ | h₂ | h₂⟩ <;> try (cases h₂; done)
      cases h₂; exact False.elim (hi₁ rfl)
    | negNeg _ _ _ _ hm _ | negAnd _ _ _ _ _ hm _ _ | at1 _ _ _ _ _ hm _ | at2 _ _ _ _ _ hm _
    | negAt1 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ | negDia1 _ _ _ _ _ _ hm _ _
    | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ | id1 _ _ _ _ _ _ _ hm _ _ | id1' _ _ _ _ _ _ _ hm _
    | bridge1 _ _ _ _ _ _ hm _ =>
      rcases hall _ hm with h | h | h | h | h | ⟨_, _, _, h | h⟩ | ⟨_, _, _, _, h | h | h⟩ <;>
        cases h

private def DecWitnessOk (c : HybridCalculus) (p : List Bool) : Prop :=
  let T := fairTableau c (.at1 0 (.at2 0 decWitnessBody))
  ∃ hT : IsDerivationTableau c (.at1 0 (.at2 0 decWitnessBody)) T,
    IsMaximalBranch T (.finite p) ∧
    ¬ IsClosedBranch T (.finite p) ∧
    IsSaturated c (BranchSet T (.finite p)) ∧
    (canonR1 (BranchSet T (.finite p))).Nonempty ∧
    (∃ x₀ x₁ : canonW1 (BranchSet T (.finite p)),
      (x₀, x₁) ∈ canonR1 (BranchSet T (.finite p)) ∧
      canonDepR2 (BranchSet T (.finite p)) x₀ ≠
        canonDepR2 (BranchSet T (.finite p)) x₁) ∧
    dSatisfies (canonR1 (BranchSet T (.finite p)))
      (canonDepR2 (BranchSet T (.finite p)))
      (canonValP (BranchSet T (.finite p)))
      (canonValN1 T (.finite p) hT)
      (canonValN2 T (.finite p) hT)
      (canonW1Mk (mem_branchSetNoms1_root hT (.finite p)),
       canonW2Mk (mem_branchSetNoms2_root hT (.finite p)))
      decWitnessBody

private lemma decWitness_finite_open_saturated {c : HybridCalculus}
    (hc : c = .hdpl ∨ c = .tabDecBridge) : ∃ p, DecWitnessOk c p := by
  classical
  have hcne : c ≠ .hpl := by rcases hc with rfl | rfl <;> decide
  let r := HplFormula.at1 (0 : ℕ) (.at2 (0 : ℕ) decWitnessBody)
  let T := fairTableau c r
  have hT := isDerivationTableau_fairTableau c r
  have hnot_cl : ¬ IsClosedTableau T := by
    intro hclosed
    let R₁ : SetRel (Fin 2) (Fin 2) := { p | p = (0, 1) }
    let R₂ : Fin 2 → SetRel (Fin 2) (Fin 2) := fun x ↦ if x = 0 then { p | p = (0, 1) } else ∅
    have hdec : (c = .tabDec ∨ c = .tabDecBridge) → IsDecreasing R₁ R₂ := fun _ ↦ by
      rw [isDecreasing_iff]; rintro x x' hxx' ⟨y₁, y₂⟩ hy; cases hxx'; simp [R₂] at hy
    let valN₁ : ℕ → Fin 2 := fun _ ↦ 0
    let valN₂ : ℕ → Fin 2 := fun n ↦ if n = 1 then 1 else 0
    have hsat_r : dSatisfies R₁ R₂ (fun _ ↦ ∅) valN₁ valN₂ (valN₁ 0, valN₂ 0) decWitnessBody := by
      rw [decWitnessBody_def, dSatisfies_and, dSatisfies_dia1, dSatisfies_dia2]
      refine ⟨⟨1, rfl, ?_⟩, 1, ?_, by simp [valN₂]⟩
      · rw [dSatisfies_box2]; intro y' hy'; simp [R₂] at hy'
      · simp [R₂, valN₁, valN₂]
    have hfin : ∀ b, IsMaximalBranch T b → ∃ p, b = .finite p :=
      fun _ hb ↦ closedTableau_branches_finite hT hclosed hb
    obtain ⟨p, nd, _, _, hmax, hp, hfaith⟩ :=
      exists_maxBranch_dFaithful (fun h ↦ False.elim (hcne h)) hdec hT hfin hsat_r
    have hopen : ¬ IsClosedEntries nd.entries :=
      not_isClosedEntries_of_isDFaithfulEntries (isDerivationTableau_isEntryShape hT p nd hp) hfaith
    exact hopen ((isClosedBranch_finite_iff hT hp).mp (hclosed (.finite p) hmax))
  rw [isClosedTableau_def] at hnot_cl; push Not at hnot_cl
  obtain ⟨b, hb, hopen⟩ := hnot_cl
  have hsat : IsSaturated c (BranchSet T b) := isSaturated_branchSet_fairTableau c r hb hopen
  have hfin_b : ∃ p, b = .finite p := by
    cases b with
    | finite p => exact ⟨p, rfl⟩
    | infinite f =>
      exfalso
      have hcard_le : ∀ n, ∃ nd, T (prefixList f n) = some nd ∧ nd.entries.toFinset.card ≤ 10 := by
        intro n
        obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp (hb n)
        obtain ⟨_, _, huniq1, _, huniq2, hall⟩ := decWitnessNodeInv_of_derivation hcne hT _ nd hnd
        let i₁ := if h : ∃ i, ⟨.at1 0 (.dia1 (.nom1 i)), true⟩ ∈ nd.entries then
          Classical.choose h else 0
        let b₁ := if h : ∃ b, ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b))), true⟩ ∈ nd.entries then
          Classical.choose h else 0
        let U : Finset (TabEntry ℕ ℕ ℕ) :=
          {⟨.at1 0 (.at2 0 decWitnessBody), false⟩,
           ⟨.at1 0 (.at2 0 (.dia1 (.box2 (.neg (.nom2 1))))), false⟩,
           ⟨.at1 0 (.at2 0 (.dia2 (.nom2 1))), false⟩, ⟨.at1 0 (.at2 1 (.nom2 1)), false⟩,
           ⟨.at2 1 (.nom2 1), false⟩, ⟨.at1 0 (.dia1 (.nom1 i₁)), true⟩,
           ⟨.at1 i₁ (.at2 0 (.box2 (.neg (.nom2 1)))), false⟩,
           ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b₁))), true⟩,
           ⟨.at1 0 (.at2 b₁ (.nom2 1)), false⟩, ⟨.at2 b₁ (.nom2 1), false⟩}
        have hsubU : nd.entries.toFinset ⊆ U := by
          intro e he; rw [List.mem_toFinset] at he
          rcases hall e he with rfl | rfl | rfl | rfl | rfl | ⟨i', _, hm', h⟩ |
            ⟨b', _, _, hm', h⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · have hi'_eq : i' = i₁ := by
              have hex : ∃ i, ⟨.at1 0 (.dia1 (.nom1 i)), true⟩ ∈ nd.entries := ⟨i', hm'⟩
              have hi₁ : i₁ = Classical.choose hex := by simp [i₁, hex]
              rw [hi₁]; exact huniq1 i' _ hm' (Classical.choose_spec hex)
            rcases h with rfl | rfl <;> simp [U, hi'_eq]
          · have hb'_eq : b' = b₁ := by
              have hex : ∃ b, ⟨.at1 0 (.at2 0 (.dia2 (.nom2 b))), true⟩ ∈ nd.entries := ⟨b', hm'⟩
              have hb₁ : b₁ = Classical.choose hex := by simp [b₁, hex]
              rw [hb₁]; exact huniq2 b' _ hm' (Classical.choose_spec hex)
            rcases h with rfl | rfl | rfl <;> simp [U, hb'_eq]
        have hUcard : U.card ≤ 10 := by
          repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
        exact ⟨nd, hnd, (Finset.card_le_card hsubU).trans hUcard⟩
      have hcard_ge : ∀ n, ∃ nd, T (prefixList f n) = some nd ∧
          n + 1 ≤ nd.entries.toFinset.card := by
        intro n; induction n with
        | zero =>
          obtain ⟨nd, hnd, _⟩ := hcard_le 0
          rw [prefixList_zero, ((isDerivationTableau_def c r T).mp hT).1] at hnd
          cases hnd; exact ⟨_, rfl, by simp⟩
        | succ n ih =>
          obtain ⟨nd, hnd, _⟩ := ih
          obtain ⟨nd', hnd', _⟩ := hcard_le (n + 1)
          rw [prefixList_succ] at hnd'
          obtain ⟨ch, hstep, hmem⟩ := derivation_step_of_succ hT hnd hnd'
          have hlt := step_entries_toFinset_card_lt hstep hmem
          exact ⟨nd', by rw [prefixList_succ]; exact hnd', by omega⟩
      obtain ⟨nd, hnd1, hle1⟩ := hcard_le 11
      obtain ⟨nd', hnd2, hge2⟩ := hcard_ge 11
      rw [hnd1] at hnd2; cases hnd2; omega
  rcases hfin_b with ⟨p, rfl⟩
  have hroot_mem := root_mem_branchSet hT (.finite p)
  have hmod := model_existence_hdpl hcne hT hopen hsat hroot_mem
  have hmod' := hmod
  simp only [decWitnessBody_def, dSatisfies_and, dSatisfies_dia1, dSatisfies_box2,
    dSatisfies_neg, dSatisfies_nom2, dSatisfies_dia2] at hmod'
  rcases hmod' with ⟨⟨x₁, hx₁, hbox⟩, ⟨y₁, hy₁, rfl⟩⟩
  have hne : canonDepR2 (BranchSet T (.finite p))
      (canonW1Mk (mem_branchSetNoms1_root hT (.finite p))) ≠
      canonDepR2 (BranchSet T (.finite p)) x₁ := by
    intro hEq
    have hy₁' : (canonW2Mk (mem_branchSetNoms2_root hT (.finite p)),
        canonValN2 T (.finite p) hT 1) ∈ canonDepR2 (BranchSet T (.finite p)) x₁ := by
      rw [← hEq]; exact hy₁
    exact hbox (canonValN2 T (.finite p) hT 1) hy₁' rfl
  exact ⟨p, hT, hb, hopen, hsat, ⟨_, hx₁⟩, ⟨_, x₁, hx₁, hne⟩, hmod⟩

/-- Joint non-vacuity of `model_existence_hdpl` on a finite, open, saturated maximal branch of
`fairTableau .hdpl` rooted at `@_0 @_0 decWitnessBody`, with nonempty `canonR1` and
non-constant `canonDepR2`. -/
theorem exists_fairTableau_hdpl_finite_open_saturated_branch :
    ∃ (p : List Bool),
      let T := fairTableau .hdpl (.at1 0 (.at2 0 decWitnessBody))
      ∃ hT : IsDerivationTableau .hdpl (.at1 0 (.at2 0 decWitnessBody)) T,
        IsMaximalBranch T (.finite p) ∧
        ¬ IsClosedBranch T (.finite p) ∧
        IsSaturated .hdpl (BranchSet T (.finite p)) ∧
        (canonR1 (BranchSet T (.finite p))).Nonempty ∧
        (∃ x₀ x₁ : canonW1 (BranchSet T (.finite p)),
          (x₀, x₁) ∈ canonR1 (BranchSet T (.finite p)) ∧
          canonDepR2 (BranchSet T (.finite p)) x₀ ≠
            canonDepR2 (BranchSet T (.finite p)) x₁) ∧
        dSatisfies (canonR1 (BranchSet T (.finite p)))
          (canonDepR2 (BranchSet T (.finite p)))
          (canonValP (BranchSet T (.finite p)))
          (canonValN1 T (.finite p) hT)
          (canonValN2 T (.finite p) hT)
          (canonW1Mk (mem_branchSetNoms1_root hT (.finite p)),
           canonW2Mk (mem_branchSetNoms2_root hT (.finite p)))
          decWitnessBody :=
  decWitness_finite_open_saturated (Or.inl rfl)

/-- Joint non-vacuity of `model_existence_hdpl` and `isDecreasing_canonDepR2_tabDecBridge` on a
finite, open, saturated maximal branch of `fairTableau .tabDecBridge` rooted at
`@_0 @_0 decWitnessBody`, where `canonR1` is nonempty, `canonDepR2` is non-constant, and
`IsDecreasing (canonR1 S) (canonDepR2 S)` holds. -/
theorem exists_fairTableau_tabDecBridge_finite_open_saturated_decreasing_branch :
    ∃ (p : List Bool),
      let T := fairTableau .tabDecBridge (.at1 0 (.at2 0 decWitnessBody))
      ∃ hT : IsDerivationTableau .tabDecBridge (.at1 0 (.at2 0 decWitnessBody)) T,
        IsMaximalBranch T (.finite p) ∧
        ¬ IsClosedBranch T (.finite p) ∧
        IsSaturated .tabDecBridge (BranchSet T (.finite p)) ∧
        IsDecreasing (canonR1 (BranchSet T (.finite p)))
          (canonDepR2 (BranchSet T (.finite p))) ∧
        (canonR1 (BranchSet T (.finite p))).Nonempty ∧
        (∃ x₀ x₁ : canonW1 (BranchSet T (.finite p)),
          (x₀, x₁) ∈ canonR1 (BranchSet T (.finite p)) ∧
          canonDepR2 (BranchSet T (.finite p)) x₀ ≠
            canonDepR2 (BranchSet T (.finite p)) x₁) ∧
        dSatisfies (canonR1 (BranchSet T (.finite p)))
          (canonDepR2 (BranchSet T (.finite p)))
          (canonValP (BranchSet T (.finite p)))
          (canonValN1 T (.finite p) hT)
          (canonValN2 T (.finite p) hT)
          (canonW1Mk (mem_branchSetNoms1_root hT (.finite p)),
           canonW2Mk (mem_branchSetNoms2_root hT (.finite p)))
          decWitnessBody := by
  obtain ⟨p, hT, hb, hopen, hsat, hne1, hnonconst, hmod⟩ :=
    decWitness_finite_open_saturated (Or.inr rfl)
  exact ⟨p, hT, hb, hopen, hsat, isDecreasing_canonDepR2_tabDecBridge hT hsat,
    hne1, hnonconst, hmod⟩

end Remark64AndFairTableauNonVacuity

end HplFormula

end Papers.arxiv_2210_09630
