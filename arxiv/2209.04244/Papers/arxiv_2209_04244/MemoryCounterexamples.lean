module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_04244.MemoryBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to the Literal Section 6 Memory Characterization

This module proves two concrete counterexamples documenting verified discrepancies in the
literal Section 6 Lemma (`main.tex:1150-1178`) of arXiv:2209.04244v1 (*Window Expressions for
Stream Data Processing*), complementing the sharp repaired characterization in
`Papers.arxiv_2209_04244.MemoryBound`.

## Main results

* `Papers.arxiv_2209_04244.unbounded_panes_bounded_wsi_example`: For every lookback `k : ℕ`,
  over the infinite relational alphabet theory `(ℚ, <)` (`ratLtTheory`, which satisfies
  `HasCompletionProperty (Fin (k + 1))`), a deterministic total pair `(PA, WA)` over a
  conforming stream keeps `|WSI| ≤ 1` forever yet creates an unbounded number of panes
  `|P| → ∞`, so `¬ BoundedMemory` holds while `LiteralPumpable` and `AtomicPumpable` fail.
* `Papers.arxiv_2209_04244.literal_memory_char_counterexample`: Over `(ℚ, <)` (which satisfies
  the Demri–D'Souza completion property) with lookback `k = 3`, a deterministic total system
  satisfies all five literal conditions of `LiteralPumpable` yet has strictly bounded memory
  (`|WSI| ≤ 7` and `|P| ≤ 8` on every stream `w : ℕ → ℚ`).
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Discrepancy 1: Unbounded Panes with `|WSI| ≤ 1` (`main.tex:1154-1157`) -/

section PanesSeparation

/-- Separation example between `UnboundedPanes` (hence `¬ BoundedMemory`) and `UnboundedWSI`:
for any `k : ℕ`, over the infinite relational alphabet theory `(ℚ, <)` (`ratLtTheory`, which
satisfies `HasCompletionProperty (Fin (k + 1))`), a prefix automaton accepting only length
`k + 1` paired with a 1-state universal window automaton keeps `|WSI| ≤ 1` forever yet creates an
unbounded number of panes `|P| → ∞` (so `BoundedMemory` fails while `LiteralPumpable` and
`AtomicPumpable` are impossible). -/
theorem unbounded_panes_bounded_wsi_example (k : ℕ) :
    let 𝒜 := ratLtTheory.toAlphabetTheory (Fin (k + 1))
    let S : KSLA k 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ .top⟩
    let PA : KSLA k 𝒜 (Fin 3) :=
      { init := 0, final := {1},
        delta q₁ q₂ := match q₁.val, q₂.val with
          | 0, 1 => .top | 1, 2 => .top | 2, 2 => .top | _, _ => .bot }
    let WA : KSLA k 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ .top⟩
    Infinite ℚ ∧
    ratLtTheory.HasCompletionProperty (Fin (k + 1)) ∧
    ∃ (hS : S.IsInputSpecifier) (hPA_tot : PA.IsTotal) (hWA_tot : WA.IsTotal),
      PA.IsDeterministic ∧ WA.IsDeterministic ∧
      (∀ w t, (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤ 1) ∧
      UnboundedPanes S PA hPA_tot WA hWA_tot ∧
      ¬ BoundedMemory S PA hPA_tot WA hWA_tot ∧
      ¬ LiteralPumpable S hS.total PA hPA_tot WA hWA_tot ∧
      ¬ AtomicPumpable ratLtTheory S hS.total PA hPA_tot WA hWA_tot := by
  intro 𝒜 S PA WA
  have hinf : Infinite ℚ :=
    Infinite.of_injective (fun n : ℕ ↦ (n : ℚ)) (fun a b h ↦ by simpa using h)
  have hcomp : ratLtTheory.HasCompletionProperty (Fin (k + 1)) :=
    ratLtTheory_hasCompletionProperty
  have hS_det : S.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]; intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  have hS_tot : S.IsTotal := by
    rw [KSLA.isTotal_iff]; intro _ _
    exact ⟨(), by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
  have hS : S.IsInputSpecifier :=
    ⟨hS_det, hS_tot, rfl, fun q _ hq ↦ False.elim (hq rfl)⟩
  have hPA_det : PA.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]
    intro q q₁ q₂ _ h1 h2
    rw [RelAlphabetTheory.models_toAlphabetTheory] at h1 h2
    fin_cases q <;> fin_cases q₁ <;> fin_cases q₂
    all_goals simp only [PA, RelAlphabetTheory.modelsQF_top,
      RelAlphabetTheory.modelsQF_bot] at h1 h2
    all_goals rfl
  have hPA_tot : PA.IsTotal := by
    rw [KSLA.isTotal_iff]
    intro q _
    fin_cases q
    · exact ⟨1, by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
    · exact ⟨2, by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
    · exact ⟨2, by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
  have hWA_det : WA.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]; intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  have hWA_tot : WA.IsTotal := by
    rw [KSLA.isTotal_iff]; intro _ _
    exact ⟨(), by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
  have hPA_only : ∀ w : ℕ → ℚ, ∀ i : ℕ,
      streamSlice w 0 i ∈ PA.language ↔ i = k := by
    intro w i
    rw [KSLA.mem_language_iff]
    constructor
    · rintro ⟨qf, hqf, hlen, hr⟩
      have hqf1 : qf = 1 := hqf
      subst hqf1
      rw [length_streamSlice] at hlen
      rw [PA.reachable_iff_runBlocks hPA_det hPA_tot] at hr
      have hbl_len : (blockList k (streamSlice w 0 i)).length = i + 1 - k := by
        rw [length_blockList, length_streamSlice]; omega
      have htwo : ∀ bs : List (Fin (k + 1) → ℚ), 2 ≤ bs.length →
          PA.runBlocks hPA_tot 0 bs = 2 := by
        intro bs hbs
        cases bs with
        | nil => simp at hbs
        | cons b₁ bs₁ =>
          cases bs₁ with
          | nil => simp at hbs
          | cons b₂ bs₂ =>
            have h01 : PA.step hPA_tot 0 b₁ = 1 :=
              (PA.step_eq_iff hPA_det hPA_tot 0 1 b₁).mpr
                (by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial)
            have h12 : PA.step hPA_tot 1 b₂ = 2 :=
              (PA.step_eq_iff hPA_det hPA_tot 1 2 b₂).mpr
                (by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial)
            have hstay : ∀ l : List (Fin (k + 1) → ℚ), PA.runBlocks hPA_tot 2 l = 2 := by
              intro l
              induction l with
              | nil => exact KSLA.runBlocks_nil _ _ _
              | cons b l ih =>
                rw [KSLA.runBlocks_cons,
                  (PA.step_eq_iff hPA_det hPA_tot 2 2 b).mpr
                    (by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial), ih]
            rw [KSLA.runBlocks_cons, h01, KSLA.runBlocks_cons, h12, hstay]
      by_contra hne
      have hge2 : 2 ≤ (blockList k (streamSlice w 0 i)).length := by omega
      have h2 := htwo _ hge2
      rw [hr] at h2
      exact absurd h2 (by decide)
    · intro hik
      subst i
      refine ⟨1, rfl, by rw [length_streamSlice]; omega, ?_⟩
      have hbl : blockList k (streamSlice w 0 k) = [streamBlock k w k] := by
        rw [blockList_streamSlice w (by omega)]
        apply List.ext_getElem
        · simp
        · intro t h₁ h₂
          have ht0 : t = 0 := by simp at h₁; omega
          subst ht0; simp
      rw [hbl, KSLA.reachable_singleton, RelAlphabetTheory.models_toAlphabetTheory]
      trivial
  have hwsi_le : ∀ w t, (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤ 1 := by
    intro w t
    rw [wsiCard_eq_activeIndices_card PA hPA_det hPA_tot WA hWA_det hWA_tot w t]
    have hsub : (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices ⊆ {k + 1} := by
      intro x hx
      rw [Finset.mem_singleton]
      rw [ProcessorState.mem_activeIndices_iff] at hx
      rcases hx with ⟨q, hq⟩
      obtain ⟨i, _, _, rfl, hPA, _⟩ :=
        mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t q x hq
      rw [(hPA_only w i).mp hPA]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hunb_panes : UnboundedPanes S PA hPA_tot WA hWA_tot := by
    let w : ℕ → ℚ := fun _ ↦ 0
    have hconf : S.ConformsTo w := by
      rw [S.conformsTo_iff]
      intro n hn
      rw [S.accepts_iff_runBlocks hS_det hS_tot]
      exact ⟨by rw [length_streamSlice]; omega, rfl⟩
    have hwsi_ge2 : ∀ t, 2 ≤ t → (runProcessor PA hPA_tot WA hWA_tot w t).wsi () = {k + 1} := by
      intro t ht
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨i, _, _, rfl, hPA, _⟩ :=
          mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t () x hx
        rw [(hPA_only w i).mp hPA]
      · rintro rfl
        refine mem_wsi_complete PA hPA_det hPA_tot WA hWA_det hWA_tot w t k le_rfl (by omega)
          ((hPA_only w k).mpr rfl) () ?_ (WA.not_isDeadState_of_mem_final rfl)
        rw [WA.reachable_iff_runBlocks hWA_det hWA_tot]
    have hact_ge2 : ∀ t, 2 ≤ t →
        (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices = {k + 1} := by
      intro t ht
      ext x
      rw [ProcessorState.mem_activeIndices_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu⟩
        cases u
        simpa [hwsi_ge2 t ht] using hu
      · rintro rfl
        exact ⟨(), by simp [hwsi_ge2 t ht]⟩
    have hpanes_grow : ∀ m : ℕ,
        ∀ j < m, ∃ p ∈ (runProcessor PA hPA_tot WA hWA_tot w (m + 2)).panes,
          p.endIdx = some (k + 1 + j) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        let s := runProcessor PA hPA_tot WA hWA_tot w (m + 2)
        have hws : s.wsi () = {k + 1} := hwsi_ge2 (m + 2) (by omega)
        have hopen : ∃ p ∈ s.panes, p.endIdx = none := by
          have hall : ∀ t', ∃ p ∈ (runProcessor PA hPA_tot WA hWA_tot w t').panes,
              p.endIdx = none := by
            intro t'
            induction t' with
            | zero =>
              exact ⟨⟨0, none⟩, by rw [runProcessor_zero, ProcessorState.init_panes]; simp, rfl⟩
            | succ t' iht =>
              rcases iht with ⟨p, hp, hp0⟩
              let st := runProcessor PA hPA_tot WA hWA_tot w t'
              by_cases hb : (1 ≤ st.steps ∧ st.prefState ∈ PA.final) ∨
                  (1 ≤ st.steps ∧ ∃ q ∈ WA.final, (st.wsi q).Nonempty)
              · refine ⟨⟨k + st.steps - 1 + 1, none⟩, ?_, rfl⟩
                rw [runProcessor_succ,
                  stepProcessor_panes_of_boundary PA hPA_tot WA hWA_tot w st hb,
                  mem_prunePanes_iff, closeAndOpenPane_eq]
                exact ⟨List.mem_append_right _ (List.mem_singleton_self _), trivial⟩
              · refine ⟨p, ?_, hp0⟩
                rw [runProcessor_succ,
                  stepProcessor_panes_of_not_boundary PA hPA_tot WA hWA_tot w st hb,
                  mem_prunePanes_iff]
                exact ⟨hp, by simp [hp0]⟩
          exact hall (m + 2)
        have hb : (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ∨
            (1 ≤ s.steps ∧ ∃ q ∈ WA.final, (s.wsi q).Nonempty) :=
          Or.inr ⟨by rw [steps_runProcessor]; omega, (), rfl,
            by rw [hws]; exact Finset.singleton_nonempty _⟩
        have hpanes_next : (runProcessor PA hPA_tot WA hWA_tot w (m + 1 + 2)).panes =
            prunePanes (closeAndOpenPane s.panes (k + (m + 2) - 1)) {k + 1} := by
          have heq : m + 1 + 2 = (m + 2) + 1 := by omega
          rw [heq, runProcessor_succ, stepProcessor_panes_of_boundary PA hPA_tot WA hWA_tot w s hb,
            steps_runProcessor]
          have hact' : (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices = {k + 1} := by
            simpa [s, ← runProcessor_succ] using hact_ge2 ((m + 2) + 1) (by omega)
          rw [hact']
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjm
        · obtain ⟨p, hp, hpe⟩ := ih j hlt
          refine ⟨p, ?_, hpe⟩
          rw [hpanes_next, mem_prunePanes_iff, closeAndOpenPane_eq]
          refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, by simp [hpe]⟩), ?_⟩
          rw [hpe]
          exact ⟨Finset.singleton_nonempty _, by simp⟩
        · subst j
          rcases hopen with ⟨p, hp, hp0⟩
          refine ⟨⟨p.startIdx, some (k + 1 + m)⟩, ?_, rfl⟩
          rw [hpanes_next, mem_prunePanes_iff, closeAndOpenPane_eq]
          refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, ?_⟩), ?_⟩
          · have heq : k + (m + 2) - 1 = k + 1 + m := by omega
            simp [hp0, heq]
          · exact ⟨Finset.singleton_nonempty _, by simp⟩
    rw [unboundedPanes_iff]
    intro N
    refine ⟨w, hconf, N + 2, ?_⟩
    let endSet : Finset (Option ℕ) :=
      ((runProcessor PA hPA_tot WA hWA_tot w (N + 2)).panes.map Pane.endIdx).toFinset
    let g : ℕ → Option ℕ := fun j ↦ some (k + 1 + j)
    have hmaps : (Finset.range N).image g ⊆ endSet := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      simp only [endSet, List.mem_toFinset, List.mem_map]
      exact hpanes_grow N j hj
    have hinj : Set.InjOn g ((Finset.range N : Finset ℕ) : Set ℕ) := by
      intro j₁ _ j₂ _ heq
      simp only [g, Option.some.injEq] at heq; omega
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ endSet.card := Finset.card_le_card hmaps
      _ ≤ ((runProcessor PA hPA_tot WA hWA_tot w (N + 2)).panes.map Pane.endIdx).length :=
          List.toFinset_card_le _
      _ = (runProcessor PA hPA_tot WA hWA_tot w (N + 2)).panes.length := List.length_map _
  have hnot_bd : ¬ BoundedMemory S PA hPA_tot WA hWA_tot := by
    rw [boundedMemory_iff]
    rintro ⟨_, N₂, hbd⟩
    obtain ⟨w, hconf, t, ht⟩ := (unboundedPanes_iff _ _ _ _ _).mp hunb_panes (N₂ + 1)
    have hle := (hbd w hconf t).2
    omega
  have hnot_lit : ¬ LiteralPumpable S hS.total PA hPA_tot WA hWA_tot := by
    rw [literalPumpable_iff]
    rintro ⟨w₁, w₂, _, _, p, _, hw₁, hw₂, _, _, _, hp_fin, _, _, _, _, hPA_loop, _⟩
    have hp1 : p = 1 := hp_fin
    subst hp1
    rw [PA.reachable_iff_runBlocks hPA_det hPA_tot] at hPA_loop
    have hbl_len : 1 ≤ (blockList k (wordSuffix k w₁ ++ w₂)).length := by
      rw [length_blockList, List.length_append, length_wordSuffix (by omega)]
      omega
    have htwo : ∀ bs : List (Fin (k + 1) → ℚ), 1 ≤ bs.length →
        PA.runBlocks hPA_tot 1 bs = 2 := by
      intro bs hbs
      cases bs with
      | nil => simp at hbs
      | cons b bs' =>
        have h12 : PA.step hPA_tot 1 b = 2 :=
          (PA.step_eq_iff hPA_det hPA_tot 1 2 b).mpr
            (by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial)
        have hstay : ∀ l : List (Fin (k + 1) → ℚ), PA.runBlocks hPA_tot 2 l = 2 := by
          intro l
          induction l with
          | nil => exact KSLA.runBlocks_nil _ _ _
          | cons b' l' ih =>
            rw [KSLA.runBlocks_cons,
              (PA.step_eq_iff hPA_det hPA_tot 2 2 b').mpr
                (by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial), ih]
        rw [KSLA.runBlocks_cons, h12, hstay]
    have h2 := htwo _ hbl_len
    rw [hPA_loop] at h2
    exact absurd h2 (by decide)
  have hnot_atom : ¬ AtomicPumpable ratLtTheory S hS.total PA hPA_tot WA hWA_tot := by
    intro hatom
    have hunb_wsi : UnboundedWSI S PA hPA_tot WA hWA_tot :=
      (unbounded_wsi_iff_atomicPumpable ratLtTheory hcomp S hS PA hPA_det hPA_tot
        WA hWA_det hWA_tot).mpr hatom
    obtain ⟨w, _, t, ht⟩ := (unboundedWSI_iff S PA hPA_tot WA hWA_tot).mp hunb_wsi 2
    have hle := hwsi_le w t
    omega
  exact ⟨hinf, hcomp, hS, hPA_tot, hWA_tot, hPA_det, hWA_det, hwsi_le, hunb_panes,
    hnot_bd, hnot_lit, hnot_atom⟩

end PanesSeparation

/-! ### Discrepancy 2: Counterexample to Literal Section 6 Lemma on `(ℚ, <)`, `k = 3` -/

section LiteralCounterexample

/-- Helper atomic `<` formula between two variables in `Fin n`. -/
private def ltAtom {n : ℕ} (i j : Fin n) : QFFormula ltRelSig (Fin n) :=
  .atom ⟨(), ![i, j]⟩

/-- Helper equality formula `i = j` encoded as `¬(i < j) ∧ ¬(j < i)` in `(ℚ, <)`. -/
private def eqForm {n : ℕ} (i j : Fin n) : QFFormula ltRelSig (Fin n) :=
  .and (.not (ltAtom i j)) (.not (ltAtom j i))

/-- Seven pairwise-disjoint weak-order types on 3 rational values `(a, b, c)` over `Fin n`:
* `0`: `a = b = c` (`0, 0, 0`)
* `1`: `a = b < c` (`0, 0, 1`)
* `2`: `a < b < c` (`0, 1, 2`)
* `3`: `a = c < b` (`1, 2, 1`)
* `4`: `c < b < a` (`2, 1, 0`)
* `5`: `b < a < c` (`1, 0, 2`)
* `6`: `a < c < b` (`0, 2, 1`) -/
private def tripleTypeForm {n : ℕ} (a b c : Fin n) : Fin 7 → QFFormula ltRelSig (Fin n)
  | ⟨0, _⟩ => .and (eqForm a b) (eqForm b c)
  | ⟨1, _⟩ => .and (eqForm a b) (ltAtom b c)
  | ⟨2, _⟩ => .and (ltAtom a b) (ltAtom b c)
  | ⟨3, _⟩ => .and (eqForm a c) (ltAtom a b)
  | ⟨4, _⟩ => .and (ltAtom c b) (ltAtom b a)
  | ⟨5, _⟩ => .and (ltAtom b a) (ltAtom a c)
  | ⟨6, _⟩ => .and (ltAtom a c) (ltAtom c b)

/-- Disjunctive guard `ψ` on `Fin 4` asserting that the left 3-tuple `(x_{-3}, x_{-2}, x_{-1})`
has type `m` and the right 3-tuple `(x_{-2}, x_{-1}, x_0)` has type `m + 1` for some `m ∈ Fin 6`. -/
private def stepTypeGuard : QFFormula ltRelSig (Fin 4) :=
  (List.finRange 6).foldr
    (fun m acc ↦
      .or (.and (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩)
                (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩))
          acc)
    .bot

private lemma models_tripleTypeForm_iff {n : ℕ} (ν : Fin n → ℚ) (a b c : Fin n) (m : Fin 7) :
    ratLtTheory.modelsQF ν (tripleTypeForm a b c m) ↔
      match m.val with
      | 0 => ν a = ν b ∧ ν b = ν c
      | 1 => ν a = ν b ∧ ν b < ν c
      | 2 => ν a < ν b ∧ ν b < ν c
      | 3 => ν a = ν c ∧ ν a < ν b
      | 4 => ν c < ν b ∧ ν b < ν a
      | 5 => ν b < ν a ∧ ν a < ν c
      | _ => ν a < ν c ∧ ν c < ν b := by
  have heq_iff : ∀ x y : Fin n, ratLtTheory.modelsQF ν (eqForm x y) ↔ ν x = ν y := fun x y ↦ by
    simp only [eqForm, ltAtom, RelAlphabetTheory.modelsQF_and, RelAlphabetTheory.modelsQF_not,
      RelAlphabetTheory.modelsQF_atom, ratLtTheory_modelsAtom_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1),
      fun h ↦ ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩⟩
  have hlt_iff : ∀ x y : Fin n, ratLtTheory.modelsQF ν (ltAtom x y) ↔ ν x < ν y := fun x y ↦ by
    simp only [ltAtom, RelAlphabetTheory.modelsQF_atom, ratLtTheory_modelsAtom_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases m <;> simp [tripleTypeForm, RelAlphabetTheory.modelsQF_and, heq_iff, hlt_iff]

private lemma tripleTypeForm_unique {n : ℕ} (ν : Fin n → ℚ) (a b c : Fin n)
    {m₁ m₂ : Fin 7}
    (h1 : ratLtTheory.modelsQF ν (tripleTypeForm a b c m₁))
    (h2 : ratLtTheory.modelsQF ν (tripleTypeForm a b c m₂)) : m₁ = m₂ := by
  rw [models_tripleTypeForm_iff] at h1 h2
  rcases m₁ with ⟨v₁, hv₁⟩
  rcases m₂ with ⟨v₂, hv₂⟩
  interval_cases v₁ <;> interval_cases v₂
  all_goals first | rfl | (exfalso; simp only at h1 h2; linarith)

private lemma models_stepTypeGuard_iff (ν : Fin 4 → ℚ) :
    ratLtTheory.modelsQF ν stepTypeGuard ↔
      ∃ m : Fin 6,
        ratLtTheory.modelsQF ν (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩) ∧
        ratLtTheory.modelsQF ν (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩) := by
  have hfold : ∀ l : List (Fin 6),
      ratLtTheory.modelsQF ν (l.foldr (fun m acc ↦
        .or (.and (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩)
                  (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩)) acc) .bot) ↔
      ∃ m ∈ l,
        ratLtTheory.modelsQF ν (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩) ∧
        ratLtTheory.modelsQF ν (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩) := by
    intro l
    induction l with
    | nil => simp [RelAlphabetTheory.modelsQF_bot]
    | cons m l ih =>
      simp only [List.foldr_cons, RelAlphabetTheory.modelsQF_or, RelAlphabetTheory.modelsQF_and,
        ih, List.mem_cons]
      constructor
      · rintro (h | ⟨m', hm', h⟩)
        · exact ⟨m, Or.inl rfl, h⟩
        · exact ⟨m', Or.inr hm', h⟩
      · rintro ⟨m', rfl | hm', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨m', hm', h⟩
  simpa [stepTypeGuard] using hfold (List.finRange 6)

/-- Counterexample window automaton on `(ℚ, <)` with lookback `k = 3`: `true` is the initial
and final state with self-loop `stepTypeGuard`, and `false` is a dead sink entered on
`¬stepTypeGuard`. -/
def counterexWA : KSLA 3 (ratLtTheory.toAlphabetTheory (Fin 4)) Bool where
  init := true
  final := {true}
  delta
    | true, true => stepTypeGuard
    | true, false => .not stepTypeGuard
    | false, false => .top
    | false, true => (ratLtTheory.toAlphabetTheory (Fin 4)).bot

private lemma nodup_close_endIdx (endPos : ℕ) (ps : List Pane)
    (hopen : (ps.filter (fun p ↦ p.endIdx.isNone)).length ≤ 1)
    (hnodup : (ps.filterMap Pane.endIdx).Nodup)
    (hne : ∀ p ∈ ps, ∀ e : ℕ, p.endIdx = some e → e ≠ endPos) :
    ((ps.map fun p ↦ match p.endIdx with
        | none => ⟨p.startIdx, some endPos⟩ | some _ => p).filterMap Pane.endIdx).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases hp : p.endIdx with
    | none =>
      have hnone_tail : (ps.filter (fun p ↦ p.endIdx.isNone)).length = 0 := by
        simp only [List.filter_cons, hp, Option.isNone_none, ↓reduceIte, List.length_cons] at hopen
        omega
      have hall_some : ∀ p' ∈ ps, p'.endIdx.isSome := by
        intro p' hp'
        have hnil : ps.filter (fun p ↦ p.endIdx.isNone) = [] :=
          List.length_eq_zero_iff.mp hnone_tail
        have hfalse : p'.endIdx.isNone = false := by
          by_contra htrue
          have hmem : p' ∈ ps.filter (fun p ↦ p.endIdx.isNone) :=
            List.mem_filter.mpr ⟨hp', by cases h : p'.endIdx.isNone <;> simp_all⟩
          rw [hnil] at hmem
          exact List.not_mem_nil hmem
        cases h : p'.endIdx <;> simp_all
      have hmap_id : (ps.map fun p' ↦ match p'.endIdx with
          | none => ⟨p'.startIdx, some endPos⟩ | some _ => p') = ps := by
        apply List.ext_getElem
        · simp
        · intro i h₁ h₂
          rw [List.getElem_map]
          have hsome := hall_some ps[i] (List.getElem_mem h₂)
          cases h : ps[i].endIdx with
          | none => simp [h] at hsome
          | some e => rfl
      simp only [List.map_cons, hp, hmap_id, List.filterMap_cons]
      rw [List.nodup_cons]
      refine ⟨?_, by simpa [List.filterMap_cons, hp] using hnodup⟩
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨p', hp', he⟩
      exact hne p' (List.mem_cons_of_mem _ hp') endPos he rfl
    | some e =>
      simp only [List.map_cons, hp, List.filterMap_cons]
      simp only [List.filterMap_cons, hp, List.nodup_cons] at hnodup
      rw [List.nodup_cons]
      refine ⟨?_, ih (by
        simp only [List.filter_cons, hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          at hopen
        exact hopen) hnodup.2 (fun p' hp' ↦ hne p' (List.mem_cons_of_mem _ hp'))⟩
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨q, hq, hqe⟩
      rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
      cases hp'e : p'.endIdx with
      | none =>
        simp only [hp'e, Option.some.injEq] at hqe
        exact hne p List.mem_cons_self e hp hqe.symm
      | some e' =>
        simp only [hp'e, Option.some.injEq] at hqe
        subst hqe
        exact hnodup.1 (List.mem_filterMap.mpr ⟨p', hp', hp'e⟩)

private lemma open_length_closeAndOpenPane (ps : List Pane) (endPos : ℕ) :
    ((closeAndOpenPane ps endPos).filter (fun p ↦ p.endIdx.isNone)).length = 1 := by
  rw [closeAndOpenPane_eq, List.filter_append, List.length_append]
  have h0 : ∀ (l : List Pane) (f : Pane → Pane), (∀ p, (f p).endIdx.isNone = false) →
      ((l.map f).filter (fun p ↦ p.endIdx.isNone)).length = 0 := by
    intro l f hf
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    rcases List.mem_map.mp hp with ⟨p₀, _, rfl⟩
    simp [hf p₀]
  rw [h0 ps _ (fun p ↦ by cases h : p.endIdx <;> simp [h])]
  rfl

private lemma length_eq_open_add_closed (ps : List Pane) :
    ps.length = (ps.filter (fun p ↦ p.endIdx.isNone)).length +
      (ps.filterMap Pane.endIdx).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases hp : p.endIdx <;> simp [hp, ih] <;> omega

/-- Counterexample to the literal Section 6 Lemma (`main.tex:1150-1178`) over `(ℚ, <)` with
lookback `k = 3`:
* `(ℚ, <)` has the Demri–D'Souza completion property (`ratLtTheory_hasCompletionProperty`),
* `S`, `PA`, and `WA = counterexWA` are deterministic and total, and `S` is an input specifier,
* `LiteralPumpable S PA WA` HOLDS (witnessed by `w₁ = [0, 0, 0, 0]`, `w₂ = [1, 2, 1]`,
  `w₃ = [0, 2, 1]`, `q = true`),
* YET `BoundedMemory S PA WA` HOLDS (`|WSI| ≤ 7` and `|P| ≤ 8` on EVERY stream `w : ℕ → ℚ`)! -/
theorem literal_memory_char_counterexample :
    let 𝒜 := ratLtTheory.toAlphabetTheory (Fin 4)
    let S : KSLA 3 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ .top⟩
    let PA : KSLA 3 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ .top⟩
    let WA := counterexWA
    ratLtTheory.HasCompletionProperty (Fin 4) ∧
    ∃ (hS : S.IsInputSpecifier) (hPA_tot : PA.IsTotal) (hWA_tot : WA.IsTotal),
      PA.IsDeterministic ∧ WA.IsDeterministic ∧
      LiteralPumpable S hS.total PA hPA_tot WA hWA_tot ∧
      BoundedMemory S PA hPA_tot WA hWA_tot := by
  intro 𝒜 S PA WA
  have hcomp : ratLtTheory.HasCompletionProperty (Fin 4) := ratLtTheory_hasCompletionProperty
  have hS_det : S.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]; intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  have hS_tot : S.IsTotal := by
    rw [KSLA.isTotal_iff]; intro _ _
    exact ⟨(), by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
  have hS : S.IsInputSpecifier := ⟨hS_det, hS_tot, rfl, fun q _ hq ↦ False.elim (hq rfl)⟩
  have hPA_det : PA.IsDeterministic := hS_det
  have hPA_tot : PA.IsTotal := hS_tot
  have hWA_det : WA.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]
    intro q q₁ q₂ b h1 h2
    cases q <;> cases q₁ <;> cases q₂
    · rfl
    · exact False.elim (𝒜.models_bot b h2)
    · exact False.elim (𝒜.models_bot b h1)
    · rfl
    · rfl
    · rw [RelAlphabetTheory.models_toAlphabetTheory] at h1 h2
      exact absurd h2 h1
    · rw [RelAlphabetTheory.models_toAlphabetTheory] at h1 h2
      exact absurd h1 h2
    · rfl
  have hWA_tot : WA.IsTotal := by
    rw [KSLA.isTotal_iff]
    intro q b
    cases q with
    | false =>
      exact ⟨false, by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
    | true =>
      by_cases h : ratLtTheory.modelsQF b stepTypeGuard
      · exact ⟨true, by rw [RelAlphabetTheory.models_toAlphabetTheory]; exact h⟩
      · exact ⟨false, by rw [RelAlphabetTheory.models_toAlphabetTheory]; exact h⟩
  have hfalse_dead : WA.IsDeadState false := by
    rw [KSLA.isDeadState_iff]
    rintro ⟨qf, hqf, hpath⟩
    have hqf' : qf = true := hqf
    subst hqf'
    rw [KSLA.nonBotPath_iff] at hpath
    have hstay : ∀ q', Relation.ReflTransGen (fun a b ↦ WA.delta a b ≠ 𝒜.bot) false q' →
        q' = false := by
      intro q' hp
      induction hp with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        cases ‹Bool› with
        | false => rfl
        | true => exact False.elim (hstep rfl)
    exact Bool.false_ne_true (hstay true hpath).symm
  -- No run of `WA` on consecutive overlapping blocks of a stream can stay at `true` for ≥ 7 steps.
  have hmax6 : ∀ (w : ℕ → ℚ) (a n : ℕ), 3 ≤ a →
      WA.Reachable true (blockList 3 (streamSlice w (a - 3) (a + n))) true → n ≤ 5 := by
    intro w a n ha hreach
    have hstep_m : ∀ r ≤ n, ∃ m : Fin 6,
        ratLtTheory.modelsQF (streamBlock 3 w (a + r)) (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩) ∧
        ratLtTheory.modelsQF (streamBlock 3 w (a + r))
          (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩) := by
      rw [WA.reachable_iff_exists_seq] at hreach
      rcases hreach with ⟨seq, h0, hl, hst⟩
      have hbl_len : (blockList 3 (streamSlice w (a - 3) (a + n))).length = n + 1 := by
        rw [length_blockList, length_streamSlice]; omega
      have hall_true : ∀ i : Fin ((blockList 3 (streamSlice w (a - 3) (a + n))).length + 1),
          seq i = true := by
        intro i
        by_contra hnf
        have hi_f : seq i = false := by cases h : seq i <;> simp_all
        have hstay_f : ∀ d (hd : i.val + d ≤ (blockList 3 (streamSlice w (a - 3) (a + n))).length),
            seq ⟨i.val + d, by omega⟩ = false := by
          intro d
          induction d with
          | zero => intro _; exact hi_f
          | succ d ihd =>
            intro hd
            let idx : Fin (blockList 3 (streamSlice w (a - 3) (a + n))).length :=
              ⟨i.val + d, by omega⟩
            have hst' := hst idx
            have hc1 : seq idx.castSucc = false := ihd (by omega)
            rw [hc1] at hst'
            cases hnext : seq idx.succ
            · exact hnext
            · rw [hnext] at hst'
              exact False.elim (𝒜.models_bot _ hst')
        have hlast_f := hstay_f ((blockList 3 (streamSlice w (a - 3) (a + n))).length - i.val)
          (by have := i.isLt; omega)
        have heq_last : (⟨i.val + ((blockList 3 (streamSlice w (a - 3) (a + n))).length - i.val),
            by omega⟩ : Fin ((blockList 3 (streamSlice w (a - 3) (a + n))).length + 1)) =
            Fin.last _ := by ext; simp [Fin.last]; have := i.isLt; omega
        rw [heq_last, hl] at hlast_f
        exact Bool.false_ne_true hlast_f.symm
      intro r hr
      let idx : Fin (blockList 3 (streamSlice w (a - 3) (a + n))).length := ⟨r, by omega⟩
      have hst' := hst idx
      rw [hall_true idx.castSucc, hall_true idx.succ, RelAlphabetTheory.models_toAlphabetTheory]
        at hst'
      have hget : (blockList 3 (streamSlice w (a - 3) (a + n)))[r]'(by omega) =
          streamBlock 3 w (a + r) := by
        have hbl := blockList_streamSlice (k := 3) w (i := a - 3) (j := a + n) (by omega)
        simp only [hbl, List.getElem_ofFn]
        congr 1; omega
      rw [hget] at hst'
      exact (models_stepTypeGuard_iff _).mp hst'
    -- Extract the sequence `m r` and show `m (r + 1) = m r + 1`.
    let mseq : ∀ r ≤ n, Fin 6 := fun r hr ↦ Classical.choose (hstep_m r hr)
    have hm_spec : ∀ r (hr : r ≤ n),
        ratLtTheory.modelsQF (streamBlock 3 w (a + r))
          (tripleTypeForm 0 1 2 ⟨(mseq r hr).val, by omega⟩) ∧
        ratLtTheory.modelsQF (streamBlock 3 w (a + r))
          (tripleTypeForm 1 2 3 ⟨(mseq r hr).val + 1, by omega⟩) :=
      fun r hr ↦ Classical.choose_spec (hstep_m r hr)
    have hsucc : ∀ r (hr : r + 1 ≤ n),
        (mseq (r + 1) hr).val = (mseq r (by omega)).val + 1 := by
      intro r hr
      have h1 := (hm_spec r (by omega)).2
      have h2 := (hm_spec (r + 1) hr).1
      let ν : Fin 3 → ℚ := fun j ↦ w (a + r - 2 + j.val)
      have h1' : ratLtTheory.modelsQF ν
          (tripleTypeForm 0 1 2 ⟨(mseq r (by omega)).val + 1, by omega⟩) := by
        rw [models_tripleTypeForm_iff] at h1 ⊢
        have hb1 : streamBlock 3 w (a + r) 1 = ν 0 := by
          rw [streamBlock_apply]; simp [ν]; congr 1; omega
        have hb2 : streamBlock 3 w (a + r) 2 = ν 1 := by
          rw [streamBlock_apply]; simp [ν]; congr 1; omega
        have hb3 : streamBlock 3 w (a + r) 3 = ν 2 := by
          rw [streamBlock_apply]; simp [ν]; congr 1; omega
        simpa [hb1, hb2, hb3] using h1
      have h2' : ratLtTheory.modelsQF ν
          (tripleTypeForm 0 1 2 ⟨(mseq (r + 1) hr).val, by omega⟩) := by
        rw [models_tripleTypeForm_iff] at h2 ⊢
        have hb0 : streamBlock 3 w (a + (r + 1)) 0 = ν 0 := by
          rw [streamBlock_apply]; dsimp only [ν]; congr 1
        have hb1 : streamBlock 3 w (a + (r + 1)) 1 = ν 1 := by
          rw [streamBlock_apply]; dsimp only [ν]; congr 1
        have hb2 : streamBlock 3 w (a + (r + 1)) 2 = ν 2 := by
          rw [streamBlock_apply]; dsimp only [ν]; congr 1
        simpa [hb0, hb1, hb2] using h2
      have heq := tripleTypeForm_unique ν 0 1 2 h2' h1'
      exact congr_arg Fin.val heq
    have hlin : ∀ r (hr : r ≤ n), (mseq r hr).val = (mseq 0 (Nat.zero_le n)).val + r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        rw [hsucc r hr, ihr (by omega)]
        omega
    have hlt6 := (mseq n le_rfl).isLt
    have hval := hlin n le_rfl
    omega
  -- Verify `LiteralPumpable` with `w₁ = [0, 0, 0, 0]`, `w₂ = [1, 2, 1]`, `w₃ = [0, 2, 1]`.
  have hlit : LiteralPumpable S hS.total PA hPA_tot WA hWA_tot := by
    rw [literalPumpable_iff]
    let w₁ : List ℚ := [0, 0, 0, 0]
    let w₂ : List ℚ := [1, 2, 1]
    let w₃ : List ℚ := [0, 2, 1]
    have hcheck_blk : ∀ (a b c d : ℚ) (m : Fin 6),
        ratLtTheory.modelsQF ![a, b, c, d] (tripleTypeForm 0 1 2 ⟨m.val, by omega⟩) →
        ratLtTheory.modelsQF ![a, b, c, d] (tripleTypeForm 1 2 3 ⟨m.val + 1, by omega⟩) →
        𝒜.models ![a, b, c, d] (WA.delta true true) := by
      intro a b c d m h1 h2
      rw [RelAlphabetTheory.models_toAlphabetTheory]
      exact (models_stepTypeGuard_iff _).mpr ⟨m, h1, h2⟩
    have hbl2 : blockList 3 (wordSuffix 3 w₁ ++ w₂) =
        [![0, 0, 0, 1], ![0, 0, 1, 2], ![0, 1, 2, 1]] := by
      apply List.ext_getElem
      · rw [length_blockList, List.length_append, length_wordSuffix (by simp [w₁])]; simp [w₂]
      · intro t h₁ h₂
        have ht : t < 3 := by simpa using h₂
        funext j
        rw [getElem_blockList]
        have hu₁ : wordSuffix 3 w₁ = [0, 0, 0] := by
          apply List.ext_getElem
          · rw [length_wordSuffix (by simp [w₁])]; rfl
          · intro i hi₁ hi₂
            rw [getElem_wordSuffix]
            have hi : i < 3 := by simpa using hi₂
            interval_cases i <;> rfl
        simp only [hu₁, w₂]
        interval_cases t <;> fin_cases j <;> rfl
    have hbl3 : blockList 3 (wordSuffix 3 (w₁ ++ w₂) ++ w₃) =
        [![1, 2, 1, 0], ![2, 1, 0, 2], ![1, 0, 2, 1]] := by
      apply List.ext_getElem
      · rw [length_blockList, List.length_append, length_wordSuffix (by simp [w₁, w₂])]; simp [w₃]
      · intro t h₁ h₂
        have ht : t < 3 := by simpa using h₂
        funext j
        rw [getElem_blockList]
        have hu₂ : wordSuffix 3 (w₁ ++ w₂) = [1, 2, 1] := by
          apply List.ext_getElem
          · rw [length_wordSuffix (by simp [w₁, w₂])]; rfl
          · intro i hi₁ hi₂
            rw [getElem_wordSuffix]
            have hi : i < 3 := by simpa using hi₂
            interval_cases i <;> rfl
        simp only [hu₂, w₃]
        interval_cases t <;> fin_cases j <;> rfl
    have hstep_true : ∀ (b : Fin 4 → ℚ), 𝒜.models b (WA.delta true true) →
        WA.step hWA_tot true b = true :=
      fun b hb ↦ (WA.step_eq_iff hWA_det hWA_tot true true b).mpr hb
    have h2_0 : 𝒜.models ![0, 0, 0, 1] (WA.delta true true) :=
      hcheck_blk 0 0 0 1 0
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have h2_1 : 𝒜.models ![0, 0, 1, 2] (WA.delta true true) :=
      hcheck_blk 0 0 1 2 1
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have h2_2 : 𝒜.models ![0, 1, 2, 1] (WA.delta true true) :=
      hcheck_blk 0 1 2 1 2
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have h3_0 : 𝒜.models ![1, 2, 1, 0] (WA.delta true true) :=
      hcheck_blk 1 2 1 0 3
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have h3_1 : 𝒜.models ![2, 1, 0, 2] (WA.delta true true) :=
      hcheck_blk 2 1 0 2 4
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have h3_2 : 𝒜.models ![1, 0, 2, 1] (WA.delta true true) :=
      hcheck_blk 1 0 2 1 5
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
        ((models_tripleTypeForm_iff _ _ _ _ _).mpr (by norm_num))
    have hW2 : WA.Reachable true (blockList 3 (wordSuffix 3 w₁ ++ w₂)) true := by
      rw [hbl2, KSLA.reachable_cons]
      refine ⟨true, h2_0, ?_⟩
      rw [KSLA.reachable_cons]
      refine ⟨true, h2_1, ?_⟩
      rw [KSLA.reachable_singleton]
      exact h2_2
    have hW3 : WA.Reachable true (blockList 3 (wordSuffix 3 (w₁ ++ w₂) ++ w₃)) true := by
      rw [hbl3, KSLA.reachable_cons]
      refine ⟨true, h3_0, ?_⟩
      rw [KSLA.reachable_cons]
      refine ⟨true, h3_1, ?_⟩
      rw [KSLA.reachable_singleton]
      exact h3_2
    refine ⟨w₁, w₂, w₃, (), (), true, by simp [w₁], by simp [w₂], by simp [w₃],
      WA.not_isDeadState_of_mem_final rfl, rfl, rfl,
      (S.reachable_iff_runBlocks hS_det hS_tot _ _ _).mpr rfl,
      (S.reachable_iff_runBlocks hS_det hS_tot _ _ _).mpr rfl,
      (S.reachable_iff_runBlocks hS_det hS_tot _ _ _).mpr rfl,
      (PA.reachable_iff_runBlocks hPA_det hPA_tot _ _ _).mpr rfl,
      (PA.reachable_iff_runBlocks hPA_det hPA_tot _ _ _).mpr rfl,
      (PA.reachable_iff_runBlocks hPA_det hPA_tot _ _ _).mpr rfl,
      hW2, hW2, hW3, ?_, ?_, ?_⟩
    · simp [hbl2, hbl3, runStates_cons, runStates_nil]
    · simp [hbl2, hbl3, runStates_cons, runStates_nil]
    · simp [hbl2, hbl3, runStates_cons, runStates_nil, hstep_true _ h2_0, hstep_true _ h2_1,
        hstep_true _ h2_2, hstep_true _ h3_0, hstep_true _ h3_1, hstep_true _ h3_2]
  -- Prove `BoundedMemory` with explicit constants `N₁ = 7, N₂ = 8` on EVERY stream `w : ℕ → ℚ`.
  have hbd : BoundedMemory S PA hPA_tot WA hWA_tot := by
    rw [boundedMemory_iff]
    refine ⟨7, 8, fun w _ t ↦ ?_⟩
    -- Every active index at step `t'` satisfies `3 + t' ≤ x' + 7`.
    have hact_lb : ∀ (t' x' : ℕ),
        x' ∈ (runProcessor PA hPA_tot WA hWA_tot w t').activeIndices →
        3 + t' ≤ x' + 7 := by
      intro t' x' hx
      cases t' with
      | zero =>
        rw [runProcessor_zero, ProcessorState.init_activeIndices] at hx
        exact False.elim (Finset.notMem_empty _ hx)
      | succ t' =>
        rw [runProcessor_succ, mem_stepProcessor_activeIndices_iff, steps_runProcessor] at hx
        rcases hx with ⟨q', hnd', hcase⟩
        have hq'_true : q' = true := by
          cases q' with
          | false => exact False.elim (hnd' hfalse_dead)
          | true => rfl
        subst hq'_true
        rcases hcase with ⟨_, _, _, rfl⟩ | hold
        · omega
        · obtain ⟨i, hki, hilt, rfl, _, hr⟩ :=
            mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t' true x' hold
          have hle5 : (3 + t' - 1) - (i + 1) ≤ 5 := by
            have heq : (i + 1) + ((3 + t' - 1) - (i + 1)) = 3 + t' - 1 := by omega
            have hr' : WA.Reachable true
                (blockList 3 (streamSlice w ((i + 1) - 3) ((i + 1) + ((3 + t' - 1) - (i + 1)))))
                true := by
              rw [heq]; exact hr
            exact hmax6 w (i + 1) ((3 + t' - 1) - (i + 1)) (by omega) hr'
          omega
    have hwsi_bd : (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤ 7 := by
      rw [wsiCard_eq_activeIndices_card PA hPA_det hPA_tot WA hWA_det hWA_tot w t]
      have hsub : (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices ⊆
          Finset.Ico (3 + t - 7) (3 + t) := by
        intro x' hx'
        rw [Finset.mem_Ico]
        have h1 := hact_lb t x' hx'
        have h2 := (mem_activeIndices_bounds PA hPA_det hPA_tot WA hWA_det hWA_tot w t x' hx').2
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp; omega)
    -- Bound `panes.length` by tracking open-pane count (≤ 1), distinct closed `endIdx`, and
    -- window `[3 + t - 7, 3 + t)` for closed `endIdx`.
    have hpanes_struct : ∀ t',
        ((runProcessor PA hPA_tot WA hWA_tot w t').panes.filter (fun p ↦ p.endIdx.isNone)).length
          ≤ 1 ∧
        ((runProcessor PA hPA_tot WA hWA_tot w t').panes.filterMap Pane.endIdx).Nodup ∧
        ∀ p ∈ (runProcessor PA hPA_tot WA hWA_tot w t').panes, ∀ e : ℕ, p.endIdx = some e →
          3 + t' ≤ e + 7 ∧ e + 1 < 3 + t' := by
      intro t'
      induction t' with
      | zero =>
        refine ⟨by rw [runProcessor_zero, ProcessorState.init_panes]; simp,
          by rw [runProcessor_zero, ProcessorState.init_panes]; simp, ?_⟩
        intro p hp e he
        rw [runProcessor_zero, ProcessorState.init_panes, List.mem_singleton] at hp
        subst hp; simp at he
      | succ t' ih =>
        let s := runProcessor PA hPA_tot WA hWA_tot w t'
        let activeNext := (runProcessor PA hPA_tot WA hWA_tot w (t' + 1)).activeIndices
        by_cases hb : (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ∨
            (1 ≤ s.steps ∧ ∃ q ∈ WA.final, (s.wsi q).Nonempty)
        · have hpanes_eq : (runProcessor PA hPA_tot WA hWA_tot w (t' + 1)).panes =
              prunePanes (closeAndOpenPane s.panes (3 + t' - 1)) activeNext := by
            rw [runProcessor_succ, stepProcessor_panes_of_boundary PA hPA_tot WA hWA_tot w s hb,
              steps_runProcessor, ← runProcessor_succ]
          have hopen1 : ((closeAndOpenPane s.panes (3 + t' - 1)).filter
              (fun p ↦ p.endIdx.isNone)).length ≤ 1 := by
            rw [open_length_closeAndOpenPane]
          have hnodup1 : ((closeAndOpenPane s.panes (3 + t' - 1)).filterMap Pane.endIdx).Nodup := by
            rw [closeAndOpenPane_eq, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
            simp only [List.append_nil]
            exact nodup_close_endIdx (3 + t' - 1) s.panes ih.1 ih.2.1 (fun p hp e he ↦ by
              have hlt := (ih.2.2 p hp e he).2
              omega)
          have hsub : List.Sublist (runProcessor PA hPA_tot WA hWA_tot w (t' + 1)).panes
              (closeAndOpenPane s.panes (3 + t' - 1)) := by
            rw [hpanes_eq]; exact prunePanes_sublist _ _
          refine ⟨le_trans (List.Sublist.length_le (List.Sublist.filter _ hsub)) hopen1,
            hnodup1.sublist (List.Sublist.filterMap _ hsub), ?_⟩
          intro p hp e he
          rw [hpanes_eq, mem_prunePanes_iff] at hp
          rcases hp with ⟨hp1, hkeep⟩
          rw [he] at hkeep
          rcases hkeep with ⟨hne, hmin⟩
          have hlb : 3 + (t' + 1) ≤ e + 7 := by
            have h7 := hact_lb (t' + 1) (activeNext.min' hne) (Finset.min'_mem activeNext hne)
            omega
          have hub : e + 1 < 3 + (t' + 1) := by
            rw [closeAndOpenPane_eq, List.mem_append, List.mem_singleton] at hp1
            rcases hp1 with hmap | rfl
            · rcases List.mem_map.mp hmap with ⟨p₀, hp₀, rfl⟩
              cases hp₀e : p₀.endIdx with
              | none =>
                simp only [hp₀e, Option.some.injEq] at he
                omega
              | some e₀ =>
                simp only [hp₀e, Option.some.injEq] at he
                subst he
                have := (ih.2.2 p₀ hp₀ e₀ hp₀e).2
                omega
            · simp at he
          exact ⟨hlb, hub⟩
        · have hpanes_eq : (runProcessor PA hPA_tot WA hWA_tot w (t' + 1)).panes =
              prunePanes s.panes activeNext := by
            rw [runProcessor_succ, stepProcessor_panes_of_not_boundary PA hPA_tot WA hWA_tot w s hb,
              ← runProcessor_succ]
          have hsub :
              List.Sublist (runProcessor PA hPA_tot WA hWA_tot w (t' + 1)).panes s.panes := by
            rw [hpanes_eq]; exact prunePanes_sublist _ _
          refine ⟨le_trans (List.Sublist.length_le (List.Sublist.filter _ hsub)) ih.1,
            ih.2.1.sublist (List.Sublist.filterMap _ hsub), ?_⟩
          intro p hp e he
          rw [hpanes_eq, mem_prunePanes_iff] at hp
          rcases hp with ⟨hp1, hkeep⟩
          rw [he] at hkeep
          rcases hkeep with ⟨hne, hmin⟩
          have hlb : 3 + (t' + 1) ≤ e + 7 := by
            have h7 := hact_lb (t' + 1) (activeNext.min' hne) (Finset.min'_mem activeNext hne)
            omega
          have hub : e + 1 < 3 + (t' + 1) := by
            have := (ih.2.2 p hp1 e he).2
            omega
          exact ⟨hlb, hub⟩
    have hpanes_bd : (runProcessor PA hPA_tot WA hWA_tot w t).panes.length ≤ 8 := by
      obtain ⟨hopen, hnodup, hbounds⟩ := hpanes_struct t
      rw [length_eq_open_add_closed]
      have hclosed : ((runProcessor PA hPA_tot WA hWA_tot w t).panes.filterMap Pane.endIdx).length
          ≤ 7 := by
        rw [← List.toFinset_card_of_nodup hnodup]
        have hsub : ((runProcessor PA hPA_tot WA hWA_tot w t).panes.filterMap Pane.endIdx).toFinset
            ⊆ Finset.Ico (3 + t - 7) (3 + t) := by
          intro e he
          rw [List.mem_toFinset, List.mem_filterMap] at he
          rcases he with ⟨p, hp, hpe⟩
          have ⟨h1, h2⟩ := hbounds p hp e hpe
          rw [Finset.mem_Ico]
          omega
        exact le_trans (Finset.card_le_card hsub) (by simp; omega)
      omega
    exact ⟨hwsi_bd, hpanes_bd⟩
  exact ⟨hcomp, hS, hPA_tot, hWA_tot, hPA_det, hWA_det, hlit, hbd⟩

end LiteralCounterexample

end Papers.arxiv_2209_04244
