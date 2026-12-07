module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilityStruct

/-!
# Unified Bounded Left-Invertibility

This module formalizes size-nonincreasing bounded left-invertibility (`orL` left/right, `andL`,
`impL` right, and `diaL` into an existing relational atom) parameterized by morphism monotonicity
at strictly smaller derivation sizes, used to prove Appendix Lemma 3(1) (`app-decid-proof.tex:83`)
from Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.LeftInvertMode`: Specification of the five left-invertible
  replacement modes.
* `Papers.arxiv_2210_17139.bounded_left_invert_lt`: Unified size-nonincreasing left-invertibility
  at sizes strictly below the strong-induction bound.

## Source correspondence

* Bounded left-invertibility supporting Appendix Lemma 3(1) (`app-decid-proof.tex:83`) ->
  `LeftInvertMode`, `bounded_left_invert_lt`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-- Specification of the left-invertible replacement modes (`orL` left/right, `andL`, `impL` right,
and `diaL` into an existing relational atom `⟨w, x, u⟩ ∈ R`). -/
inductive LeftInvertMode (L P α : Type*) where
  | orLeft (w : L) (B₁ B₂ : Formula P α)
  | orRight (w : L) (B₁ B₂ : Formula P α)
  | andBoth (w : L) (B₁ B₂ : Formula P α)
  | impRight (w : L) (B₁ B₂ : Formula P α)
  | diaInto (w u : L) (x : ModalChar α) (B : Formula P α)

/-- Principal left formula targeted by an inversion mode `M`. -/
def LeftInvertMode.oldForm {L P α : Type*} :
    LeftInvertMode L P α → LabeledFormula L P α
  | .orLeft w B₁ B₂ => ⟨w, B₁.or B₂⟩
  | .orRight w B₁ B₂ => ⟨w, B₁.or B₂⟩
  | .andBoth w B₁ B₂ => ⟨w, B₁.and B₂⟩
  | .impRight w B₁ B₂ => ⟨w, B₁.imp B₂⟩
  | .diaInto w _ x B => ⟨w, B.dia x⟩

/-- Replacement antecedent multiset produced by inverting `M.oldForm`. -/
def LeftInvertMode.repl {L P α : Type*} :
    LeftInvertMode L P α → Multiset (LabeledFormula L P α)
  | .orLeft w B₁ _ => {⟨w, B₁⟩}
  | .orRight w _ B₂ => {⟨w, B₂⟩}
  | .andBoth w B₁ B₂ => ⟨w, B₁⟩ ::ₘ {⟨w, B₂⟩}
  | .impRight w _ B₂ => {⟨w, B₂⟩}
  | .diaInto _ u _ B => {⟨u, B⟩}

@[simp] theorem LeftInvertMode.repl_orLeft {L P α : Type*} (w : L) (B₁ B₂ : Formula P α) :
    (LeftInvertMode.orLeft w B₁ B₂).repl = {⟨w, B₁⟩} := rfl
@[simp] theorem LeftInvertMode.repl_orRight {L P α : Type*} (w : L) (B₁ B₂ : Formula P α) :
    (LeftInvertMode.orRight w B₁ B₂).repl = {⟨w, B₂⟩} := rfl
@[simp] theorem LeftInvertMode.repl_andBoth {L P α : Type*} (w : L) (B₁ B₂ : Formula P α) :
    (LeftInvertMode.andBoth w B₁ B₂).repl = ⟨w, B₁⟩ ::ₘ {⟨w, B₂⟩} := rfl
@[simp] theorem LeftInvertMode.repl_impRight {L P α : Type*} (w : L) (B₁ B₂ : Formula P α) :
    (LeftInvertMode.impRight w B₁ B₂).repl = {⟨w, B₂⟩} := rfl
@[simp] theorem LeftInvertMode.repl_diaInto {L P α : Type*} (w u : L) (x : ModalChar α)
    (B : Formula P α) : (LeftInvertMode.diaInto w u x B).repl = {⟨u, B⟩} := rfl

/-- Relational side condition required for inversion mode `M` (namely $w R_x u \in \mathcal{R}$ for
`diaInto`, and `True` for propositional modes). -/
def LeftInvertMode.relCond {L P α : Type*} :
    LeftInvertMode L P α → Multiset (RelAtom L α) → Prop
  | .diaInto w u x _, R => ⟨w, x, u⟩ ∈ R
  | _, _ => True

/-- Finite set of world labels mentioned directly by inversion mode `M`. -/
def LeftInvertMode.extraLabels {L P α : Type*} : LeftInvertMode L P α → Set L
  | .diaInto w u _ _ => {w, u}
  | .orLeft w _ _ => {w}
  | .orRight w _ _ => {w}
  | .andBoth w _ _ => {w}
  | .impRight w _ _ => {w}

theorem LeftInvertMode.extraLabels_finite {L P α : Type*} (M : LeftInvertMode L P α) :
    M.extraLabels.Finite := by
  cases M <;> simp [LeftInvertMode.extraLabels]

theorem LeftInvertMode.relCond_cons {L P α : Type*} {M : LeftInvertMode L P α}
    {R : Multiset (RelAtom L α)} (h : M.relCond R) (r : RelAtom L α) :
    M.relCond (r ::ₘ R) := by
  cases M <;> first | trivial | exact Multiset.mem_cons_of_mem h

theorem LeftInvertMode.repl_bounded {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (M : LeftInvertMode L P α)
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hb : IsBoundedSeq Λ₀ ⟨R, M.oldForm ::ₘ Γ, v₀, A⟩) (hR : M.relCond R) :
    IsBoundedSeq Λ₀ ⟨R, M.repl + Γ, v₀, A⟩ := by
  rcases hb with ⟨E, hrels, hdep, hlbl, hforms⟩
  dsimp only at hrels
  have hold := hforms M.oldForm (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hold_lbl : M.oldForm.label ∈ E.labels :=
    hlbl (Or.inl (Or.inr ⟨M.oldForm, Multiset.mem_cons_self _ _, rfl⟩))
  have hrepl_props : ∀ lf ∈ M.repl,
      lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
      lf.form.modalDepth + E.depth lf.label ≤ modalDepthSeq Λ₀ := by
    intro lf hlf
    cases M with
    | orLeft w B₁ B₂ =>
      rcases Multiset.mem_singleton.mp hlf with rfl
      simp only [LeftInvertMode.oldForm, Formula.modalDepth_or] at hold hold_lbl
      exact ⟨hold_lbl,
        sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
        by dsimp only; omega⟩
    | orRight w B₁ B₂ =>
      rcases Multiset.mem_singleton.mp hlf with rfl
      simp only [LeftInvertMode.oldForm, Formula.modalDepth_or] at hold hold_lbl
      exact ⟨hold_lbl,
        sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
        by dsimp only; omega⟩
    | andBoth w B₁ B₂ =>
      simp only [LeftInvertMode.oldForm, Formula.modalDepth_and] at hold hold_lbl
      dsimp only [LeftInvertMode.repl] at hlf
      rcases Multiset.mem_cons.mp hlf with rfl | hlf'
      · exact ⟨hold_lbl,
          sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
          by dsimp only; omega⟩
      · rcases Multiset.mem_singleton.mp hlf' with rfl
        exact ⟨hold_lbl,
          sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
          by dsimp only; omega⟩
    | impRight w B₁ B₂ =>
      rcases Multiset.mem_singleton.mp hlf with rfl
      simp only [LeftInvertMode.oldForm, Formula.modalDepth_imp] at hold hold_lbl
      exact ⟨hold_lbl,
        sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
        by dsimp only; omega⟩
    | diaInto w u x B =>
      rcases Multiset.mem_singleton.mp hlf with rfl
      simp only [LeftInvertMode.oldForm, Formula.modalDepth_dia, LeftInvertMode.relCond] at hold hR
      have hrE : (⟨w, x, u⟩ : RelAtom L α) ∈ E.rels := hrels.symm ▸ hR
      rcases E.edge_depth_dichotomy hrE with ⟨_, _, ht₀, _, hdt⟩ | ⟨_, _, _, htE, hdt⟩
      · dsimp only at hdt
        exact ⟨E.base_labels_subset ht₀,
          sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
          by dsimp only; omega⟩
      · dsimp only at hdt
        exact ⟨htE,
          sufo_sub hold.1 (by simp [Formula.self_mem_subformulaList]),
          by dsimp only; omega⟩
  refine ⟨E, hrels, hdep, ?_, ?_⟩
  · rintro z ((hr | ⟨lf, hlf, rfl⟩) | hc)
    · exact hlbl (Or.inl (Or.inl hr))
    · rcases Multiset.mem_add.mp hlf with h1 | h2
      · exact (hrepl_props lf h1).1
      · exact hlbl (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem h2, rfl⟩))
    · exact hlbl (Or.inr hc)
  · intro lf hlf
    rcases Multiset.mem_cons.mp hlf with rfl | hlf'
    · exact hforms ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
    · rcases Multiset.mem_add.mp hlf' with h1 | h2
      · exact ⟨(hrepl_props lf h1).2.1, (hrepl_props lf h1).2.2⟩
      · exact hforms lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h2))

/-- Unified size-nonincreasing left-invertibility at sizes `< bound`, parameterized by
monotonicity `ih_le` at strictly smaller sizes `< bound`. -/
theorem bounded_left_invert_lt {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {bound : ℕ}
    (ih_le : ∀ m < bound, ∀ {Λ₁ Λ₂ : LabeledSequent L P α},
      BoundedLe Λ₀ Λ₁ Λ₂ → IsBoundedSeq Λ₀ Λ₂ →
      BoundedDerivAt 𝒜 Λ₀ m Λ₁ → ∃ k ≤ m, BoundedDerivAt 𝒜 Λ₀ k Λ₂)
    (M : LeftInvertMode L P α) :
    ∀ m < bound, ∀ {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v₀ : L} {A : Formula P α},
      M.relCond R →
      BoundedDerivAt 𝒜 Λ₀ m ⟨R, M.oldForm ::ₘ Γ, v₀, A⟩ →
      ∃ k ≤ m, BoundedDerivAt 𝒜 Λ₀ k ⟨R, M.repl + Γ, v₀, A⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro hm R Γ v₀ A hR hd
    have hb_out : IsBoundedSeq Λ₀ ⟨R, M.repl + Γ, v₀, A⟩ :=
      M.repl_bounded (isBoundedSeq_of_boundedDerivAt hd) hR
    have hnot_atom : ∀ p, M.oldForm.form ≠ .atom p := by cases M <;> intro p h <;> cases h
    have hnot_bot : M.oldForm.form ≠ .bot := by cases M <;> intro h <;> cases h
    have hnot_box : ∀ x B, M.oldForm.form ≠ .box x B := by cases M <;> intro x B h <;> cases h
    have hrepl_labels : ∀ lf ∈ M.repl, lf.label ∈ M.extraLabels := by
      cases M <;> intro lf hlf <;> simp only [LeftInvertMode.repl, LeftInvertMode.extraLabels,
        Multiset.mem_singleton, Multiset.mem_cons, Set.mem_singleton_iff,
        Set.mem_insert_iff] at hlf ⊢
      all_goals try (subst hlf; simp)
      · rcases hlf with rfl | rfl <;> simp
    have hfresh_out : ∀ {u' : L}, u' ∉ M.extraLabels →
        u' ∉ (LabeledSequent.mk R (M.oldForm ::ₘ Γ) v₀ A).labels →
        u' ∉ (LabeledSequent.mk R (M.repl + Γ) v₀ A).labels := by
      intro u' huM huΛ
      rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
      · exact huΛ (Or.inl (Or.inl hr))
      · rcases Multiset.mem_add.mp hlf with h1 | h2
        · exact huM (hrepl_labels lf h1)
        · exact huΛ (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem h2, rfl⟩))
      · exact huΛ (Or.inr hc)
    generalize hΛ : (LabeledSequent.mk R (M.oldForm ::ₘ Γ) v₀ A) = Λ at hd
    cases hd with
    | leaf _ h => exact False.elim h
    | @id R₁ Γ₁ w₁ p _ =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      have hne : (⟨v₀, .atom p⟩ : LabeledFormula L P α) ≠ M.oldForm :=
        fun h => hnot_atom p (congrArg LabeledFormula.form h).symm
      have hmem : (⟨v₀, .atom p⟩ : LabeledFormula L P α) ∈ Γ :=
        (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left hne
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
      rw [Multiset.add_cons] at hb_out ⊢
      exact ⟨0, Nat.zero_le _, .id R (M.repl + Γ') v₀ p hb_out⟩
    | @botL R₁ Γ₁ w₁ u₁ A₁ _ =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      have hne : (⟨w₁, .bot⟩ : LabeledFormula L P α) ≠ M.oldForm :=
        fun h => hnot_bot (congrArg LabeledFormula.form h).symm
      have hmem : (⟨w₁, .bot⟩ : LabeledFormula L P α) ∈ Γ :=
        (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left hne
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
      rw [Multiset.add_cons] at hb_out ⊢
      exact ⟨0, Nat.zero_le _, .botL R (M.repl + Γ') w₁ v₀ A hb_out⟩
    | @serD n' _ _ w₁ u₁ _ x _ hb₁ hser hfresh d' =>
      cases hΛ
      rcases hb₁ with ⟨E₁, hrels₁, _, hlbl₁, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
      have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
      rcases ((E₁.labels_finite.union M.extraLabels_finite).union
        (Set.toFinite {w₁, u₁})).exists_notMem with ⟨u', hu'⟩
      have hu'E₁ : u' ∉ E₁.labels := fun h => hu' (Or.inl (Or.inl h))
      have hu'M : u' ∉ M.extraLabels := fun h => hu' (Or.inl (Or.inr h))
      have hu'_not_base : u' ∉ Λ₀.labels := fun h => hu'E₁ (E₁.base_labels_subset h)
      have hu'_not_Λ : u' ∉ (LabeledSequent.mk R (M.oldForm ::ₘ Γ) v₀ A).labels :=
        fun h => hu'E₁ (hlbl₁ h)
      have hswap := boundedDerivAt_swap_nonbase hfacts.2.1 hu'_not_base d'
      have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := R) (Γ := M.oldForm ::ₘ Γ)
        (v := v₀)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'_not_Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hu'_not_Λ (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'_not_Λ (Or.inr (by simp [h])))
      have hwu' : w₁ ≠ u' := fun h => hu' (Or.inr (Or.inl h.symm))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hfacts.2.2.2.1 hwu',
        hfix.1, hfix.2.2] at hswap
      have hΓ_fix : Multiset.map (LabeledFormula.mapLabel (Equiv.swap u₁ u')) (M.oldForm ::ₘ Γ) =
          M.oldForm ::ₘ Γ := hfix.2.1
      rw [Multiset.map_cons] at hΓ_fix
      rw [hΓ_fix] at hswap
      rcases ihm n' (Nat.lt_succ_self _) (by omega) (M.relCond_cons hR _) hswap with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hb_out hser (hfresh_out hu'M hu'_not_Λ) dk⟩
    | @orL n₁ n₂ _ Γ₁ w₁ _ B₁ B₂ _ _ d₁ d₂ =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      by_cases heq : M.oldForm = ⟨w₁, B₁.or B₂⟩
      · have hΓeq : Γ = Γ₁ := (Multiset.cons_inj_right M.oldForm).mp (hctx.trans (by rw [heq]))
        subst hΓeq
        cases M with
        | orLeft w B₁' B₂' =>
          dsimp only [LeftInvertMode.oldForm] at heq; cases heq
          exact ⟨n₁, by omega, by simpa [LeftInvertMode.repl] using d₁⟩
        | orRight w B₁' B₂' =>
          dsimp only [LeftInvertMode.oldForm] at heq; cases heq
          exact ⟨n₂, by omega, by simpa [LeftInvertMode.repl] using d₂⟩
        | andBoth _ _ _ => cases heq
        | impRight _ _ _ => cases heq
        | diaInto _ _ _ _ => cases heq
      · have hmem : (⟨w₁, B₁.or B₂⟩ : LabeledFormula L P α) ∈ Γ :=
          (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left (Ne.symm heq)
        rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
        have hΓ₁ : Γ₁ = M.oldForm ::ₘ Γ' := by
          apply (Multiset.cons_inj_right ⟨w₁, B₁.or B₂⟩).mp; rw [← hctx, Multiset.cons_swap]
        subst hΓ₁
        rw [Multiset.cons_swap] at d₁ d₂
        rcases ihm n₁ (by omega) (by omega) hR d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ihm n₂ (by omega) (by omega) hR d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.add_cons] at dk₁ dk₂ hb_out ⊢
        exact ⟨k₁ + k₂ + 1, by omega, .orL hb_out dk₁ dk₂⟩
    | @orR₁ n' _ _ _ A₁ A₂ _ d' =>
      cases hΛ
      rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ hb_out dk⟩
    | @orR₂ n' _ _ _ A₁ A₂ _ d' =>
      cases hΛ
      rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ hb_out dk⟩
    | @andL n' _ Γ₁ w₁ _ B₁ B₂ _ _ d' =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      by_cases heq : M.oldForm = ⟨w₁, B₁.and B₂⟩
      · have hΓeq : Γ = Γ₁ := (Multiset.cons_inj_right M.oldForm).mp (hctx.trans (by rw [heq]))
        subst hΓeq
        cases M with
        | andBoth w B₁' B₂' =>
          dsimp only [LeftInvertMode.oldForm] at heq; cases heq
          exact ⟨n', by omega, by simpa [LeftInvertMode.repl] using d'⟩
        | orLeft _ _ _ => cases heq
        | orRight _ _ _ => cases heq
        | impRight _ _ _ => cases heq
        | diaInto _ _ _ _ => cases heq
      · have hmem : (⟨w₁, B₁.and B₂⟩ : LabeledFormula L P α) ∈ Γ :=
          (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left (Ne.symm heq)
        rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
        have hΓ₁ : Γ₁ = M.oldForm ::ₘ Γ' := by
          apply (Multiset.cons_inj_right ⟨w₁, B₁.and B₂⟩).mp; rw [← hctx, Multiset.cons_swap]
        subst hΓ₁
        have hperm : ⟨w₁, B₁⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ M.oldForm ::ₘ Γ' =
            M.oldForm ::ₘ ⟨w₁, B₁⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ Γ' := by
          rw [Multiset.cons_swap ⟨w₁, B₂⟩ M.oldForm, Multiset.cons_swap ⟨w₁, B₁⟩ M.oldForm]
        rw [hperm] at d'
        rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
        rw [Multiset.add_cons, Multiset.add_cons] at dk
        rw [Multiset.add_cons] at hb_out ⊢
        exact ⟨k + 1, Nat.succ_le_succ hk, .andL hb_out dk⟩
    | @andR n₁ n₂ _ _ _ A₁ A₂ _ d₁ d₂ =>
      cases hΛ
      rcases ihm n₁ (by omega) (by omega) hR d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ihm n₂ (by omega) (by omega) hR d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .andR hb_out dk₁ dk₂⟩
    | @impL n₁ n₂ _ Γ₁ w₁ _ B₁ B₂ _ _ d₁ d₂ =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      by_cases heq : M.oldForm = ⟨w₁, B₁.imp B₂⟩
      · have hΓeq : Γ = Γ₁ := (Multiset.cons_inj_right M.oldForm).mp (hctx.trans (by rw [heq]))
        subst hΓeq
        cases M with
        | impRight w B₁' B₂' =>
          dsimp only [LeftInvertMode.oldForm] at heq; cases heq
          exact ⟨n₂, by omega, by simpa [LeftInvertMode.repl] using d₂⟩
        | orLeft _ _ _ => cases heq
        | orRight _ _ _ => cases heq
        | andBoth _ _ _ => cases heq
        | diaInto _ _ _ _ => cases heq
      · have hmem : (⟨w₁, B₁.imp B₂⟩ : LabeledFormula L P α) ∈ Γ :=
          (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left (Ne.symm heq)
        rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
        have hΓ₁ : Γ₁ = M.oldForm ::ₘ Γ' := by
          apply (Multiset.cons_inj_right ⟨w₁, B₁.imp B₂⟩).mp; rw [← hctx, Multiset.cons_swap]
        subst hΓ₁
        rw [Multiset.cons_swap] at d₁ d₂
        rcases ihm n₁ (by omega) (by omega) hR d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ihm n₂ (by omega) (by omega) hR d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.add_cons] at dk₁ dk₂ hb_out ⊢
        exact ⟨k₁ + k₂ + 1, by omega, .impL hb_out dk₁ dk₂⟩
    | @impR n' _ _ _ A₁ A₂ _ d' =>
      cases hΛ
      rw [Multiset.cons_swap] at d'
      rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR hb_out dk⟩
    | @diaL n' _ Γ₁ w₁ u₁ _ x B₀ _ hb₁ hfresh d' =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      by_cases heq : M.oldForm = ⟨w₁, B₀.dia x⟩
      · have hΓeq : Γ = Γ₁ := (Multiset.cons_inj_right M.oldForm).mp (hctx.trans (by rw [heq]))
        subst hΓeq
        cases M with
        | diaInto w u x' B' =>
          dsimp only [LeftInvertMode.oldForm, LeftInvertMode.relCond] at heq hR
          cases heq
          rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
          rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
          have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
          let g : L → L := Function.update id u₁ u
          have hle_g : BoundedLe Λ₀ ⟨⟨w₁, x, u₁⟩ ::ₘ R, ⟨u₁, B₀⟩ ::ₘ Γ, v₀, A⟩
              ⟨R, ⟨u, B₀⟩ ::ₘ Γ, v₀, A⟩ := by
            refine ⟨rfl, g, ?_, ?_, ?_, ?_⟩
            · intro z hz
              have hne : z ≠ u₁ := fun h => hfacts.2.1 (h ▸ hz)
              simp [g, hne]
            · intro z D hz
              rcases Multiset.mem_cons.mp hz with h1 | hz'
              · cases h1; simp [g]
              · have hne : z ≠ u₁ := fun h =>
                  hfresh (Or.inl (Or.inr ⟨⟨z, D⟩, Multiset.mem_cons_of_mem hz', h.symm⟩))
                simp only [g, Function.update_of_ne hne, id_eq]
                exact Multiset.mem_cons_of_mem hz'
            · have hne : v₀ ≠ u₁ := fun h => hfresh (Or.inr (by simp [h]))
              simp [g, hne]
            · intro r hr
              rcases Multiset.mem_cons.mp hr with rfl | hr'
              · simpa [relAtom_mapLabel_def, g, hfacts.2.2.2.1] using hR
              · have hne_s : r.src ≠ u₁ := fun h =>
                  hfresh (Or.inl (Or.inl ⟨r, hr', Or.inl h.symm⟩))
                have hne_t : r.tgt ≠ u₁ := fun h =>
                  hfresh (Or.inl (Or.inl ⟨r, hr', Or.inr h.symm⟩))
                have hmap : r.mapLabel g = r := by
                  cases r; simp [relAtom_mapLabel_def, g, hne_s, hne_t]
                rw [hmap]; exact hr'
          rcases ih_le n' (by omega) hle_g (by simpa [LeftInvertMode.repl] using hb_out) d' with
            ⟨k, hk, dk⟩
          exact ⟨k, by omega, by simpa [LeftInvertMode.repl] using dk⟩
        | orLeft _ _ _ => cases heq
        | orRight _ _ _ => cases heq
        | andBoth _ _ _ => cases heq
        | impRight _ _ _ => cases heq
      · have hmem : (⟨w₁, B₀.dia x⟩ : LabeledFormula L P α) ∈ Γ :=
          (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left (Ne.symm heq)
        rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
        have hΓ₁ : Γ₁ = M.oldForm ::ₘ Γ' := by
          apply (Multiset.cons_inj_right ⟨w₁, B₀.dia x⟩).mp; rw [← hctx, Multiset.cons_swap]
        subst hΓ₁
        rcases hb₁ with ⟨E₁, hrels₁, _, hlbl₁, _⟩
        rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
        have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
        rcases ((E₁.labels_finite.union M.extraLabels_finite).union
          (Set.toFinite {w₁, u₁})).exists_notMem with ⟨u', hu'⟩
        have hu'E₁ : u' ∉ E₁.labels := fun h => hu' (Or.inl (Or.inl h))
        have hu'M : u' ∉ M.extraLabels := fun h => hu' (Or.inl (Or.inr h))
        have hu'_not_base : u' ∉ Λ₀.labels := fun h => hu'E₁ (E₁.base_labels_subset h)
        have hu'_not_Λ : u' ∉ (LabeledSequent.mk R (M.oldForm ::ₘ ⟨w₁, B₀.dia x⟩ ::ₘ Γ')
            v₀ A).labels := fun h => by
          apply hu'E₁; apply hlbl₁
          have hsw : LabeledSequent.mk R (⟨w₁, B₀.dia x⟩ ::ₘ M.oldForm ::ₘ Γ') v₀ A =
              ⟨R, M.oldForm ::ₘ ⟨w₁, B₀.dia x⟩ ::ₘ Γ', v₀, A⟩ := by rw [Multiset.cons_swap]
          exact hsw ▸ h
        have hswap := boundedDerivAt_swap_nonbase hfacts.2.1 hu'_not_base d'
        have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := R)
          (Γ := M.oldForm ::ₘ Γ') (v := v₀)
          (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'_not_Λ (Or.inl (Or.inl h)))
          (fun h => hfresh (Or.inl (Or.inr (by
            rcases h with ⟨lf, hlf, rfl⟩
            exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
          (fun h => hu'_not_Λ (Or.inl (Or.inr (by
            rcases h with ⟨lf, hlf, rfl⟩
            exact ⟨lf, (Multiset.mem_cons.mp hlf).elim (fun h => h ▸ Multiset.mem_cons_self _ _)
              (fun h => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)), rfl⟩))))
          (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'_not_Λ (Or.inr (by simp [h])))
        have hwu' : w₁ ≠ u' := fun h => hu' (Or.inr (Or.inl h.symm))
        have hswap' : BoundedDerivAt 𝒜 Λ₀ n'
            ⟨⟨w₁, x, u'⟩ ::ₘ R, ⟨u', B₀⟩ ::ₘ M.oldForm ::ₘ Γ', v₀, A⟩ := by
          have h1 : (LabeledSequent.mk (⟨w₁, x, u₁⟩ ::ₘ R)
              (⟨u₁, B₀⟩ ::ₘ M.oldForm ::ₘ Γ') v₀ A).mapLabel (Equiv.swap u₁ u') =
              ⟨⟨w₁, x, u'⟩ ::ₘ R, ⟨u', B₀⟩ ::ₘ M.oldForm ::ₘ Γ', v₀, A⟩ := by
            rw [labeledSequent_mapLabel_def, Multiset.map_cons, Multiset.map_cons,
              relAtom_mapLabel_def, labeledFormula_mapLabel_def, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hfacts.2.2.2.1 hwu', hfix.1, hfix.2.1, hfix.2.2]
          exact h1 ▸ hswap
        rw [Multiset.cons_swap] at hswap'
        rcases ihm n' (Nat.lt_succ_self _) (by omega) (M.relCond_cons hR _) hswap' with
          ⟨k, hk, dk⟩
        rw [Multiset.add_cons] at dk hb_out ⊢
        have hfr' := hfresh_out hu'M hu'_not_Λ
        rw [Multiset.add_cons] at hfr'
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaL hb_out hfr' dk⟩
    | @boxR n' _ _ _ u₁ x B₀ hb₁ hfresh d' =>
      cases hΛ
      rcases hb₁ with ⟨E₁, hrels₁, _, hlbl₁, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
      have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
      rcases ((E₁.labels_finite.union M.extraLabels_finite).union
        (Set.toFinite {v₀, u₁})).exists_notMem with ⟨u', hu'⟩
      have hu'E₁ : u' ∉ E₁.labels := fun h => hu' (Or.inl (Or.inl h))
      have hu'M : u' ∉ M.extraLabels := fun h => hu' (Or.inl (Or.inr h))
      have hu'_not_base : u' ∉ Λ₀.labels := fun h => hu'E₁ (E₁.base_labels_subset h)
      have hu'_not_Λ : u' ∉ (LabeledSequent.mk R (M.oldForm ::ₘ Γ) v₀ (B₀.box x)).labels :=
        fun h => hu'E₁ (hlbl₁ h)
      have hswap := boundedDerivAt_swap_nonbase hfacts.2.1 hu'_not_base d'
      have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := R) (Γ := M.oldForm ::ₘ Γ)
        (v := v₀)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'_not_Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hu'_not_Λ (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'_not_Λ (Or.inr (by simp [h])))
      have hvu' : v₀ ≠ u' := fun h => hu' (Or.inr (Or.inl h.symm))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hfacts.2.2.2.1 hvu', hfix.1] at hswap
      have hΓ_fix : Multiset.map (LabeledFormula.mapLabel (Equiv.swap u₁ u')) (M.oldForm ::ₘ Γ) =
          M.oldForm ::ₘ Γ := hfix.2.1
      rw [Multiset.map_cons] at hΓ_fix
      rw [hΓ_fix] at hswap
      rcases ihm n' (Nat.lt_succ_self _) (by omega) (M.relCond_cons hR _) hswap with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR hb_out (hfresh_out hu'M hu'_not_Λ) dk⟩
    | @propDia n' _ _ _ u₁ x B₀ _ hp d' =>
      cases hΛ
      rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propDia hb_out hp dk⟩
    | @propBox n' _ Γ₁ w₁ u₁ _ x B₀ _ _ hp d' =>
      have ⟨hReq, hctx, hv_eq, hA_eq⟩ := LabeledSequent.mk.inj hΛ
      subst hReq; subst hv_eq; subst hA_eq
      have hne : (⟨w₁, B₀.box x⟩ : LabeledFormula L P α) ≠ M.oldForm :=
        fun h => hnot_box x B₀ (congrArg LabeledFormula.form h).symm
      have hmem : (⟨w₁, B₀.box x⟩ : LabeledFormula L P α) ∈ Γ :=
        (Multiset.mem_cons.mp (hctx ▸ Multiset.mem_cons_self _ _)).resolve_left hne
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ', rfl⟩
      have hΓ₁ : Γ₁ = M.oldForm ::ₘ Γ' := by
        apply (Multiset.cons_inj_right ⟨w₁, B₀.box x⟩).mp; rw [← hctx, Multiset.cons_swap]
      subst hΓ₁
      have hperm : ⟨w₁, B₀.box x⟩ ::ₘ ⟨u₁, B₀⟩ ::ₘ M.oldForm ::ₘ Γ' =
          M.oldForm ::ₘ ⟨w₁, B₀.box x⟩ ::ₘ ⟨u₁, B₀⟩ ::ₘ Γ' := by
        rw [Multiset.cons_swap ⟨u₁, B₀⟩ M.oldForm, Multiset.cons_swap ⟨w₁, B₀.box x⟩ M.oldForm]
      rw [hperm] at d'
      rcases ihm n' (Nat.lt_succ_self _) (by omega) hR d' with ⟨k, hk, dk⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dk
      rw [Multiset.add_cons] at hb_out ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .propBox hb_out hp dk⟩

end Papers.arxiv_2210_17139
