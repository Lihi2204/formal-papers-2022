module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.InfoModels

/-!
# Propositional Inquisitive Logic and Semantic Concepts (`arXiv:2203.12253`, Section 2)

Inquisitive entailment (`InqEntails`), propositional inquisitive logic `InqL`, the full-model
characterization, equivalence with `inqB`, and model-relative inquisitive
concepts: propositions, alternatives, inquisitiveness, informativeness, questions, and statements.

## Main declarations

- `Papers.arxiv_2203_12253.InqEntails`,
  `Papers.arxiv_2203_12253.inqEntails_iff_teamModels`,
  `Papers.arxiv_2203_12253.inqEntails_univ`, `Papers.arxiv_2203_12253.InqL`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_teamModels_univ`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_mem_inqB`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_forall_isFull`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_fullModel`.
- `Papers.arxiv_2203_12253.InfoModel.proposition`,
  `Papers.arxiv_2203_12253.InfoModel.IsAlternative`,
  `Papers.arxiv_2203_12253.InfoModel.exists_isAlternative_superset`,
  `Papers.arxiv_2203_12253.InfoModel.IsInquisitive`,
  `Papers.arxiv_2203_12253.InfoModel.IsInformative`,
  `Papers.arxiv_2203_12253.InfoModel.IsQuestion`,
  `Papers.arxiv_2203_12253.InfoModel.IsStatement`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Entailment, $\mathbf{InqB}$, and full-model characterization (, L475–489):
  `InqEntails`, `InqL`, `mem_inqL_iff_forall_isFull`, `mem_inqL_iff_fullModel`.
- Alternatives, propositions, inquisitiveness, informativeness, questions, and statements
  (, , L534–568):
  `InfoModel.proposition`, `InfoModel.IsAlternative`, `InfoModel.IsInquisitive`,
  `InfoModel.IsInformative`, `InfoModel.IsQuestion`, `InfoModel.IsStatement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Inquisitive Entailment, $\mathbf{InqB}$, and Full-Model Characterization -/

section Entailment

variable {P : Type u}

/-- Inquisitive semantic entailment `Γ ⊩ α`: for every model `M` (on world type `W : Type u`)
and state `s ⊆ M.worlds`, if `M` supports every `γ ∈ Γ` at `s`, then `M` supports `α` at `s`. -/
def InqEntails (Γ : Set (IntFormula P)) (α : IntFormula P) : Prop :=
  ∀ (W : Type u) (M : InfoModel P W) (s : Set W),
    s ⊆ M.worlds → (∀ γ ∈ Γ, M.Supports s γ) → M.Supports s α

lemma inqEntails_def (Γ : Set (IntFormula P)) (α : IntFormula P) :
    InqEntails Γ α = ∀ (W : Type u) (M : InfoModel P W) (s : Set W),
      s ⊆ M.worlds → (∀ γ ∈ Γ, M.Supports s γ) → M.Supports s α := rfl

@[simp, grind =]
lemma inqEntails_iff {Γ : Set (IntFormula P)} {α : IntFormula P} :
    InqEntails Γ α ↔ ∀ (W : Type u) (M : InfoModel P W) (s : Set W),
      s ⊆ M.worlds → (∀ γ ∈ Γ, M.Supports s γ) → M.Supports s α := Iff.rfl

/-- Entailment over `InfoModel` coincides with entailment over `PropTeam P` and across arbitrary
world universes `Type w`. -/
theorem inqEntails_iff_teamModels {Γ : Set (IntFormula P)} {α : IntFormula P} :
    InqEntails Γ α ↔ ∀ t : PropTeam P, (∀ γ ∈ Γ, γ.TeamModels t) → α.TeamModels t := by
  refine ⟨fun h t ht ↦ ?_, fun h W M s hs hΓ ↦ ?_⟩
  · have hM := h (PropAssignment P) (infoModelOfAssignments P) t (Set.subset_univ t)
    rw [InfoModel.supports_iff_teamModels (M := infoModelOfAssignments P) (Set.subset_univ t),
      infoModelOfAssignments_toPropTeam] at hM
    exact hM fun γ hγ ↦ (InfoModel.supports_iff_teamModels (M := infoModelOfAssignments P)
      (Set.subset_univ t) γ).mpr (by rw [infoModelOfAssignments_toPropTeam]; exact ht γ hγ)
  · rw [InfoModel.supports_iff_teamModels hs]
    exact h (M.toPropTeam s) fun γ hγ ↦ (InfoModel.supports_iff_teamModels hs γ).mp (hΓ γ hγ)

/-- Universe-polymorphic form of `InqEntails`: validity across `Type u` implies validity across any
`Type w`. -/
theorem inqEntails_univ {Γ : Set (IntFormula P)} {α : IntFormula P} (h : InqEntails Γ α)
    (W : Type w) (M : InfoModel P W) (s : Set W) (hs : s ⊆ M.worlds)
    (hΓ : ∀ γ ∈ Γ, M.Supports s γ) : M.Supports s α := by
  rw [InfoModel.supports_iff_teamModels hs]
  exact inqEntails_iff_teamModels.mp h (M.toPropTeam s)
    fun γ hγ ↦ (InfoModel.supports_iff_teamModels hs γ).mp (hΓ γ hγ)

/-- Propositional inquisitive logic `InqL P`: formulas supported by all states in all models. -/
def InqL (P : Type u) : Set (IntFormula P) :=
  {α : IntFormula P | InqEntails ∅ α}

lemma inqL_def (P : Type u) : InqL P = {α : IntFormula P | InqEntails ∅ α} := rfl

@[simp, grind =]
lemma mem_inqL_iff {α : IntFormula P} : α ∈ InqL P ↔ InqEntails ∅ α := Iff.rfl

/-- Characterization of `InqL P` via propositional team validity. -/
theorem mem_inqL_iff_teamModels_univ {α : IntFormula P} :
    α ∈ InqL P ↔ α.TeamModels (Set.univ : PropTeam P) := by
  rw [mem_inqL_iff, inqEntails_iff_teamModels]
  exact ⟨fun h ↦ h Set.univ fun _ hγ ↦ hγ.elim,
    fun h t _ ↦ h.anti (Set.subset_univ t)⟩

/-- For `P = ℕ`, `InqL ℕ` coincides identically with `inqB`. -/
theorem mem_inqL_iff_mem_inqB {α : IntFormula ℕ} : α ∈ InqL ℕ ↔ α ∈ inqB := by
  rw [mem_inqL_iff_teamModels_univ, mem_inqB_iff_teamModels_univ]

/-- **Proposition**: `α ∈ InqL P` iff for every full model `M`,
`M.Supports M.worlds α`. -/
theorem mem_inqL_iff_forall_isFull {α : IntFormula P} :
    α ∈ InqL P ↔ ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.Supports M.worlds α := by
  refine ⟨fun h W M _ ↦ h W M M.worlds Set.Subset.rfl fun _ hγ ↦ hγ.elim, fun h ↦ ?_⟩
  rw [mem_inqL_iff_teamModels_univ]
  have hfull := h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P)
  rw [InfoModel.supports_iff_teamModels Set.Subset.rfl] at hfull
  have huniv : (InfoModel.fullModel P).toPropTeam (InfoModel.fullModel P).worlds = Set.univ := by
    ext w
    simp only [InfoModel.mem_toPropTeam_iff, InfoModel.fullModel_worlds, Set.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨{p | w p = true}, ?_⟩⟩
    ext p
    exact Bool.eq_iff_iff.mpr (InfoModel.toAssignment_eq_true_iff _ _ _)
  rwa [huniv] at hfull

/-- Single canonical full-model test for `InqL P`: `α ∈ InqL P` iff
`(InfoModel.fullModel P).Supports Set.univ α`. -/
theorem mem_inqL_iff_fullModel {α : IntFormula P} :
    α ∈ InqL P ↔ (InfoModel.fullModel P).Supports Set.univ α :=
  ⟨fun h ↦ mem_inqL_iff_forall_isFull.mp h (Set P) (InfoModel.fullModel P)
      (InfoModel.isFull_fullModel P),
    fun h ↦ by
      rw [mem_inqL_iff_teamModels_univ]
      rw [InfoModel.supports_iff_teamModels (Set.subset_univ _)] at h
      have huniv : (InfoModel.fullModel P).toPropTeam Set.univ = Set.univ := by
        ext w
        simp only [InfoModel.mem_toPropTeam_iff, InfoModel.fullModel_worlds, Set.mem_univ,
          true_and]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨{p | w p = true}, ?_⟩⟩
        ext p
        exact Bool.eq_iff_iff.mpr (InfoModel.toAssignment_eq_true_iff _ _ _)
      rwa [huniv] at h⟩

end Entailment

/-! ### Alternatives, Propositions, Inquisitiveness, Informativeness, Questions, and Statements -/

namespace InfoModel

section Concepts

variable {P : Type u} {W : Type w}

/-- The *proposition* expressed by `α` in `M`: the set of states `s ⊆ M.worlds` supporting `α`. -/
def proposition (M : InfoModel P W) (α : IntFormula P) : Set (Set W) :=
  {s : Set W | s ⊆ M.worlds ∧ M.Supports s α}

lemma proposition_def (M : InfoModel P W) (α : IntFormula P) :
    M.proposition α = {s : Set W | s ⊆ M.worlds ∧ M.Supports s α} := rfl

@[simp, grind =]
lemma mem_proposition_iff {M : InfoModel P W} {α : IntFormula P} {s : Set W} :
    s ∈ M.proposition α ↔ s ⊆ M.worlds ∧ M.Supports s α := Iff.rfl

/-- An *alternative* for `α` in `M` is an inclusion-maximal state in `M.proposition α`. -/
def IsAlternative (M : InfoModel P W) (α : IntFormula P) (s : Set W) : Prop :=
  Maximal (fun t : Set W ↦ t ⊆ M.worlds ∧ M.Supports t α) s

lemma isAlternative_def (M : InfoModel P W) (α : IntFormula P) (s : Set W) :
    M.IsAlternative α s = Maximal (fun t : Set W ↦ t ⊆ M.worlds ∧ M.Supports t α) s := rfl

@[simp, grind =]
lemma isAlternative_iff {M : InfoModel P W} {α : IntFormula P} {s : Set W} :
    M.IsAlternative α s ↔ (s ⊆ M.worlds ∧ M.Supports s α) ∧
      ∀ t, t ⊆ M.worlds → M.Supports t α → s ⊆ t → t ⊆ s := by
  simp [isAlternative_def, Maximal]

/-- Every state `s ⊆ M.worlds` supporting `α` is contained in an alternative for `α` in `M`
(even when `M.worlds` is infinite, because `α.dnfResolutions` is finite). -/
theorem exists_isAlternative_superset (M : InfoModel P W) (α : IntFormula P) {s : Set W}
    (hs : s ⊆ M.worlds) (hsup : M.Supports s α) :
    ∃ t : Set W, s ⊆ t ∧ M.IsAlternative α t := by
  classical
  let truthSet : IntFormula P → Set W := fun ρ ↦ {w ∈ M.worlds | M.Supports {w} ρ}
  let cand : Finset (Set W) :=
    (α.dnfResolutions.map truthSet).toFinset ∪ {∅}
  have hcand_sup : ∀ t ∈ cand, t ⊆ M.worlds ∧ M.Supports t α := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_singleton] at ht
    rcases ht with ht | rfl
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      have hsub : truthSet ρ ⊆ M.worlds := fun _ hw ↦ hw.1
      refine ⟨hsub, ?_⟩
      rw [supports_iff_teamModels hsub, IntFormula.teamModels_iff_exists_mem_dnfResolutions]
      refine ⟨ρ, hρ,
        ((IntFormula.isStandard_of_mem_dnfResolutions hρ).teamModels_iff_forall_eval _).mpr ?_⟩
      rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      rw [← supports_singleton_iff_eval M w ρ]
      exact hw.2
    · exact ⟨Set.empty_subset _, Supports.empty M α⟩
  have hmem_s : ∃ t ∈ cand, s ⊆ t := by
    rw [supports_iff_teamModels hs, IntFormula.teamModels_iff_exists_mem_dnfResolutions] at hsup
    obtain ⟨ρ, hρ, hρt⟩ := hsup
    refine ⟨truthSet ρ,
      Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hρ)), ?_⟩
    intro w hws
    refine ⟨hs hws, (supports_singleton_iff_eval M w ρ).mpr ?_⟩
    exact ((IntFormula.isStandard_of_mem_dnfResolutions hρ).teamModels_iff_forall_eval _).mp
      hρt (M.toAssignment w) (Set.mem_image_of_mem M.toAssignment ⟨hws, hs hws⟩)
  let above : Finset (Set W) := cand.filter fun t ↦ s ⊆ t
  have habove : above.Nonempty :=
    let ⟨t, htc, hst⟩ := hmem_s
    ⟨t, Finset.mem_filter.mpr ⟨htc, hst⟩⟩
  obtain ⟨t, ht_above, ht_max⟩ := above.exists_maximal habove
  have htc : t ∈ cand := (Finset.mem_filter.mp ht_above).1
  have hst : s ⊆ t := (Finset.mem_filter.mp ht_above).2
  refine ⟨t, hst, isAlternative_iff.mpr ⟨hcand_sup t htc, fun u huw hu_sup htu ↦ ?_⟩⟩
  have hus : s ⊆ u := hst.trans htu
  rw [supports_iff_teamModels huw, IntFormula.teamModels_iff_exists_mem_dnfResolutions] at hu_sup
  obtain ⟨ρ, hρ, hρu⟩ := hu_sup
  have hu_sub : u ⊆ truthSet ρ := fun w hwu ↦ ⟨huw hwu, (supports_singleton_iff_eval M w ρ).mpr <|
    ((IntFormula.isStandard_of_mem_dnfResolutions hρ).teamModels_iff_forall_eval _).mp
      hρu (M.toAssignment w) (Set.mem_image_of_mem M.toAssignment ⟨hwu, huw hwu⟩)⟩
  have htr_above : truthSet ρ ∈ above :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hρ)), hus.trans hu_sub⟩
  exact hu_sub.trans (ht_max htr_above (htu.trans hu_sub))

/-- `α` is *inquisitive* in `M` if `M.proposition α` contains at least two distinct alternatives. -/
def IsInquisitive (M : InfoModel P W) (α : IntFormula P) : Prop :=
  ∃ s₁ s₂ : Set W, s₁ ≠ s₂ ∧ M.IsAlternative α s₁ ∧ M.IsAlternative α s₂

lemma isInquisitive_def (M : InfoModel P W) (α : IntFormula P) :
    M.IsInquisitive α =
      ∃ s₁ s₂ : Set W, s₁ ≠ s₂ ∧ M.IsAlternative α s₁ ∧ M.IsAlternative α s₂ := rfl

@[simp, grind =]
lemma isInquisitive_iff {M : InfoModel P W} {α : IntFormula P} :
    M.IsInquisitive α ↔
      ∃ s₁ s₂ : Set W, s₁ ≠ s₂ ∧ M.IsAlternative α s₁ ∧ M.IsAlternative α s₂ := Iff.rfl

/-- `α` is *informative* in `M` if some world in `M.worlds` is not included in any alternative for
`α` in `M`. -/
def IsInformative (M : InfoModel P W) (α : IntFormula P) : Prop :=
  ∃ w ∈ M.worlds, ∀ s : Set W, M.IsAlternative α s → w ∉ s

lemma isInformative_def (M : InfoModel P W) (α : IntFormula P) :
    M.IsInformative α = ∃ w ∈ M.worlds, ∀ s : Set W, M.IsAlternative α s → w ∉ s := rfl

@[simp, grind =]
lemma isInformative_iff {M : InfoModel P W} {α : IntFormula P} :
    M.IsInformative α ↔ ∃ w ∈ M.worlds, ∀ s : Set W, M.IsAlternative α s → w ∉ s := Iff.rfl

/-- `α` is a *question* in `M` iff it is not informative in `M`. -/
def IsQuestion (M : InfoModel P W) (α : IntFormula P) : Prop :=
  ¬ M.IsInformative α

lemma isQuestion_def (M : InfoModel P W) (α : IntFormula P) :
    M.IsQuestion α = ¬ M.IsInformative α := rfl

@[simp, grind =]
lemma isQuestion_iff {M : InfoModel P W} {α : IntFormula P} :
    M.IsQuestion α ↔ ¬ M.IsInformative α := Iff.rfl

/-- `α` is a *statement* in `M` iff it is not inquisitive in `M`. -/
def IsStatement (M : InfoModel P W) (α : IntFormula P) : Prop :=
  ¬ M.IsInquisitive α

lemma isStatement_def (M : InfoModel P W) (α : IntFormula P) :
    M.IsStatement α = ¬ M.IsInquisitive α := rfl

@[simp, grind =]
lemma isStatement_iff {M : InfoModel P W} {α : IntFormula P} :
    M.IsStatement α ↔ ¬ M.IsInquisitive α := Iff.rfl

end Concepts

end InfoModel

end Papers.arxiv_2203_12253
