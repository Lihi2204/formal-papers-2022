module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2204_11376.Correspondence

import Mathlib.Data.Set.Image

/-!
# G-Invariance, G-Bisimulation, and Repair Correspondence

Formalization of Section 5.3 of Paul Attie and William Cocke, *Model Repair via Symmetry*
(`arXiv:2204.11376`): `G`-invariant CTL formulae, Lemma `lem:eval_pre`, `G`-bisimulation
(Definition `def:qbisim`, bridged to `Cslib.LTS.IsBisimulation`), Lemmas `lem:qbisim`,
`lem:qbisimCTL`, `lem:qequivCTL`, Definition of Repair (L1100), and Theorem `thm:repair`
(Repair Correspondence).

## Main definitions

- `Papers.arxiv_2204_11376.IsGInvariant`: A CTL formula `f` is `G`-invariant over `M` if all
  of its maximal propositional subformulae are invariant under every `g ∈ G`.
- `Papers.arxiv_2204_11376.IsGBisimulationBetween` and
  `Papers.arxiv_2204_11376.IsGBisimulation`: `G`-bisimulation relations (Definition
  `def:qbisim`), equivalent to orbit-matching plus `Cslib.LTS.IsBisimulation`.
- `Papers.arxiv_2204_11376.IsRepair`: A nonempty substructure `M' ≤ M` satisfying `M' ⊨ f`.

## Main results

- `Papers.arxiv_2204_11376.canonicalRel_isGBisimulation`: Lemma `lem:qbisim`.
- `Papers.arxiv_2204_11376.qbisim_ctl_iff`: Lemma `lem:qbisimCTL`.
- `Papers.arxiv_2204_11376.quotient_satisfies_iff` and
  `Papers.arxiv_2204_11376.quotient_models_iff`: Lemma `lem:qequivCTL`.
- `Papers.arxiv_2204_11376.quotient_satisfies_repMap_indep` and
  `Papers.arxiv_2204_11376.quotient_models_repMap_indep`: Lemma `lem:eval_pre`.
- `Papers.arxiv_2204_11376.repair_correspondence_satisfies`,
  `Papers.arxiv_2204_11376.repair_correspondence_models`,
  `Papers.arxiv_2204_11376.isRepair_quotient_iff`, and
  `Papers.arxiv_2204_11376.isRepair_lift_iff`: Theorem `thm:repair` (Repair Correspondence).
-/

public section

namespace Papers.arxiv_2204_11376

universe u v

variable {U : Type u} {AP : Type v}

/-! ### `G`-Invariant CTL Formulae (Section 5.3, L959–961) -/

/-- A CTL formula `f` is `G`-invariant over `M` iff for every maximal propositional subformula
`P` of `f`, every state `s ∈ M.states`, and every `g ∈ G`, we have `M, s ⊨ P ↔ M, g s ⊨ P`
(Definition, Section 5.3, L959–961). -/
def IsGInvariant (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (f : CTLFormula AP) : Prop :=
  ∀ P ∈ f.maxPropSubformulae, ∀ s ∈ M.states, ∀ g ∈ G,
    M.Satisfies s P ↔ M.Satisfies (g s) P

theorem isGInvariant_iff {M : KripkeStructure U AP} {G : Subgroup (StateMapping M)}
    {f : CTLFormula AP} :
    IsGInvariant M G f ↔
      ∀ P ∈ f.maxPropSubformulae, ∀ s ∈ M.states, ∀ g ∈ G,
        M.Satisfies s P ↔ M.Satisfies (g s) P :=
  Iff.rfl

namespace IsGInvariant

variable {M : KripkeStructure U AP} {G : Subgroup (StateMapping M)}

theorem of_propositional {f : CTLFormula AP} (hf : IsGInvariant M G f)
    (hp : f.IsPropositional) {s : U} (hs : s ∈ M.states) {g : StateMapping M} (hg : g ∈ G) :
    M.Satisfies s f ↔ M.Satisfies (g s) f :=
  hf f (CTLFormula.mem_maxPropSubformulae_self hp) s hs g hg

theorem neg_elim {φ : CTLFormula AP} (hf : IsGInvariant M G (.neg φ))
    (hnp : ¬ (CTLFormula.neg φ).IsPropositional) : IsGInvariant M G φ := by
  intro P hP
  exact hf P (by rwa [CTLFormula.maxPropSubformulae_neg_of_not_isPropositional hnp])

theorem and_left {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.and φ ψ))
    (hnp : ¬ (CTLFormula.and φ ψ).IsPropositional) : IsGInvariant M G φ := by
  intro P hP
  refine hf P ?_
  rw [CTLFormula.maxPropSubformulae_and_of_not_isPropositional hnp]
  exact List.mem_append_left _ hP

theorem and_right {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.and φ ψ))
    (hnp : ¬ (CTLFormula.and φ ψ).IsPropositional) : IsGInvariant M G ψ := by
  intro P hP
  refine hf P ?_
  rw [CTLFormula.maxPropSubformulae_and_of_not_isPropositional hnp]
  exact List.mem_append_right _ hP

theorem or_left {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.or φ ψ))
    (hnp : ¬ (CTLFormula.or φ ψ).IsPropositional) : IsGInvariant M G φ := by
  intro P hP
  refine hf P ?_
  rw [CTLFormula.maxPropSubformulae_or_of_not_isPropositional hnp]
  exact List.mem_append_left _ hP

theorem or_right {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.or φ ψ))
    (hnp : ¬ (CTLFormula.or φ ψ).IsPropositional) : IsGInvariant M G ψ := by
  intro P hP
  refine hf P ?_
  rw [CTLFormula.maxPropSubformulae_or_of_not_isPropositional hnp]
  exact List.mem_append_right _ hP

theorem AX_elim {φ : CTLFormula AP} (hf : IsGInvariant M G (.AX φ)) : IsGInvariant M G φ :=
  fun P hP ↦ hf P (by simpa using hP)

theorem EX_elim {φ : CTLFormula AP} (hf : IsGInvariant M G (.EX φ)) : IsGInvariant M G φ :=
  fun P hP ↦ hf P (by simpa using hP)

theorem AR_left {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.AR φ ψ)) : IsGInvariant M G φ :=
  fun P hP ↦ hf P (by rw [CTLFormula.maxPropSubformulae_AR]; exact List.mem_append_left _ hP)

theorem AR_right {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.AR φ ψ)) : IsGInvariant M G ψ :=
  fun P hP ↦ hf P (by rw [CTLFormula.maxPropSubformulae_AR]; exact List.mem_append_right _ hP)

theorem ER_left {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.ER φ ψ)) : IsGInvariant M G φ :=
  fun P hP ↦ hf P (by rw [CTLFormula.maxPropSubformulae_ER]; exact List.mem_append_left _ hP)

theorem ER_right {φ ψ : CTLFormula AP} (hf : IsGInvariant M G (.ER φ ψ)) : IsGInvariant M G ψ :=
  fun P hP ↦ hf P (by rw [CTLFormula.maxPropSubformulae_ER]; exact List.mem_append_right _ hP)

end IsGInvariant

/-! ### `G`-Bisimulation and Connection to `Cslib.LTS.IsBisimulation` -/

/-- A `G`-bisimulation between two Kripke structures `M₁` and `M₂` sharing ambient symmetry
group `G` on `M` (generalizing Definition `def:qbisim` to support both quotient structures
and extracted concurrent-program models in Section 6). -/
structure IsGBisimulationBetween (M M₁ M₂ : KripkeStructure U AP)
    (G : Subgroup (StateMapping M)) (R : U → U → Prop) : Prop where
  /-- Related states lie in `M₁.states × M₂.states`. -/
  dom : ∀ ⦃s t⦄, R s t → s ∈ M₁.states ∧ t ∈ M₂.states
  /-- Clause 1 (`qbisim:state`): related states lie in the same `G`-orbit. -/
  state_orbit : ∀ ⦃s t⦄, R s t → ∃ g ∈ G, t = g s
  /-- Clause 2 (`qbisim:transferM`): forward transition simulation. -/
  transfer_left : ∀ ⦃s t s'⦄, R s t → M₁.rel s s' → ∃ t', M₂.rel t t' ∧ R s' t'
  /-- Clause 3 (`qbisim:transferMq`): backward transition simulation. -/
  transfer_right : ∀ ⦃s t t'⦄, R s t → M₂.rel t t' → ∃ s', M₁.rel s s' ∧ R s' t'

/-- Definition `def:qbisim` (Section 5.3, L984–1002): `G`-bisimulation between `M` and its
quotient `M / (G, ϑ_G)`. -/
def IsGBisimulation (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (ϑ : RepMap M G) (R : U → U → Prop) : Prop :=
  IsGBisimulationBetween M M (M.quotient G ϑ) G R

namespace IsGBisimulationBetween

variable {M M₁ M₂ : KripkeStructure U AP} {G : Subgroup (StateMapping M)} {R : U → U → Prop}

/-- Symmetry of `G`-bisimulation: flipping `R` yields a `G`-bisimulation from `M₂` to `M₁`. -/
theorem symm (hR : IsGBisimulationBetween M M₁ M₂ G R) :
    IsGBisimulationBetween M M₂ M₁ G (fun t s ↦ R s t) where
  dom _ _ h := ⟨(hR.dom h).2, (hR.dom h).1⟩
  state_orbit _ _ h := by
    obtain ⟨g, hg, hEq⟩ := hR.state_orbit h
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    rw [hEq, StateMapping.inv_apply_apply]
  transfer_left _ _ _ h hr := hR.transfer_right h hr
  transfer_right _ _ _ h hr := hR.transfer_left h hr

/-- Every `G`-bisimulation induces a `Cslib.LTS.IsBisimulation` between `M₁.toLTS` and
`M₂.toLTS`. -/
theorem isBisimulation (hR : IsGBisimulationBetween M M₁ M₂ G R) :
    Cslib.LTS.IsBisimulation M₁.toLTS M₂.toLTS R := by
  intro s t hst _
  exact ⟨fun s' hr ↦ hR.transfer_left hst hr, fun t' hr ↦ hR.transfer_right hst hr⟩

/-- Exact equivalence between `IsGBisimulationBetween` and domain/orbit matching plus
`Cslib.LTS.IsBisimulation`. -/
theorem iff_cslib :
    IsGBisimulationBetween M M₁ M₂ G R ↔
      (∀ ⦃s t⦄, R s t → s ∈ M₁.states ∧ t ∈ M₂.states) ∧
      (∀ ⦃s t⦄, R s t → ∃ g ∈ G, t = g s) ∧
      Cslib.LTS.IsBisimulation M₁.toLTS M₂.toLTS R := by
  constructor
  · intro hR
    exact ⟨hR.dom, hR.state_orbit, hR.isBisimulation⟩
  · rintro ⟨hdom, horb, hbisim⟩
    exact
      { dom := hdom
        state_orbit := horb
        transfer_left := fun _ _ _ hst hr ↦ (hbisim hst ()).1 _ hr
        transfer_right := fun _ _ _ hst hr ↦ (hbisim hst ()).2 _ hr }

/-- Forward fullpath lifting along a `G`-bisimulation. -/
theorem lift_fullpath_left (hR : IsGBisimulationBetween M M₁ M₂ G R)
    {s t : U} (hst : R s t) {π₁ : ℕ → U} (hπ₁ : M₁.IsFullpath π₁) (hstart : π₁ 0 = s) :
    ∃ π₂ : ℕ → U, M₂.IsFullpath π₂ ∧ π₂ 0 = t ∧ ∀ i : ℕ, R (π₁ i) (π₂ i) := by
  classical
  let stepAux : ∀ n : ℕ, { y : U // R (π₁ n) y } :=
    Nat.rec ⟨t, hstart.symm ▸ hst⟩ fun n prev ↦
      let ex := hR.transfer_left prev.2 (hπ₁.step n)
      ⟨ex.choose, ex.choose_spec.2⟩
  refine ⟨fun n ↦ (stepAux n).1, ?_, rfl, fun n ↦ (stepAux n).2⟩
  rw [KripkeStructure.isFullpath_iff]
  intro n
  dsimp only [stepAux]
  exact (hR.transfer_left (stepAux n).2 (hπ₁.step n)).choose_spec.1

/-- Backward fullpath lifting along a `G`-bisimulation. -/
theorem lift_fullpath_right (hR : IsGBisimulationBetween M M₁ M₂ G R)
    {s t : U} (hst : R s t) {π₂ : ℕ → U} (hπ₂ : M₂.IsFullpath π₂) (hstart : π₂ 0 = t) :
    ∃ π₁ : ℕ → U, M₁.IsFullpath π₁ ∧ π₁ 0 = s ∧ ∀ i : ℕ, R (π₁ i) (π₂ i) := by
  obtain ⟨π₁, hπ₁, h0, hrel⟩ := hR.symm.lift_fullpath_left hst hπ₂ hstart
  exact ⟨π₁, hπ₁, h0, hrel⟩

/-- Master CTL preservation theorem for `G`-bisimulations: whenever `M₁` and `M₂` inherit
atomic labels from `M`, any `G`-bisimulation preserves all `G`-invariant CTL formulae. -/
theorem satisfies_iff (hR : IsGBisimulationBetween M M₁ M₂ G R)
    (hS₁ : M₁.states ⊆ M.states) (hL₁ : ∀ s ∈ M₁.states, M₁.label s = M.label s)
    (hL₂ : ∀ t ∈ M₂.states, M₂.label t = M.label t)
    {f : CTLFormula AP} (hf : IsGInvariant M G f) :
    ∀ ⦃s t : U⦄, R s t → (M₁.Satisfies s f ↔ M₂.Satisfies t f) := by
  induction f with
  | tt =>
      intro _ _ _; simp
  | ff =>
      intro _ _ _; simp
  | atom p =>
      intro s t hst
      obtain ⟨hs₁, ht₂⟩ := hR.dom hst
      obtain ⟨g, hg, rfl⟩ := hR.state_orbit hst
      have hp := CTLFormula.isPropositional_atom p
      have h1 : M₁.Satisfies s (.atom p) ↔ M.Satisfies s (.atom p) :=
        KripkeStructure.satisfies_propositional_of_label_eq (hL₁ s hs₁) hp
      have h2 : M.Satisfies s (.atom p) ↔ M.Satisfies (g s) (.atom p) :=
        hf.of_propositional hp (hS₁ hs₁) hg
      have h3 : M.Satisfies (g s) (.atom p) ↔ M₂.Satisfies (g s) (.atom p) :=
        KripkeStructure.satisfies_propositional_of_label_eq (hL₂ (g s) ht₂).symm hp
      exact h1.trans (h2.trans h3)
  | neg φ ih =>
      intro s t hst
      by_cases hp : (CTLFormula.neg φ).IsPropositional
      · obtain ⟨hs₁, ht₂⟩ := hR.dom hst
        obtain ⟨g, hg, rfl⟩ := hR.state_orbit hst
        exact (KripkeStructure.satisfies_propositional_of_label_eq (hL₁ s hs₁) hp).trans
          ((hf.of_propositional hp (hS₁ hs₁) hg).trans
            (KripkeStructure.satisfies_propositional_of_label_eq (hL₂ (g s) ht₂).symm hp))
      · rw [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_neg_iff]
        exact not_congr (ih (hf.neg_elim hp) hst)
  | and φ ψ ih₁ ih₂ =>
      intro s t hst
      by_cases hp : (CTLFormula.and φ ψ).IsPropositional
      · obtain ⟨hs₁, ht₂⟩ := hR.dom hst
        obtain ⟨g, hg, rfl⟩ := hR.state_orbit hst
        exact (KripkeStructure.satisfies_propositional_of_label_eq (hL₁ s hs₁) hp).trans
          ((hf.of_propositional hp (hS₁ hs₁) hg).trans
            (KripkeStructure.satisfies_propositional_of_label_eq (hL₂ (g s) ht₂).symm hp))
      · rw [KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_and_iff]
        exact and_congr (ih₁ (hf.and_left hp) hst) (ih₂ (hf.and_right hp) hst)
  | or φ ψ ih₁ ih₂ =>
      intro s t hst
      by_cases hp : (CTLFormula.or φ ψ).IsPropositional
      · obtain ⟨hs₁, ht₂⟩ := hR.dom hst
        obtain ⟨g, hg, rfl⟩ := hR.state_orbit hst
        exact (KripkeStructure.satisfies_propositional_of_label_eq (hL₁ s hs₁) hp).trans
          ((hf.of_propositional hp (hS₁ hs₁) hg).trans
            (KripkeStructure.satisfies_propositional_of_label_eq (hL₂ (g s) ht₂).symm hp))
      · rw [KripkeStructure.satisfies_or_iff, KripkeStructure.satisfies_or_iff]
        exact or_congr (ih₁ (hf.or_left hp) hst) (ih₂ (hf.or_right hp) hst)
  | AX φ ih =>
      intro s t hst
      have hφ := hf.AX_elim
      rw [KripkeStructure.satisfies_AX_iff, KripkeStructure.satisfies_AX_iff]
      constructor
      · intro h t' ht'
        obtain ⟨s', hs', hrel'⟩ := hR.transfer_right hst ht'
        exact (ih hφ hrel').1 (h s' hs')
      · intro h s' hs'
        obtain ⟨t', ht', hrel'⟩ := hR.transfer_left hst hs'
        exact (ih hφ hrel').2 (h t' ht')
  | EX φ ih =>
      intro s t hst
      have hφ := hf.EX_elim
      rw [KripkeStructure.satisfies_EX_iff, KripkeStructure.satisfies_EX_iff]
      constructor
      · rintro ⟨s', hs', hsat⟩
        obtain ⟨t', ht', hrel'⟩ := hR.transfer_left hst hs'
        exact ⟨t', ht', (ih hφ hrel').1 hsat⟩
      · rintro ⟨t', ht', hsat⟩
        obtain ⟨s', hs', hrel'⟩ := hR.transfer_right hst ht'
        exact ⟨s', hs', (ih hφ hrel').2 hsat⟩
  | AR φ ψ ih₁ ih₂ =>
      intro s t hst
      have hφ := hf.AR_left
      have hψ := hf.AR_right
      rw [KripkeStructure.satisfies_AR_iff, KripkeStructure.satisfies_AR_iff]
      constructor
      · intro h π₂ hπ₂ h0 k hprev
        obtain ⟨π₁, hπ₁, hπ₁0, hrel⟩ := hR.lift_fullpath_right hst hπ₂ h0
        have hprev₁ : ∀ j < k, ¬ M₁.Satisfies (π₁ j) φ := fun j hj hsat ↦
          hprev j hj ((ih₁ hφ (hrel j)).1 hsat)
        exact (ih₂ hψ (hrel k)).1 (h π₁ hπ₁ hπ₁0 k hprev₁)
      · intro h π₁ hπ₁ h0 k hprev
        obtain ⟨π₂, hπ₂, hπ₂0, hrel⟩ := hR.lift_fullpath_left hst hπ₁ h0
        have hprev₂ : ∀ j < k, ¬ M₂.Satisfies (π₂ j) φ := fun j hj hsat ↦
          hprev j hj ((ih₁ hφ (hrel j)).2 hsat)
        exact (ih₂ hψ (hrel k)).2 (h π₂ hπ₂ hπ₂0 k hprev₂)
  | ER φ ψ ih₁ ih₂ =>
      intro s t hst
      have hφ := hf.ER_left
      have hψ := hf.ER_right
      rw [KripkeStructure.satisfies_ER_iff, KripkeStructure.satisfies_ER_iff]
      constructor
      · rintro ⟨π₁, hπ₁, h0, hrel_sat⟩
        obtain ⟨π₂, hπ₂, hπ₂0, hrel⟩ := hR.lift_fullpath_left hst hπ₁ h0
        refine ⟨π₂, hπ₂, hπ₂0, fun k hprev ↦ ?_⟩
        have hprev₁ : ∀ j < k, ¬ M₁.Satisfies (π₁ j) φ := fun j hj hsat ↦
          hprev j hj ((ih₁ hφ (hrel j)).1 hsat)
        exact (ih₂ hψ (hrel k)).1 (hrel_sat k hprev₁)
      · rintro ⟨π₂, hπ₂, h0, hrel_sat⟩
        obtain ⟨π₁, hπ₁, hπ₁0, hrel⟩ := hR.lift_fullpath_right hst hπ₂ h0
        refine ⟨π₁, hπ₁, hπ₁0, fun k hprev ↦ ?_⟩
        have hprev₂ : ∀ j < k, ¬ M₂.Satisfies (π₂ j) φ := fun j hj hsat ↦
          hprev j hj ((ih₁ hφ (hrel j)).2 hsat)
        exact (ih₂ hψ (hrel k)).2 (hrel_sat k hprev₂)

end IsGBisimulationBetween

/-! ### Canonical Quotient Relation and Lemmas `lem:qbisim`–`lem:eval_pre` -/

section QuotientSemantics

variable {M : KripkeStructure U AP} {G : Subgroup (StateMapping M)} {ϑ : RepMap M G}

/-- Clause 1 consequence (L991): in any `G`-bisimulation between `M` and `M / (G, ϑ_G)`,
`R s t` forces `t = ϑ s`. -/
theorem IsGBisimulation.snd_eq_repMap {R : U → U → Prop} (hR : IsGBisimulation M G ϑ R)
    {s t : U} (hst : R s t) : t = ϑ s := by
  obtain ⟨hs, ht⟩ := hR.dom hst
  obtain ⟨g, hg, rfl⟩ := hR.state_orbit hst
  have hfix : ϑ (g s) = g s := ((M.mem_quotient_states_iff G ϑ (g s)).1 ht).2
  rw [← hfix, ϑ.map_smul hg hs]

/-- The canonical relation `s ∼ t ↔ s ∈ M.states ∧ t = ϑ_G s` between `M` and `M / (G, ϑ_G)`
(Lemma `lem:qbisim`, L1013). -/
def canonicalRel (M : KripkeStructure U AP) {G : Subgroup (StateMapping M)} (ϑ : RepMap M G)
    (s t : U) : Prop :=
  s ∈ M.states ∧ t = ϑ s

/-- **Lemma `lem:qbisim`** (Section 5.3, L1010–1027): the canonical relation `s ∼ ϑ_G s` is a
`G`-bisimulation between `M` and `M / (G, ϑ_G)`. -/
theorem canonicalRel_isGBisimulation (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (ϑ : RepMap M G) : IsGBisimulation M G ϑ (canonicalRel M ϑ) where
  dom _ _ h := ⟨h.1, by rw [KripkeStructure.quotient_states]; exact ⟨_, h.1, h.2.symm⟩⟩
  state_orbit _ _ h := by
    obtain ⟨g, hg, hgs⟩ := ϑ.exists_smul_eq h.1
    exact ⟨g, hg, h.2.trans hgs.symm⟩
  transfer_left s _ s' h hrel := by
    refine ⟨ϑ s', ?_, M.rel_right hrel, rfl⟩
    rw [KripkeStructure.quotient_rel_iff]
    exact ⟨s, s', hrel, h.2.symm, rfl⟩
  transfer_right _ _ t' h hrel := by
    obtain ⟨s', hs', ht'⟩ := M.quotient_rel_lift G ϑ h.1 (h.2 ▸ hrel)
    exact ⟨s', hs', M.rel_right hs', ht'.symm⟩

/-- **Lemma `lem:qbisimCTL`** (Section 5.3, L1046–1070): if `R` is a `G`-bisimulation between
`M` and `M / (G, ϑ_G)`, `R s t`, and `f` is a `G`-invariant CTL formula over `M`, then
`M, s ⊨ f ↔ M / (G, ϑ_G), t ⊨ f`. -/
theorem qbisim_ctl_iff {R : U → U → Prop} (hR : IsGBisimulation M G ϑ R)
    {s t : U} (hst : R s t) {f : CTLFormula AP} (hf : IsGInvariant M G f) :
    M.Satisfies s f ↔ (M.quotient G ϑ).Satisfies t f :=
  hR.satisfies_iff Set.Subset.rfl (fun _ _ ↦ rfl)
    (fun _ hq ↦ M.quotient_label_of_mem G ϑ hq) hf hst

/-- **Lemma `lem:qequivCTL`** (Section 5.3, L1083–1097): for a `G`-invariant CTL formula `f` and
`s ∈ M.states`, `M, s ⊨ f ↔ M / (G, ϑ_G), ϑ_G s ⊨ f`. -/
theorem quotient_satisfies_iff {f : CTLFormula AP} (hf : IsGInvariant M G f)
    {s : U} (hs : s ∈ M.states) :
    M.Satisfies s f ↔ (M.quotient G ϑ).Satisfies (ϑ s) f :=
  qbisim_ctl_iff (canonicalRel_isGBisimulation M G ϑ) ⟨hs, rfl⟩ hf

/-- Initial-state consequence of Lemma `lem:qequivCTL`: `M ⊨ f ↔ M / (G, ϑ_G) ⊨ f`. -/
theorem quotient_models_iff {f : CTLFormula AP} (hf : IsGInvariant M G f) :
    M.Models f ↔ (M.quotient G ϑ).Models f := by
  rw [KripkeStructure.models_iff, KripkeStructure.models_iff]
  constructor
  · intro h q hq
    rw [KripkeStructure.quotient_init] at hq
    rcases hq with ⟨s₀, hs₀, rfl⟩
    exact (quotient_satisfies_iff (ϑ := ϑ) hf (M.init_subset hs₀)).1 (h s₀ hs₀)
  · intro h s₀ hs₀
    exact (quotient_satisfies_iff (ϑ := ϑ) hf (M.init_subset hs₀)).2
      (h (ϑ s₀) (by rw [KripkeStructure.quotient_init]; exact ⟨s₀, hs₀, rfl⟩))

/-- **Lemma `lem:eval_pre`** (Section 5.3, L963–978): if `f` is `G`-invariant over `M`, then
the valuation of `f` in `M / (G, ϑ_G)` does not depend on the choice of representative map. -/
theorem quotient_satisfies_repMap_indep (ϑ₁ ϑ₂ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f) {s : U} (hs : s ∈ M.states) :
    (M.quotient G ϑ₁).Satisfies (ϑ₁ s) f ↔ (M.quotient G ϑ₂).Satisfies (ϑ₂ s) f :=
  (quotient_satisfies_iff (ϑ := ϑ₁) hf hs).symm.trans (quotient_satisfies_iff (ϑ := ϑ₂) hf hs)

/-- Structure-level version of Lemma `lem:eval_pre`:
`M / (G, ϑ₁) ⊨ f ↔ M / (G, ϑ₂) ⊨ f`. -/
theorem quotient_models_repMap_indep (ϑ₁ ϑ₂ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f) :
    (M.quotient G ϑ₁).Models f ↔ (M.quotient G ϑ₂).Models f :=
  (quotient_models_iff (ϑ := ϑ₁) hf).symm.trans (quotient_models_iff (ϑ := ϑ₂) hf)

/-! ### Repairs and Theorem `thm:repair` (Repair Correspondence) -/

/-- Definition of Repair (Section 5.3, L1100–1102): a substructure `M'` of `M` is a repair of
`M` with respect to `f` iff `M'` is nonempty and `M' ⊨ f`. -/
def IsRepair (M : KripkeStructure U AP) (f : CTLFormula AP) (N : Substructure M) : Prop :=
  ∃ hN : N.states.Nonempty, (N.toKripkeStructure hN).Models f

theorem isRepair_iff {M : KripkeStructure U AP} {f : CTLFormula AP} {N : Substructure M} :
    IsRepair M f N ↔ ∃ hN : N.states.Nonempty, (N.toKripkeStructure hN).Models f :=
  Iff.rfl

/-- For any nonempty `G`-closed substructure `N` of `M`, the canonical relation `s ∼ ϑ_G s` is
a `G`-bisimulation between `N` and `N / (G, ϑ_G)`. -/
theorem quotient_substructure_isGBisimulation (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)
    (N : GClosedSubstructure M G) (hN : N.1.states.Nonempty) :
    IsGBisimulationBetween M (N.1.toKripkeStructure hN)
      ((quotientMap G ϑ N).toKripkeStructure
        ((quotientMap_states_nonempty_iff G ϑ N).2 hN))
      G (fun s t ↦ s ∈ N.1.states ∧ t = ϑ s) where
  dom _ _ h := by
    rw [Substructure.toKripkeStructure_states, Substructure.toKripkeStructure_states,
      quotientMap_states]
    exact ⟨h.1, ⟨_, h.1, h.2.symm⟩⟩
  state_orbit _ _ h := by
    obtain ⟨g, hg, hgs⟩ := ϑ.exists_smul_eq (N.1.states_subset h.1)
    exact ⟨g, hg, h.2.trans hgs.symm⟩
  transfer_left s _ s' h hrel := by
    rw [Substructure.toKripkeStructure_rel] at hrel
    refine ⟨ϑ s', ?_, N.1.rel_right hrel, rfl⟩
    rw [Substructure.toKripkeStructure_rel, quotientMap_rel_iff]
    exact ⟨s, s', hrel, h.2.symm, rfl⟩
  transfer_right s _ t' h hrel := by
    rw [Substructure.toKripkeStructure_rel, quotientMap_rel_iff] at hrel
    rcases hrel with ⟨u, v, huv, hu, hv⟩
    obtain ⟨g, hg, hgu⟩ :=
      (ϑ.eq_iff_same_orbit (N.1.states_subset (N.1.rel_left huv)) (N.1.states_subset h.1)).1
        (hu.trans h.2)
    refine ⟨g v, ?_, N.isGClosed.states_closed g hg (N.1.rel_right huv), ?_⟩
    · rw [Substructure.toKripkeStructure_rel, ← hgu]
      exact N.isGClosed.rel_closed g hg huv
    · rw [ϑ.map_smul hg (N.1.states_subset (N.1.rel_right huv)), hv]

/-- **Theorem `thm:repair` (Repair Correspondence, state-level)** (Section 5.3, L1107–1129):
for a `G`-invariant CTL formula `f`, a nonempty `G`-closed substructure `N` of `M`, and its
quotient `N̄ = N / (G, ϑ_G)`, we have `N, s ⊨ f ↔ N̄, ϑ_G s ⊨ f` for all `s ∈ N_S`. -/
theorem repair_correspondence_satisfies (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f)
    (N : GClosedSubstructure M G) (hN : N.1.states.Nonempty)
    {s : U} (hs : s ∈ N.1.states) :
    (N.1.toKripkeStructure hN).Satisfies s f ↔
      ((quotientMap G ϑ N).toKripkeStructure
        ((quotientMap_states_nonempty_iff G ϑ N).2 hN)).Satisfies (ϑ s) f := by
  have hbisim := quotient_substructure_isGBisimulation G ϑ N hN
  refine hbisim.satisfies_iff
    (by rw [Substructure.toKripkeStructure_states]; exact N.1.states_subset)
    (fun x hx ↦ N.1.toKripkeStructure_label_of_mem hN
      (by simpa [Substructure.toKripkeStructure_states] using hx))
    (fun q hq ↦ ?_) hf ⟨hs, rfl⟩
  have hq' : q ∈ (quotientMap G ϑ N).states := by
    simpa [Substructure.toKripkeStructure_states] using hq
  rw [(quotientMap G ϑ N).toKripkeStructure_label_of_mem _ hq',
    M.quotient_label_of_mem G ϑ ((quotientMap G ϑ N).states_subset hq')]

/-- **Theorem `thm:repair` (Repair Correspondence, model-level)**:
`N ⊨ f ↔ N / (G, ϑ_G) ⊨ f` for any nonempty `G`-closed substructure `N` of `M`. -/
theorem repair_correspondence_models (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f)
    (N : GClosedSubstructure M G) (hN : N.1.states.Nonempty) :
    (N.1.toKripkeStructure hN).Models f ↔
      ((quotientMap G ϑ N).toKripkeStructure
        ((quotientMap_states_nonempty_iff G ϑ N).2 hN)).Models f := by
  rw [KripkeStructure.models_iff, KripkeStructure.models_iff]
  constructor
  · intro h q hq
    have hq' : q ∈ ϑ '' N.1.init := by
      rw [← quotientMap_init G ϑ N, ← Substructure.toKripkeStructure_init]
      exact hq
    rcases hq' with ⟨s₀, hs₀, rfl⟩
    have hs₀_init : s₀ ∈ (N.1.toKripkeStructure hN).init := by
      simpa [Substructure.toKripkeStructure_init] using hs₀
    exact (repair_correspondence_satisfies G ϑ hf N hN
      ((Substructure.mem_init_iff N.1 s₀).1 hs₀).2).1 (h s₀ hs₀_init)
  · intro h s₀ hs₀
    have hs₀' : s₀ ∈ N.1.init := by simpa [Substructure.toKripkeStructure_init] using hs₀
    have hq₀ : ϑ s₀ ∈ ((quotientMap G ϑ N).toKripkeStructure
        ((quotientMap_states_nonempty_iff G ϑ N).2 hN)).init := by
      rw [Substructure.toKripkeStructure_init, quotientMap_init G ϑ N]
      exact ⟨s₀, hs₀', rfl⟩
    exact (repair_correspondence_satisfies G ϑ hf N hN
      ((Substructure.mem_init_iff N.1 s₀).1 hs₀').2).2 (h (ϑ s₀) hq₀)

/-- Repair correspondence between `G`-closed substructures of `M` and their quotients in
`M / (G, ϑ_G)`. -/
theorem isRepair_quotient_iff (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f) (N : GClosedSubstructure M G) :
    IsRepair M f N.1 ↔ IsRepair (M.quotient G ϑ) f (quotientMap G ϑ N) := by
  constructor
  · rintro ⟨hN, hmod⟩
    exact ⟨(quotientMap_states_nonempty_iff G ϑ N).2 hN,
      (repair_correspondence_models G ϑ hf N hN).1 hmod⟩
  · rintro ⟨hQ, hmod⟩
    have hN : N.1.states.Nonempty := (quotientMap_states_nonempty_iff G ϑ N).1 hQ
    exact ⟨hN, (repair_correspondence_models G ϑ hf N hN).2 hmod⟩

/-- Lifting repairs from `M / (G, ϑ_G)` to `G`-maximal repairs of `M` via the correspondence
theorem (commuting diagram `fig:com_diagram`, Section 5.3). -/
theorem isRepair_lift_iff (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)
    {f : CTLFormula AP} (hf : IsGInvariant M G f) (Q : Substructure (M.quotient G ϑ)) :
    IsRepair (M.quotient G ϑ) f Q ↔ IsRepair M f (liftSubstructure G ϑ Q).1 := by
  rw [isRepair_quotient_iff G ϑ hf (liftSubstructure G ϑ Q), quotientMap_liftSubstructure]

end QuotientSemantics

end Papers.arxiv_2204_11376
