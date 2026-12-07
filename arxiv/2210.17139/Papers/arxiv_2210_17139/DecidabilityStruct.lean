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

public import Papers.arxiv_2210_17139.DecidabilityQuasiOrder

/-!
# Bounded Structural Helpers and Non-Base Swapping

This module supplies the extension, boundedness, morphism-depth, and non-base label-swapping
infrastructure for Appendix Lemma 3 (`app-decid-proof.tex:77-92`) from Tim S. Lyon, *"Nested
Sequents for Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.depth_map_le_of_isSeqMorphism`: Morphisms never increase label depth.
* `Papers.arxiv_2210_17139.bounded_snoc_facts`, `Papers.arxiv_2210_17139.bounded_form_facts`:
  Extension and modal-depth extraction lemmas for bounded sequents.
* `Papers.arxiv_2210_17139.boundedDerivAt_swap_nonbase`: Exact size-preserving swap of two
  non-base labels on `BoundedDerivAt`.

## Source correspondence

* Structural support for Appendix Lemma 3 (`app-decid-proof.tex:77-92`) ->
  `depth_map_le_of_isSeqMorphism`, `boundedDerivAt_swap_nonbase`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Auxiliary Extension and Boundedness Lemmas -/

theorem base_mem_extRels_of_ext {L P α : Type*} {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) {r : RelAtom L α} (hr : r ∈ Λ₀.rels) : r ∈ E.rels := by
  have haux : ∀ steps : List (RelAtom L α), r ∈ extRels Λ₀ steps := by
    intro steps
    induction steps with
    | nil => exact hr
    | cons _ _ ih => exact Multiset.mem_cons_of_mem ih
  exact haux E.steps

theorem step_mem_extRels_of_ext {L P α : Type*} {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) {r : RelAtom L α} (hr : r ∈ E.steps) : r ∈ E.rels := by
  have haux : ∀ steps : List (RelAtom L α), r ∈ steps → r ∈ extRels Λ₀ steps := by
    intro steps h
    induction steps with
    | nil => cases h
    | cons _ _ ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (ih h')
  exact haux E.steps hr

theorem extLabels_mem_base_or_tgt {L P α : Type*} {Λ₀ : LabeledSequent L P α} :
    ∀ {steps : List (RelAtom L α)}, IsValidExtSteps Λ₀ steps →
      ∀ z ∈ extLabels Λ₀ steps, z ∈ Λ₀.labels ∨ ∃ r ∈ steps, r.tgt = z := by
  intro steps hv
  induction hv with
  | nil => intro z hz; exact Or.inl hz
  | @cons r₀ steps _ _ _ ihs =>
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact Or.inr ⟨r₀, List.mem_cons_self, rfl⟩
    · rcases ihs z hz' with h₀ | ⟨r', hr', ht⟩
      · exact Or.inl h₀
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', ht⟩

/-- Any morphism between bounded sequents relative to `Λ₀` never increases label depth along the
underlying $\mathcal{R}$-extensions: `E₂.depth (f z) ≤ E₁.depth z`. -/
theorem depth_map_le_of_isSeqMorphism {L P α : Type*} [DecidableEq L]
    {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α} {E₁ E₂ : RelExt Λ₀}
    (hrels₁ : E₁.rels = Λ₁.rels) (hrels₂ : E₂.rels = Λ₂.rels)
    {f : L → L} (hf : IsSeqMorphism Λ₀ Λ₁ Λ₂ f) :
    ∀ z ∈ E₁.labels, f z ∈ E₂.labels ∧ E₂.depth (f z) ≤ E₁.depth z := by
  have haux : ∀ (steps : List (RelAtom L α)) (hv : IsValidExtSteps Λ₀ steps),
      (∀ r ∈ steps, r ∈ E₁.rels) →
      (∀ z ∈ extLabels Λ₀ steps, extDepth Λ₀ steps z = E₁.depth z) →
      ∀ z ∈ extLabels Λ₀ steps, f z ∈ E₂.labels ∧ E₂.depth (f z) ≤ E₁.depth z := by
    intro steps hv
    induction hv with
    | nil =>
      intro _ _ z hz
      rw [hf.1 z hz]
      exact ⟨E₂.base_labels_subset hz, by rw [E₂.depth_eq_zero_of_mem_base hz]; exact Nat.zero_le _⟩
    | @cons r steps hv' hsrc htgt ih =>
      intro hsub hdep z hz
      have hsub' : ∀ r' ∈ steps, r' ∈ E₁.rels := fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')
      have hdep' : ∀ z' ∈ extLabels Λ₀ steps, extDepth Λ₀ steps z' = E₁.depth z' := by
        intro z' hz'
        have hne : z' ≠ r.tgt := fun h => htgt (h ▸ hz')
        simpa [hne] using hdep z' (Set.mem_insert_of_mem _ hz')
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · have hr₁ : r ∈ Λ₁.rels := hrels₁ ▸ hsub r List.mem_cons_self
        have hr₂ : r.mapLabel f ∈ E₂.rels := hrels₂.symm ▸ hf.2.2.2 r hr₁
        have ih_src := ih hsub' hdep' r.src hsrc
        have hdept₁ : E₁.depth r.tgt = E₁.depth r.src + 1 := by
          have h1 := hdep r.tgt (Set.mem_insert _ _)
          have h2 := hdep' r.src hsrc
          simp only [extDepth_cons, ↓reduceIte] at h1
          omega
        rcases E₂.edge_depth_dichotomy hr₂ with ⟨_, _, ht₀, _, hdt₀⟩ | ⟨_, _, _, htE, hdt⟩
        · simp only [relAtom_mapLabel_def] at ht₀ hdt₀
          exact ⟨E₂.base_labels_subset ht₀, by omega⟩
        · simp only [relAtom_mapLabel_def] at htE hdt
          exact ⟨htE, by omega⟩
      · exact ih hsub' hdep' z hz'
  exact haux E₁.steps E₁.valid (fun _ hr => step_mem_extRels_of_ext E₁ hr) (fun _ _ => rfl)

theorem isBoundedSeq_of_boundedDerivAt {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {n : ℕ} {Λ : LabeledSequent L P α}
    (hd : BoundedDerivAt 𝒜 Λ₀ n Λ) : IsBoundedSeq Λ₀ Λ := by
  cases hd <;> assumption

theorem isBoundedSeq_cons_ctx {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩) {u : L} {B : Formula P α}
    (hspec : ∀ E : RelExt Λ₀, E.rels = R →
      u ∈ E.labels ∧ B ∈ subformulaSetSeq Λ₀ ∧ B.modalDepth + E.depth u ≤ modalDepthSeq Λ₀) :
    IsBoundedSeq Λ₀ ⟨R, ⟨u, B⟩ ::ₘ Γ, v₀, A⟩ := by
  rcases hb with ⟨E, hrels, hdep, hlbl, hforms⟩
  rcases hspec E hrels with ⟨huE, hBsub, hBmd⟩
  refine ⟨E, hrels, hdep, ?_, ?_⟩
  · rintro z ((hr | ⟨lf, hlf, rfl⟩) | hc)
    · exact hlbl (Or.inl (Or.inl hr))
    · rcases Multiset.mem_cons.mp hlf with rfl | hlf'
      · exact huE
      · exact hlbl (Or.inl (Or.inr ⟨lf, hlf', rfl⟩))
    · exact hlbl (Or.inr hc)
  · intro lf hlf
    rcases Multiset.mem_cons.mp hlf with rfl | hlf'
    · exact hforms ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
    · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
      · exact ⟨hBsub, hBmd⟩
      · exact hforms lf (Multiset.mem_cons_of_mem hlf'')

theorem isBoundedSeq_erase_ctx {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    {lf₀ : LabeledFormula L P α} (hb : IsBoundedSeq Λ₀ ⟨R, lf₀ ::ₘ Γ, v₀, A⟩) :
    IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩ := by
  rcases hb with ⟨E, hrels, hdep, hlbl, hforms⟩
  refine ⟨E, hrels, hdep, ?_, ?_⟩
  · rintro z ((hr | ⟨lf, hlf, rfl⟩) | hc)
    · exact hlbl (Or.inl (Or.inl hr))
    · exact hlbl (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))
    · exact hlbl (Or.inr hc)
  · intro lf hlf
    rcases Multiset.mem_cons.mp hlf with rfl | hlf'
    · exact hforms ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
    · exact hforms lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf'))

theorem isBoundedSeq_replace_concl {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩) {u : L} {B : Formula P α}
    (hspec : ∀ E : RelExt Λ₀, E.rels = R →
      u ∈ E.labels ∧ B ∈ subformulaSetSeq Λ₀ ∧ B.modalDepth + E.depth u ≤ modalDepthSeq Λ₀) :
    IsBoundedSeq Λ₀ ⟨R, Γ, u, B⟩ := by
  rcases hb with ⟨E, hrels, hdep, hlbl, hforms⟩
  rcases hspec E hrels with ⟨huE, hBsub, hBmd⟩
  refine ⟨E, hrels, hdep, ?_, ?_⟩
  · rintro z ((hr | hctx) | hc)
    · exact hlbl (Or.inl (Or.inl hr))
    · exact hlbl (Or.inl (Or.inr hctx))
    · exact (Set.mem_singleton_iff.mp hc) ▸ huE
  · intro lf hlf
    rcases Multiset.mem_cons.mp hlf with rfl | hlf'
    · exact ⟨hBsub, hBmd⟩
    · exact hforms lf (Multiset.mem_cons_of_mem hlf')

theorem isBoundedSeq_snoc {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩) {w₁ u₁ : L} {x : ModalChar α}
    (hspec : ∀ E : RelExt Λ₀, E.rels = R →
      w₁ ∈ E.labels ∧ u₁ ∉ E.labels ∧ E.depth w₁ + 1 ≤ modalDepthSeq Λ₀) :
    IsBoundedSeq Λ₀ ⟨⟨w₁, x, u₁⟩ ::ₘ R, Γ, v₀, A⟩ := by
  rcases hb with ⟨E, hrels, hdep, hlbl, hforms⟩
  dsimp only at hrels
  rcases hspec E hrels with ⟨hwE, huE, hmd⟩
  let E' := E.snoc w₁ x u₁ hwE huE
  have hE'_rels : E'.rels = ⟨w₁, x, u₁⟩ ::ₘ R := by
    change ⟨w₁, x, u₁⟩ ::ₘ E.rels = ⟨w₁, x, u₁⟩ ::ₘ R; rw [hrels]
  refine ⟨E', hE'_rels, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = u₁
    · subst hz; rw [E.depth_snoc_self]; exact hmd
    · rw [E.depth_snoc_of_ne _ _ _ _ _ hz]; exact hdep z
  · rintro z ((hr | hctx) | hc)
    · rw [E'.labels_eq, hE'_rels]; exact Or.inr hr
    · exact Set.mem_insert_of_mem _ (hlbl (Or.inl (Or.inr hctx)))
    · exact Set.mem_insert_of_mem _ (hlbl (Or.inr hc))
  · intro lf hlf
    have hne : lf.label ≠ u₁ := by
      intro heq; apply huE; rw [← heq]
      rcases Multiset.mem_cons.mp hlf with rfl | hlf'
      · exact hlbl (Or.inr rfl)
      · exact hlbl (Or.inl (Or.inr ⟨lf, hlf', rfl⟩))
    rcases hforms lf hlf with ⟨hsub, hmd'⟩
    exact ⟨hsub, by rw [E.depth_snoc_of_ne _ _ _ _ _ hne]; exact hmd'⟩

theorem bounded_snoc_facts {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ w₁ u₁ : L} {x : ModalChar α}
    {A : Formula P α} {E E' : RelExt Λ₀}
    (hrels : E.rels = R) (hrels' : E'.rels = ⟨w₁, x, u₁⟩ ::ₘ R)
    (hdep' : ∀ z, E'.depth z ≤ modalDepthSeq Λ₀)
    (hfresh : u₁ ∉ (LabeledSequent.mk R Γ v₀ A).labels) :
    u₁ ∉ E.labels ∧ u₁ ∉ Λ₀.labels ∧ w₁ ∈ E.labels ∧ w₁ ≠ u₁ ∧
      E.depth w₁ + 1 ≤ modalDepthSeq Λ₀ := by
  have hr_mem : (⟨w₁, x, u₁⟩ : RelAtom L α) ∈ E'.rels :=
    hrels'.symm ▸ Multiset.mem_cons_self ⟨w₁, x, u₁⟩ R
  have hu₁_not_base : u₁ ∉ Λ₀.labels := by
    rcases E'.edge_depth_dichotomy hr_mem with ⟨hr₀, _, _, _, _⟩ | ⟨_, hnot₀, _, _, _⟩
    · have hr₁ : (⟨w₁, x, u₁⟩ : RelAtom L α) ∈ R := hrels ▸ base_mem_extRels_of_ext E hr₀
      exact False.elim (hfresh (Or.inl (Or.inl ⟨⟨w₁, x, u₁⟩, hr₁, Or.inr rfl⟩)))
    · exact hnot₀
  have hu₁_not_E : u₁ ∉ E.labels := by
    rw [E.labels_eq]
    rintro (h₀ | hr)
    · exact hu₁_not_base h₀
    · exact hfresh (Or.inl (Or.inl (hrels ▸ hr)))
  have hw₁_in_E : w₁ ∈ E.labels := by
    have hw₁_E' : w₁ ∈ E'.labels := by
      rw [E'.labels_eq, hrels']
      exact Or.inr ⟨⟨w₁, x, u₁⟩, Multiset.mem_cons_self _ _, Or.inl rfl⟩
    rcases extLabels_mem_base_or_tgt E'.valid w₁ hw₁_E' with h₀ | ⟨r', hr', ht⟩
    · exact E.base_labels_subset h₀
    · have hr'_in : r' ∈ (⟨w₁, x, u₁⟩ ::ₘ R) := hrels' ▸ step_mem_extRels_of_ext E' hr'
      rcases Multiset.mem_cons.mp hr'_in with rfl | hr'_R
      · rcases E'.edge_depth_dichotomy hr_mem with ⟨hr₀, _, _, _, _⟩ | ⟨_, _, _, _, hde⟩
        · exact E.base_labels_subset (Or.inl (Or.inl ⟨⟨w₁, x, u₁⟩, hr₀, Or.inl rfl⟩))
        · dsimp only at ht hde; rw [ht] at hde; omega
      · rw [E.labels_eq, hrels]; exact Or.inr ⟨r', hr'_R, Or.inr ht.symm⟩
  have hne : w₁ ≠ u₁ := fun h => hu₁_not_E (h ▸ hw₁_in_E)
  let E_snoc := E.snoc w₁ x u₁ hw₁_in_E hu₁_not_E
  have hrels_eq : E_snoc.rels = E'.rels := by
    change ⟨w₁, x, u₁⟩ ::ₘ E.rels = E'.rels; rw [hrels, hrels']
  have hdep_u := (E_snoc.depth_eq_of_rels_eq E' hrels_eq).2 u₁
  rw [E.depth_snoc_self] at hdep_u
  exact ⟨hu₁_not_E, hu₁_not_base, hw₁_in_E, hne, by have := hdep' u₁; omega⟩

theorem bounded_form_facts {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩) {lf : LabeledFormula L P α}
    (hlf : lf ∈ (⟨v₀, A⟩ ::ₘ Γ)) :
    ∀ E : RelExt Λ₀, E.rels = R →
      lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
      lf.form.modalDepth + E.depth lf.label ≤ modalDepthSeq Λ₀ := by
  intro E hE
  rcases hb with ⟨E₀, hrels₀, _, hlbl₀, hforms₀⟩
  rcases E₀.depth_eq_of_rels_eq E (hrels₀.trans hE.symm) with ⟨hl_eq, hd_eq⟩
  have hmem := hforms₀ lf hlf
  have hlbl : lf.label ∈ E₀.labels := by
    rcases Multiset.mem_cons.mp hlf with rfl | hΓ
    · exact hlbl₀ (Or.inr rfl)
    · exact hlbl₀ (Or.inl (Or.inr ⟨lf, hΓ, rfl⟩))
  exact ⟨hl_eq ▸ hlbl, hmem.1, hd_eq lf.label ▸ hmem.2⟩

theorem sufo_sub {L P α : Type*} {Λ₀ : LabeledSequent L P α} {B C : Formula P α}
    (hC : C ∈ subformulaSetSeq Λ₀) (hBC : B ∈ C.subformulaList) : B ∈ subformulaSetSeq Λ₀ := by
  rcases hC with h₁ | ⟨lf, hlf, h₂⟩
  · exact Or.inl (Formula.subformulaList_trans hBC h₁)
  · exact Or.inr ⟨lf, hlf, Formula.subformulaList_trans hBC h₂⟩

/-! ### Non-Base Label Swapping on Bounded Derivations -/

/-- Exact size-preserving swap of two non-base labels on `BoundedDerivAt`. -/
theorem boundedDerivAt_swap_nonbase {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {a b : L}
    (ha : a ∉ Λ₀.labels) (hb : b ∉ Λ₀.labels) :
    ∀ {n : ℕ} {Λ : LabeledSequent L P α},
      BoundedDerivAt 𝒜 Λ₀ n Λ →
      BoundedDerivAt 𝒜 Λ₀ n (Λ.mapLabel (Equiv.swap a b)) := by
  let σ : L ≃ L := Equiv.swap a b
  have hfix₀ : ∀ z ∈ Λ₀.labels, σ z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hz)) (fun h => hb (h ▸ hz))
  have hfix₀_symm : ∀ z ∈ Λ₀.labels, σ.symm z = z := fun z hz => by
    rw [Equiv.symm_apply_eq]; exact (hfix₀ z hz).symm
  have hmap_ext : ∀ (E : RelExt Λ₀), ∃ E' : RelExt Λ₀,
      E'.rels = E.rels.map (RelAtom.mapLabel σ) ∧
      (∀ z, z ∈ E'.labels ↔ σ.symm z ∈ E.labels) ∧
      (∀ z, E'.depth z = E.depth (σ.symm z)) := by
    rintro ⟨steps, hv⟩
    induction hv with
    | nil =>
      refine ⟨RelExt.base Λ₀, ?_, ?_, ?_⟩
      · simp only [RelExt.base_rels]
        symm
        calc
          Λ₀.rels.map (RelAtom.mapLabel σ) = Λ₀.rels.map id := by
            apply Multiset.map_congr rfl
            intro r hr
            have hs : r.src ∈ Λ₀.labels := Or.inl (Or.inl ⟨r, hr, Or.inl rfl⟩)
            have ht : r.tgt ∈ Λ₀.labels := Or.inl (Or.inl ⟨r, hr, Or.inr rfl⟩)
            cases r; simp [relAtom_mapLabel_def, hfix₀ _ hs, hfix₀ _ ht]
          _ = Λ₀.rels := Multiset.map_id Λ₀.rels
      · intro z; simp only [RelExt.base_labels]
        constructor
        · intro hz; rw [hfix₀_symm z hz]; exact hz
        · intro hz
          have h1 : σ (σ.symm z) = σ.symm z := hfix₀ (σ.symm z) hz
          rw [Equiv.apply_symm_apply] at h1
          exact h1 ▸ hz
      · intro z; rfl
    | @cons r steps hv' hsrc htgt ih =>
      rcases ih with ⟨E', hrels', hlbl', hdep'⟩
      have hsrc' : σ r.src ∈ E'.labels := by
        rw [hlbl']; simpa [RelExt.labels_def] using hsrc
      have htgt' : σ r.tgt ∉ E'.labels := fun h => by
        have h1 := (hlbl' (σ r.tgt)).mp h
        simp only [Equiv.symm_apply_apply] at h1
        exact htgt h1
      refine ⟨E'.snoc (σ r.src) r.char (σ r.tgt) hsrc' htgt', ?_, ?_, ?_⟩
      · change ⟨σ r.src, r.char, σ r.tgt⟩ ::ₘ E'.rels =
          (r ::ₘ extRels Λ₀ steps).map (RelAtom.mapLabel σ)
        rw [Multiset.map_cons, hrels']
        cases r; rfl
      · intro z
        change z ∈ insert (σ r.tgt) E'.labels ↔ σ.symm z ∈ insert r.tgt (extLabels Λ₀ steps)
        simp only [Set.mem_insert_iff]
        constructor
        · rintro (rfl | hz)
          · exact Or.inl (Equiv.symm_apply_apply σ r.tgt)
          · exact Or.inr ((hlbl' z).mp hz)
        · rintro (h | hz)
          · exact Or.inl ((Equiv.symm_apply_eq σ).mp h)
          · exact Or.inr ((hlbl' z).mpr hz)
      · intro z
        by_cases hzt : z = σ r.tgt
        · subst hzt
          rw [E'.depth_snoc_self, hdep' (σ r.src)]
          simp [RelExt.depth_def]
        · rw [E'.depth_snoc_of_ne _ _ _ _ _ hzt, hdep' z]
          have hne : σ.symm z ≠ r.tgt := fun h => hzt ((Equiv.symm_apply_eq σ).mp h)
          simp [RelExt.depth_def, hne]
  have hmap_bd : ∀ {Λ : LabeledSequent L P α}, IsBoundedSeq Λ₀ Λ →
      IsBoundedSeq Λ₀ (Λ.mapLabel σ) := by
    rintro Λ ⟨E, hrels, hdep, hlbl, hforms⟩
    rcases hmap_ext E with ⟨E', hrels', hlbl', hdep'⟩
    refine ⟨E', by simp [labeledSequent_mapLabel_def, hrels', hrels],
      fun z => by rw [hdep']; exact hdep _, ?_, ?_⟩
    · intro z hz
      rw [LabeledSequent.labels_mapLabel] at hz
      rcases hz with ⟨u, hu, rfl⟩
      exact (hlbl' (σ u)).mpr (by simpa using hlbl hu)
    · intro lf hlf
      rw [labeledSequent_mapLabel_def] at hlf
      rcases Multiset.mem_cons.mp hlf with rfl | hlf'
      · have := hforms ⟨Λ.conclLabel, Λ.conclForm⟩ (Multiset.mem_cons_self _ _)
        exact ⟨this.1, by simpa [hdep'] using this.2⟩
      · rcases Multiset.mem_map.mp hlf' with ⟨lf₀, hlf₀, rfl⟩
        have := hforms lf₀ (Multiset.mem_cons_of_mem hlf₀)
        cases lf₀
        exact ⟨this.1, by simpa [labeledFormula_mapLabel_def, hdep'] using this.2⟩
  have hfresh_map : ∀ {Λ₁ : LabeledSequent L P α} {u : L},
      u ∉ Λ₁.labels → σ u ∉ (Λ₁.mapLabel σ).labels := fun hu hmem => by
    rw [LabeledSequent.labels_mapLabel] at hmem
    rcases hmem with ⟨z, hz, hfz⟩; exact hu (σ.injective hfz ▸ hz)
  have hpath_map : ∀ {R : Multiset (RelAtom L α)} {x : ModalChar α} {u v : L},
      HasPropPath 𝒜 R x u v → HasPropPath 𝒜 (R.map (RelAtom.mapLabel σ)) x (σ u) (σ v) :=
    fun hp => hp.mapLabel_of_mem σ fun r hr => Multiset.mem_map_of_mem (RelAtom.mapLabel σ) hr
  intro n Λ hd
  induction hd with
  | leaf _ h => exact False.elim h
  | id _ _ _ _ hb =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.id _ _ _ _ (by
        simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
  | botL _ _ _ _ _ hb =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.botL _ _ _ _ _ (by
        simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
  | serD hb hser hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      BoundedPseudoDeriv.serD (hmap_bd hb) hser (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | orL hb _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.orL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | orR₁ A₂ hb _ ih => exact .orR₁ A₂ (hmap_bd hb) ih
  | orR₂ A₁ hb _ ih => exact .orR₂ A₁ (hmap_bd hb) ih
  | andL hb _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.andL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | andR hb _ _ ih₁ ih₂ => exact .andR (hmap_bd hb) ih₁ ih₂
  | impL hb _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.impL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | impR hb _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.impR (hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | @diaL _ R Γ w₁ u₁ v₁ x A B hb hfresh _ ih =>
    have hf' : σ u₁ ∉ (LabeledSequent.mk (R.map (RelAtom.mapLabel σ))
        (⟨σ w₁, A.dia x⟩ ::ₘ Γ.map (LabeledFormula.mapLabel σ)) (σ v₁) B).labels := by
      simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using
        hfresh_map hfresh
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.diaL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb) hf'
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def,
          labeledFormula_mapLabel_def] using ih)
  | boxR hb hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      BoundedPseudoDeriv.boxR (hmap_bd hb) (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | propDia hb hpath _ ih => exact .propDia (hmap_bd hb) (hpath_map hpath) ih
  | propBox hb hpath _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      BoundedPseudoDeriv.propBox
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (hpath_map hpath)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)

end Papers.arxiv_2210_17139
