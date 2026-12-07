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

public import Papers.arxiv_2210_17139.SequentDefs

import Mathlib.Logic.Equiv.Defs

/-!
# Structural Admissibility for Labeled Sequent Calculi

This module formalizes generalized identity and height-preserving admissibility of $(\bot_r)$,
label renaming/substitution $(\mathrm{sub})$, and left weakening $(\mathrm{wk})$ in
$\mathbf{L}_\Sigma(\mathcal{A})$ from Section 3 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_gen_id`: Generalized identity for arbitrary formulas.
* `Papers.arxiv_2210_17139.lcalc_mapLabel_inj`: Exact height-preserving injective label renaming.
* `Papers.arxiv_2210_17139.lcalc_botR_hp_admiss`: Height-preserving admissibility of $(\bot_r)$.
* `Papers.arxiv_2210_17139.lcalc_mapLabel_hp`,
  `Papers.arxiv_2210_17139.lcalc_subst_hp_admiss`: Height-preserving arbitrary label renaming and
  substitution $(\mathrm{sub})$.
* `Papers.arxiv_2210_17139.lcalc_wk_hp_admiss`: Height-preserving admissibility of left weakening
  $(\mathrm{wk})$.

## Source correspondence

* `lem:generalized-id` (`body-3.tex:269`) -> `lcalc_gen_id`
* `lem:botr-admiss` (`body-3.tex:278`) -> `lcalc_botR_hp_admiss`
* `lem:wk-sub-admiss` (`body-3.tex:335`) -> `lcalc_subst_hp_admiss`, `lcalc_wk_hp_admiss`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Label-Mapping Helpers -/

/-- Definitional unfolding of `RelAtom.mapLabel`. -/
theorem relAtom_mapLabel_def {L L' α : Type*} (f : L → L') (r : RelAtom L α) :
    r.mapLabel f = ⟨f r.src, r.char, f r.tgt⟩ := rfl

/-- Definitional unfolding of `LabeledFormula.mapLabel`. -/
theorem labeledFormula_mapLabel_def {L L' P α : Type*} (f : L → L')
    (lf : LabeledFormula L P α) : lf.mapLabel f = ⟨f lf.label, lf.form⟩ := rfl

/-- Definitional unfolding of `LabeledSequent.mapLabel`. -/
theorem labeledSequent_mapLabel_def {L L' P α : Type*} (f : L → L')
    (Λ : LabeledSequent L P α) :
    Λ.mapLabel f = ⟨Λ.rels.map (RelAtom.mapLabel f),
      Λ.ctx.map (LabeledFormula.mapLabel f), f Λ.conclLabel, Λ.conclForm⟩ := rfl

/-- Definitional unfolding of `LabeledSequent.subst`. -/
theorem labeledSequent_subst_def {L P α : Type*} [DecidableEq L] (u v : L)
    (Λ : LabeledSequent L P α) : Λ.subst u v = Λ.mapLabel (substLabel u v) := rfl

/-- Applying `substLabel u v` to `v` yields `u`. -/
theorem substLabel_self_eq {L : Type*} [DecidableEq L] (u v : L) :
    substLabel u v v = u :=
  show (if v = v then u else v) = u from ite_eq_left_iff.mpr fun h => absurd rfl h

/-- Applying `substLabel u v` to `z ≠ v` yields `z`. -/
theorem substLabel_ne_eq {L : Type*} [DecidableEq L] {u v z : L} (h : z ≠ v) :
    substLabel u v z = z :=
  show (if z = v then u else z) = z from ite_eq_right_iff.mpr fun hc => absurd hc h

private theorem labelsRel_mem_iff {L α : Type*} {R : Multiset (RelAtom L α)} {z : L} :
    z ∈ labelsRel R ↔ ∃ r ∈ R, z = r.src ∨ z = r.tgt := Iff.rfl

private theorem labelsCtx_mem_iff {L P α : Type*} {Γ : Multiset (LabeledFormula L P α)} {z : L} :
    z ∈ labelsCtx Γ ↔ ∃ lf ∈ Γ, z = lf.label := Iff.rfl

private theorem labeledSequent_labels_eq {L P α : Type*} (Λ : LabeledSequent L P α) :
    Λ.labels = labelsRel Λ.rels ∪ labelsCtx Λ.ctx ∪ {Λ.conclLabel} := rfl

private theorem labelsRel_map_eq {L L' α : Type*} (f : L → L') (R : Multiset (RelAtom L α)) :
    labelsRel (R.map (RelAtom.mapLabel f)) = f '' labelsRel R := by
  ext z; simp only [labelsRel_mem_iff, Multiset.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl | rfl⟩
    · exact ⟨r.src, ⟨r, hr, Or.inl rfl⟩, rfl⟩
    · exact ⟨r.tgt, ⟨r, hr, Or.inr rfl⟩, rfl⟩
  · rintro ⟨y, ⟨r, hr, rfl | rfl⟩, rfl⟩
    · exact ⟨r.mapLabel f, ⟨r, hr, rfl⟩, Or.inl rfl⟩
    · exact ⟨r.mapLabel f, ⟨r, hr, rfl⟩, Or.inr rfl⟩

private theorem labelsCtx_map_eq {L L' P α : Type*} (f : L → L')
    (Γ : Multiset (LabeledFormula L P α)) :
    labelsCtx (Γ.map (LabeledFormula.mapLabel f)) = f '' labelsCtx Γ := by
  ext z; simp only [labelsCtx_mem_iff, Multiset.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨lf, hlf, rfl⟩, rfl⟩; exact ⟨lf.label, ⟨lf, hlf, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨lf, hlf, rfl⟩, rfl⟩; exact ⟨lf.mapLabel f, ⟨lf, hlf, rfl⟩, rfl⟩

/-- The label set of a renamed labeled sequent is the image of its original label set. -/
theorem LabeledSequent.labels_mapLabel {L L' P α : Type*} (f : L → L')
    (Λ : LabeledSequent L P α) : (Λ.mapLabel f).labels = f '' Λ.labels := by
  simp only [labeledSequent_labels_eq, labeledSequent_mapLabel_def, labelsRel_map_eq,
    labelsCtx_map_eq, Set.image_union, Set.image_singleton]

/-- A label map fixing every label occurring in `R` fixes `R`. -/
theorem rels_mapLabel_eq_self {L α : Type*} {f : L → L} {R : Multiset (RelAtom L α)}
    (hf : ∀ z ∈ labelsRel R, f z = z) : R.map (RelAtom.mapLabel f) = R := by
  conv_rhs => rw [← Multiset.map_id R]
  refine Multiset.map_congr rfl fun r hr => ?_
  cases r; simp [relAtom_mapLabel_def, hf _ ⟨_, hr, Or.inl rfl⟩, hf _ ⟨_, hr, Or.inr rfl⟩]

/-- A label map fixing every label occurring in `Γ` fixes `Γ`. -/
theorem ctx_mapLabel_eq_self {L P α : Type*} {f : L → L}
    {Γ : Multiset (LabeledFormula L P α)} (hf : ∀ z ∈ labelsCtx Γ, f z = z) :
    Γ.map (LabeledFormula.mapLabel f) = Γ := by
  conv_rhs => rw [← Multiset.map_id Γ]
  refine Multiset.map_congr rfl fun lf hlf => ?_
  cases lf; simp [labeledFormula_mapLabel_def, hf _ ⟨_, hlf, rfl⟩]

/-- Swapping two labels `u` and `z` absent from `R`, `Γ`, and distinct from `v` fixes `R`, `Γ`,
and `v`. -/
theorem mapLabel_swap_of_notMem {L P α : Type*} [DecidableEq L]
    {u z : L} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {v : L}
    (huR : u ∉ labelsRel R) (hzR : z ∉ labelsRel R)
    (huΓ : u ∉ labelsCtx Γ) (hzΓ : z ∉ labelsCtx Γ)
    (huv : u ≠ v) (hzv : z ≠ v) :
    R.map (RelAtom.mapLabel (Equiv.swap u z)) = R ∧
    Γ.map (LabeledFormula.mapLabel (Equiv.swap u z)) = Γ ∧
    Equiv.swap u z v = v :=
  ⟨rels_mapLabel_eq_self fun _ hy => Equiv.swap_apply_of_ne_of_ne
      (fun h => huR (h ▸ hy)) (fun h => hzR (h ▸ hy)),
   ctx_mapLabel_eq_self fun _ hy => Equiv.swap_apply_of_ne_of_ne
      (fun h => huΓ (h ▸ hy)) (fun h => hzΓ (h ▸ hy)),
   Equiv.swap_apply_of_ne_of_ne huv.symm hzv.symm⟩

/-! ### Generalized Identity and Injective Renaming -/

/-- Generalized identity: for any formula $A \in \mathcal{L}(\Sigma)$, the sequent
$\mathcal{R}, \Gamma, w : A \vdash w : A$ is derivable in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_gen_id {L P α : Type*} [Infinite L] (𝒜 : Set (AxiomSchema α))
    (A : Formula P α) (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) (w : L) :
    LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, A⟩ := by
  induction A generalizing R Γ w with
  | atom p => exact ⟨0, .id R Γ w p⟩
  | bot => exact ⟨0, .botL R Γ w w .bot⟩
  | or A B ihA ihB =>
    rcases ihA R Γ w with ⟨h₁, d₁⟩; rcases ihB R Γ w with ⟨h₂, d₂⟩
    exact ⟨max (h₁ + 1) (h₂ + 1) + 1, .orL (.orR₁ B d₁) (.orR₂ A d₂)⟩
  | and A B ihA ihB =>
    rcases ihA R (⟨w, B⟩ ::ₘ Γ) w with ⟨h₁, d₁⟩; rcases ihB R (⟨w, A⟩ ::ₘ Γ) w with ⟨h₂, d₂⟩
    rw [Multiset.cons_swap] at d₂
    exact ⟨max h₁ h₂ + 2, .andL (.andR d₁ d₂)⟩
  | imp A B ihA ihB =>
    rcases ihA R (⟨w, A.imp B⟩ ::ₘ Γ) w with ⟨h₁, d₁⟩; rw [Multiset.cons_swap] at d₁
    rcases ihB R (⟨w, A⟩ ::ₘ Γ) w with ⟨h₂, d₂⟩
    have d : LCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A⟩ ::ₘ ⟨w, A.imp B⟩ ::ₘ Γ, w, B⟩ := by
      rw [Multiset.cons_swap]; exact .impL d₁ d₂
    exact ⟨max h₁ h₂ + 2, .impR d⟩
  | dia x A ih =>
    rcases (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) w (A.dia x)).labels_finite.exists_notMem with
      ⟨u, hu⟩
    rcases ih (⟨w, x, u⟩ ::ₘ R) Γ u with ⟨h, d⟩
    exact ⟨h + 2, .diaL hu (.diaR d)⟩
  | box x A ih =>
    rcases (LabeledSequent.mk R (⟨w, A.box x⟩ ::ₘ Γ) w (A.box x)).labels_finite.exists_notMem with
      ⟨u, hu⟩
    rcases ih (⟨w, x, u⟩ ::ₘ R) (⟨w, A.box x⟩ ::ₘ Γ) u with ⟨h, d⟩
    rw [Multiset.cons_swap] at d
    exact ⟨h + 2, .boxR hu (.boxL d)⟩

/-- Exact height-preserving injective label renaming in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_mapLabel_inj {L L' P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {f : L → L'} (hf : Function.Injective f) {h : ℕ} {Λ : LabeledSequent L P α}
    (hd : LCalcDerivAt 𝒜 h Λ) : LCalcDerivAt 𝒜 h (Λ.mapLabel f) := by
  have hfresh_map : ∀ {Λ₀ : LabeledSequent L P α} {u : L},
      u ∉ Λ₀.labels → f u ∉ (Λ₀.mapLabel f).labels := fun hu hmem => by
    rw [LabeledSequent.labels_mapLabel] at hmem
    rcases hmem with ⟨z, hz, hfz⟩; exact hu (hf hfz ▸ hz)
  induction hd with
  | id _ _ _ _ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using LCalcDerivAt.id _ _ _ _
  | botL _ _ _ _ _ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      LCalcDerivAt.botL _ _ _ _ _
  | serD hser hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      LCalcDerivAt.serD hser (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | orL _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using LCalcDerivAt.orL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | orR₁ A₂ _ ih => exact .orR₁ A₂ ih
  | orR₂ A₁ _ ih => exact .orR₂ A₁ ih
  | andL _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using LCalcDerivAt.andL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using LCalcDerivAt.impL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | impR _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using LCalcDerivAt.impR
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | @diaL _ R Γ w u v x A B hfresh _ ih =>
    have hf' : f u ∉ (LabeledSequent.mk (R.map (RelAtom.mapLabel f))
        (⟨f w, A.dia x⟩ ::ₘ Γ.map (LabeledFormula.mapLabel f)) (f v) B).labels := by
      simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using
        hfresh_map hfresh
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def, labeledFormula_mapLabel_def] using
      LCalcDerivAt.diaL hf'
        (by
          simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def,
            labeledFormula_mapLabel_def] using ih)
  | diaR _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      LCalcDerivAt.diaR (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | boxR hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      LCalcDerivAt.boxR (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | boxL _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def, labeledFormula_mapLabel_def] using
      LCalcDerivAt.boxL
        (by
          simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def,
            labeledFormula_mapLabel_def] using ih)
  | @ipaR _ R R_s _ _ _ _ _ _ _ hipa hchain hsub _ ih =>
    have hsub' : ∀ r ∈ R_s.map (RelAtom.mapLabel f), r ∈ R.map (RelAtom.mapLabel f) := by
      intro r hr; rcases Multiset.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
      exact Multiset.mem_map_of_mem _ (hsub r₀ hr₀)
    simpa [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] using
      LCalcDerivAt.ipaR hipa (hchain.mapLabel f) hsub'
        (by simpa [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] using ih)
  | convR _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      LCalcDerivAt.convR (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)

/-! ### Height-Preserving Admissibility of $(\bot_r)$, $(\mathrm{sub})$, and $(\mathrm{wk})$ -/

/-- Height-preserving admissibility of $(\bot_r)$: from a derivation of
$\mathcal{R}, \Gamma \vdash w : \bot$ of height $h$, we obtain a derivation of
$\mathcal{R}, \Gamma \vdash u : A$ of height at most $h$. -/
theorem lcalc_botR_hp_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A : Formula P α},
      LCalcDerivAt 𝒜 h ⟨R, Γ, w, .bot⟩ → LCalcDerivLe 𝒜 h ⟨R, Γ, u, A⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R Γ w u A hd
    generalize hΛ : (LabeledSequent.mk R Γ w .bot) = Λ at hd
    cases hd with
    | id _ _ _ _ => cases hΛ
    | botL _ _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .botL _ _ _ u A⟩
    | @serD h' _ _ w₀ z _ x _ hser hfresh d =>
      cases hΛ
      have hfin : ((LabeledSequent.mk R Γ w .bot).labels ∪ {w₀, u}).Finite :=
        (LabeledSequent.labels_finite _).union (Set.toFinite _)
      rcases hfin.exists_notMem with ⟨z', hz'⟩
      have hz'Λ : z' ∉ (LabeledSequent.mk R Γ w .bot).labels := fun h => hz' (Or.inl h)
      have hz'u : z' ≠ u := fun h => hz' (Or.inr (Or.inr h))
      have d' := lcalc_mapLabel_inj (Equiv.swap z z').injective d
      have hfix := mapLabel_swap_of_notMem (u := z) (z := z') (R := R) (Γ := Γ) (v := w)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hz'Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hz'Λ (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hz'Λ (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at d'
      rcases ih h' (Nat.lt_succ_self _) (u := u) (A := A) d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser (fun h => h.elim
        (fun h => h.elim (fun h => hz'Λ (Or.inl (Or.inl h))) (fun h => hz'Λ (Or.inl (Or.inr h))))
        (fun h => hz'u (Set.mem_singleton_iff.mp h))) dk⟩
    | @orL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | orR₁ _ _ => cases hΛ
    | orR₂ _ _ => cases hΛ
    | @andL h' _ _ _ _ _ _ _ d =>
      cases hΛ
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | andR _ _ => cases hΛ
    | @impL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max h₁ k₂ + 1, Nat.succ_le_succ (max_le_max le_rfl hk₂), .impL d₁ dk₂⟩
    | impR _ => cases hΛ
    | @diaL h' _ Γ₀ w₀ z _ x B₀ _ hfresh d =>
      cases hΛ
      have hfin : ((LabeledSequent.mk R (⟨w₀, B₀.dia x⟩ ::ₘ Γ₀) w .bot).labels ∪ {u}).Finite :=
        (LabeledSequent.labels_finite _).union (Set.toFinite _)
      rcases hfin.exists_notMem with ⟨z', hz'⟩
      have hz'Λ : z' ∉ (LabeledSequent.mk R (⟨w₀, B₀.dia x⟩ ::ₘ Γ₀) w .bot).labels :=
        fun h => hz' (Or.inl h)
      have hz'u : z' ≠ u := fun h => hz' (Or.inr h)
      have hw₀z : w₀ ≠ z := fun h =>
        hfresh (Or.inl (Or.inr ⟨⟨w₀, B₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hw₀z' : w₀ ≠ z' := fun h =>
        hz'Λ (Or.inl (Or.inr ⟨⟨w₀, B₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have d' := lcalc_mapLabel_inj (Equiv.swap z z').injective d
      have hfix := mapLabel_swap_of_notMem (u := z) (z := z') (R := R) (Γ := Γ₀) (v := w)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hz'Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr (by simp [h]))))
        (fun h => hz'Λ (Or.inl (Or.inr (by simp [h]))))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hz'Λ (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hw₀z hw₀z', hfix.1, hfix.2.1, hfix.2.2] at d'
      rcases ih h' (Nat.lt_succ_self _) (u := u) (A := A) d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaL (fun h => h.elim
        (fun h => h.elim (fun h => hz'Λ (Or.inl (Or.inl h))) (fun h => hz'Λ (Or.inl (Or.inr h))))
        (fun h => hz'u (Set.mem_singleton_iff.mp h))) dk⟩
    | diaR _ => cases hΛ
    | boxR _ _ => cases hΛ
    | @boxL h' _ _ _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' _ _ _ _ _ _ _ _ _ hipa hchain hsub d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa hchain hsub dk⟩
    | @convR h' _ _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩

/-- Height-preserving arbitrary label renaming in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_mapLabel_hp {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} (f : L → L) {Λ : LabeledSequent L P α},
      LCalcDerivAt 𝒜 h Λ → LCalcDerivLe 𝒜 h (Λ.mapLabel f) := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro f Λ hd
    cases hd with
    | id _ _ _ _ =>
      exact ⟨0, Nat.zero_le _, by
        simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
          LCalcDerivAt.id _ _ _ _⟩
    | botL _ _ _ _ _ =>
      exact ⟨0, Nat.zero_le _, by
        simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
          LCalcDerivAt.botL _ _ _ _ _⟩
    | @serD h' R Γ w u v x A hser hfresh d =>
      rcases ((LabeledSequent.mk R Γ v A).mapLabel f).labels_finite.exists_notMem with ⟨z, hz⟩
      let f' : L → L := Function.update f u z
      have hR : R.map (RelAtom.mapLabel f') = R.map (RelAtom.mapLabel f) :=
        Multiset.map_congr rfl fun r hr => by
          have h1 : r.src ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inl h.symm⟩))
          have h2 : r.tgt ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inr h.symm⟩))
          cases r; simp [relAtom_mapLabel_def, f', h1, h2]
      have hΓ : Γ.map (LabeledFormula.mapLabel f') = Γ.map (LabeledFormula.mapLabel f) :=
        Multiset.map_congr rfl fun lf hlf => by
          have h1 : lf.label ≠ u := fun h => hfresh (Or.inl (Or.inr ⟨lf, hlf, h.symm⟩))
          cases lf; simp [labeledFormula_mapLabel_def, f', h1]
      have hv : f' v = f v := Function.update_of_ne (fun h => hfresh (Or.inr (by simp [h]))) _ _
      have hfu : f' u = z := Function.update_self u z f
      rcases ih h' (Nat.lt_succ_self _) f' d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] at dk
      rw [hfu, hR, hΓ, hv] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser hz dk⟩
    | @orL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) f d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) f d₂ with ⟨k₂, hk₂, dk₂⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons,
        labeledFormula_mapLabel_def] at dk₁ dk₂ ⊢
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ _ A₂ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
    | @orR₂ h' _ _ _ A₁ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
    | @andL h' _ _ _ _ _ _ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons,
        labeledFormula_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) f d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) f d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) f d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) f d₂ with ⟨k₂, hk₂, dk₂⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons,
        labeledFormula_mapLabel_def] at dk₁ dk₂ ⊢
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ _ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons,
        labeledFormula_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' R Γ w u v x A B hfresh d =>
      rcases ((LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).mapLabel f).labels_finite.exists_notMem
        with ⟨z, hz⟩
      let f' : L → L := Function.update f u z
      have hwu : w ≠ u := fun h =>
        hfresh (Or.inl (Or.inr ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hR : R.map (RelAtom.mapLabel f') = R.map (RelAtom.mapLabel f) :=
        Multiset.map_congr rfl fun r hr => by
          have h1 : r.src ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inl h.symm⟩))
          have h2 : r.tgt ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inr h.symm⟩))
          cases r; simp [relAtom_mapLabel_def, f', h1, h2]
      have hΓ : Γ.map (LabeledFormula.mapLabel f') = Γ.map (LabeledFormula.mapLabel f) :=
        Multiset.map_congr rfl fun lf hlf => by
          have h1 : lf.label ≠ u := fun h =>
            hfresh (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, h.symm⟩))
          cases lf; simp [labeledFormula_mapLabel_def, f', h1]
      have hv : f' v = f v := Function.update_of_ne (fun h => hfresh (Or.inr (by simp [h]))) _ _
      rcases ih h' (Nat.lt_succ_self _) f' d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def] at dk
      have hfw : f' w = f w := Function.update_of_ne hwu _ _
      have hfu : f' u = z := Function.update_self u z f
      rw [hfw, hfu, hR, hΓ, hv] at dk
      have hz' : z ∉ (LabeledSequent.mk (R.map (RelAtom.mapLabel f))
          (⟨f w, A.dia x⟩ ::ₘ Γ.map (LabeledFormula.mapLabel f)) (f v) B).labels := by
        simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using hz
      exact ⟨k + 1, Nat.succ_le_succ hk, by
        simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using
          LCalcDerivAt.diaL hz' dk⟩
    | @diaR h' _ _ _ _ _ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' R Γ w u x A hfresh d =>
      rcases ((LabeledSequent.mk R Γ w (A.box x)).mapLabel f).labels_finite.exists_notMem
        with ⟨z, hz⟩
      let f' : L → L := Function.update f u z
      have hwu : w ≠ u := fun h => hfresh (Or.inr (by simp [h]))
      have hR : R.map (RelAtom.mapLabel f') = R.map (RelAtom.mapLabel f) :=
        Multiset.map_congr rfl fun r hr => by
          have h1 : r.src ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inl h.symm⟩))
          have h2 : r.tgt ≠ u := fun h => hfresh (Or.inl (Or.inl ⟨r, hr, Or.inr h.symm⟩))
          cases r; simp [relAtom_mapLabel_def, f', h1, h2]
      have hΓ : Γ.map (LabeledFormula.mapLabel f') = Γ.map (LabeledFormula.mapLabel f) :=
        Multiset.map_congr rfl fun lf hlf => by
          have h1 : lf.label ≠ u := fun h => hfresh (Or.inl (Or.inr ⟨lf, hlf, h.symm⟩))
          cases lf; simp [labeledFormula_mapLabel_def, f', h1]
      rcases ih h' (Nat.lt_succ_self _) f' d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] at dk
      have hfw : f' w = f w := Function.update_of_ne hwu _ _
      have hfu : f' u = z := Function.update_self u z f
      rw [hfw, hfu, hR, hΓ] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR hz dk⟩
    | @boxL h' _ _ _ _ _ _ _ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' R R_s _ _ _ _ _ _ _ hipa hchain hsub d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      have hsub' : ∀ r ∈ R_s.map (RelAtom.mapLabel f), r ∈ R.map (RelAtom.mapLabel f) := by
        intro r hr; rcases Multiset.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
        exact Multiset.mem_map_of_mem _ (hsub r₀ hr₀)
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa (hchain.mapLabel f) hsub' dk⟩
    | @convR h' _ _ _ _ _ _ _ d =>
      rcases ih h' (Nat.lt_succ_self _) f d with ⟨k, hk, dk⟩
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩

/-- Height-preserving admissibility of label substitution `(u/v)` in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_subst_hp_admiss {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {h : ℕ} {Λ : LabeledSequent L P α} (u v : L)
    (hd : LCalcDerivAt 𝒜 h Λ) : LCalcDerivLe 𝒜 h (Λ.subst u v) :=
  lcalc_mapLabel_hp (substLabel u v) hd

/-- Height-preserving admissibility of left weakening $(\mathrm{wk})$ in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_wk_hp_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {R R' : Multiset (RelAtom L α)}
      {Γ Γ' : Multiset (LabeledFormula L P α)} {w : L} {A : Formula P α},
      LCalcDerivAt 𝒜 h ⟨R, Γ, w, A⟩ → LCalcDerivLe 𝒜 h ⟨R' + R, Γ + Γ', w, A⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R R' Γ Γ' w A hd
    generalize hΛ : (LabeledSequent.mk R Γ w A) = Λ at hd
    cases hd with
    | id _ _ _ _ => cases hΛ; rw [Multiset.cons_add]; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | botL _ _ _ _ _ => cases hΛ; rw [Multiset.cons_add]; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ w₀ u _ x _ hser hfresh d =>
      cases hΛ
      have hfin : ((LabeledSequent.mk (R' + R) (Γ + Γ') w A).labels ∪ {w₀}).Finite :=
        (LabeledSequent.labels_finite _).union (Set.toFinite _)
      rcases hfin.exists_notMem with ⟨z, hz⟩
      have hzΛ : z ∉ (LabeledSequent.mk (R' + R) (Γ + Γ') w A).labels := fun h => hz (Or.inl h)
      have hzOld : z ∉ (LabeledSequent.mk R Γ w A).labels := by
        rintro ((h | h) | h)
        · exact hzΛ (Or.inl (Or.inl (by simp [h])))
        · exact hzΛ (Or.inl (Or.inr (by simp [h])))
        · exact hzΛ (Or.inr h)
      have d' := lcalc_mapLabel_inj (Equiv.swap u z).injective d
      have hfix := mapLabel_swap_of_notMem (u := u) (z := z) (R := R) (Γ := Γ) (v := w)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at d'
      rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d' with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser hzΛ dk⟩
    | @orL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) (R' := R') (Γ' := Γ') d₁ with
        ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) (R' := R') (Γ' := Γ') d₂ with
        ⟨k₂, hk₂, dk₂⟩
      rw [Multiset.cons_add] at dk₁ dk₂ ⊢
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ _ A₂ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
    | @orR₂ h' _ _ _ A₁ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
    | @andL h' _ _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.cons_add, Multiset.cons_add] at dk; rw [Multiset.cons_add]
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) (R' := R') (Γ' := Γ') d₁ with
        ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) (R' := R') (Γ' := Γ') d₂ with
        ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) (R' := R') (Γ' := Γ') d₁ with
        ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) (R' := R') (Γ' := Γ') d₂ with
        ⟨k₂, hk₂, dk₂⟩
      rw [Multiset.cons_add] at dk₁ dk₂ ⊢
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.cons_add] at dk; exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w₀ u _ x A₀ _ hfresh d =>
      cases hΛ
      have hfin :=
        (LabeledSequent.mk (R' + R) (⟨w₀, A₀.dia x⟩ ::ₘ Γ₀ + Γ') w A).labels_finite
      rcases hfin.exists_notMem with ⟨z, hz⟩
      have hzOld : z ∉ (LabeledSequent.mk R (⟨w₀, A₀.dia x⟩ ::ₘ Γ₀) w A).labels := by
        rintro ((h | h) | h)
        · exact hz (Or.inl (Or.inl (by simp [h])))
        · exact hz (Or.inl (Or.inr (by rw [labelsCtx_add]; exact Or.inl h)))
        · exact hz (Or.inr h)
      have hw₀u : w₀ ≠ u := fun h =>
        hfresh (Or.inl (Or.inr ⟨⟨w₀, A₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hw₀z : w₀ ≠ z := fun h =>
        hzOld (Or.inl (Or.inr ⟨⟨w₀, A₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have d' := lcalc_mapLabel_inj (Equiv.swap u z).injective d
      have hfix := mapLabel_swap_of_notMem (u := u) (z := z) (R := R) (Γ := Γ₀) (v := w)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr (by simp [h]))))
        (fun h => hzOld (Or.inl (Or.inr (by simp [h]))))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hw₀u hw₀z, hfix.1, hfix.2.1, hfix.2.2] at d'
      rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d' with ⟨k, hk, dk⟩
      rw [Multiset.add_cons, Multiset.cons_add] at dk; rw [Multiset.cons_add] at hz ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaL hz dk⟩
    | @diaR h' _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk ⊢; exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ _ u x A₀ hfresh d =>
      cases hΛ
      rcases (LabeledSequent.mk (R' + R) (Γ + Γ') w (A₀.box x)).labels_finite.exists_notMem
        with ⟨z, hz⟩
      have hzOld : z ∉ (LabeledSequent.mk R Γ w (A₀.box x)).labels := by
        rintro ((h | h) | h)
        · exact hz (Or.inl (Or.inl (by simp [h])))
        · exact hz (Or.inl (Or.inr (by simp [h])))
        · exact hz (Or.inr h)
      have hwu : w ≠ u := fun h => hfresh (Or.inr (by simp [h]))
      have hwz : w ≠ z := fun h => hzOld (Or.inr (by simp [h]))
      have d' := lcalc_mapLabel_inj (Equiv.swap u z).injective d
      have hfix := mapLabel_swap_of_notMem (u := u) (z := z) (R := R) (Γ := Γ) (v := w)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwz, hfix.1, hfix.2.1] at d'
      rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d' with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk; exact ⟨k + 1, Nat.succ_le_succ hk, .boxR hz dk⟩
    | @boxL h' _ _ _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.add_cons, Multiset.cons_add, Multiset.cons_add] at dk
      rw [Multiset.add_cons, Multiset.cons_add]; exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' _ _ _ _ _ _ _ _ _ hipa hchain hsub d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk,
        .ipaR hipa hchain (fun r hr => Multiset.mem_add.mpr (Or.inr (hsub r hr))) dk⟩
    | @convR h' _ _ _ _ _ _ _ d =>
      cases hΛ; rcases ih h' (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d with ⟨k, hk, dk⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dk; rw [Multiset.add_cons]
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩

end Papers.arxiv_2210_17139
