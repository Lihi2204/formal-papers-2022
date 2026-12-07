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

public import Papers.arxiv_2210_17139.HilbertCompleteness
public import Papers.arxiv_2210_17139.LabeledCutElimination
public import Papers.arxiv_2210_17139.LabeledSoundness

import Mathlib.Logic.Equiv.Defs

/-!
# Completeness of Labeled Sequent Calculi

This module formalizes Hilbert-to-labeled translation and completeness of
$\mathbf{L}_\Sigma(\mathcal{A})$ from Section 3 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms, yielding the equivalence between derivability of $\vdash w : A$ in
$\mathbf{L}_\Sigma(\mathcal{A})$ and $(\Sigma, \mathcal{A})$-validity.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_of_ikmThm`: Every Hilbert theorem of
  $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ is derivable at any label in
  $\mathbf{L}_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.lcalc_complete`: Completeness of $\mathbf{L}_\Sigma(\mathcal{A})$
  with respect to bi-relational $(\Sigma, \mathcal{A})$-validity.
* `Papers.arxiv_2210_17139.lcalc_empty_iff_valid`: Soundness and completeness equivalence
  $\mathbf{L}_\Sigma(\mathcal{A}) \vdash (\vdash w : A) \iff \Vdash_\mathcal{A}^\Sigma A$.

## Source correspondence

* `thm:calc-complete` (`body-3.tex:671`) -> `lcalc_of_ikmThm`, `lcalc_complete`,
  `lcalc_empty_iff_valid`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Small Derivation Combinators -/

private theorem d_id {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
    (w : L) (A : Formula P α) : LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, A⟩ :=
  lcalc_gen_id 𝒜 A R Γ w

private theorem d_botL {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
    (w v : L) (B : Formula P α) : LCalcDeriv 𝒜 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, v, B⟩ :=
  ⟨0, .botL R Γ w v B⟩

private theorem d_impR {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A B : Formula P α} (h : LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, w, A.imp B⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .impR dk⟩

private theorem d_impL {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A B C : Formula P α}
    (h₁ : LCalcDeriv 𝒜 ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩)
    (h₂ : LCalcDeriv 𝒜 ⟨R, ⟨w, B⟩ ::ₘ Γ, v, C⟩) :
    LCalcDeriv 𝒜 ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, v, C⟩ := by
  rcases h₁ with ⟨k₁, d₁⟩; rcases h₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .impL d₁ d₂⟩

private theorem d_andR {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A B : Formula P α}
    (h₁ : LCalcDeriv 𝒜 ⟨R, Γ, w, A⟩) (h₂ : LCalcDeriv 𝒜 ⟨R, Γ, w, B⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, w, A.and B⟩ := by
  rcases h₁ with ⟨k₁, d₁⟩; rcases h₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .andR d₁ d₂⟩

private theorem d_andL {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A B C : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, v, C⟩) :
    LCalcDeriv 𝒜 ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, v, C⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .andL dk⟩

private theorem d_orR₁ {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A : Formula P α} (B : Formula P α)
    (h : LCalcDeriv 𝒜 ⟨R, Γ, w, A⟩) : LCalcDeriv 𝒜 ⟨R, Γ, w, A.or B⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .orR₁ B dk⟩

private theorem d_orR₂ {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} (A : Formula P α) {B : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨R, Γ, w, B⟩) : LCalcDeriv 𝒜 ⟨R, Γ, w, A.or B⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .orR₂ A dk⟩

private theorem d_orL {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A B C : Formula P α}
    (h₁ : LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, v, C⟩)
    (h₂ : LCalcDeriv 𝒜 ⟨R, ⟨w, B⟩ ::ₘ Γ, v, C⟩) :
    LCalcDeriv 𝒜 ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, v, C⟩ := by
  rcases h₁ with ⟨k₁, d₁⟩; rcases h₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .orL d₁ d₂⟩

private theorem d_diaR {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {x : ModalChar α} {A : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩) :
    LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, w, A.dia x⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .diaR dk⟩

private theorem d_diaL_fresh {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {x : ModalChar α} {A B : Formula P α}
    (hf : ∀ u : L, u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels →
      LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩) :
    LCalcDeriv 𝒜 ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩ := by
  rcases (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels_finite.exists_notMem with ⟨u, hu⟩
  rcases hf u hu with ⟨k, dk⟩
  exact ⟨k + 1, .diaL hu dk⟩

private theorem d_boxR_fresh {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {x : ModalChar α} {A : Formula P α}
    (hf : ∀ u : L, u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels →
      LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, w, A.box x⟩ := by
  rcases (LabeledSequent.mk R Γ w (A.box x)).labels_finite.exists_notMem with ⟨u, hu⟩
  rcases hf u hu with ⟨k, dk⟩
  exact ⟨k + 1, .boxR hu dk⟩

private theorem d_boxL {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A B : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, B⟩) :
    LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .boxL dk⟩

private theorem d_convR {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨⟨u, x.conv, w⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ := by
  rcases h with ⟨k, dk⟩; exact ⟨k + 1, .convR dk⟩

private theorem d_serD_fresh {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {x : ModalChar α} {A : Formula P α} (hser : AxiomSchema.ser x ∈ 𝒜)
    (hf : ∀ u : L, u ∉ (LabeledSequent.mk R Γ v A).labels →
      LCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, v, A⟩ := by
  rcases (LabeledSequent.mk R Γ v A).labels_finite.exists_notMem with ⟨u, hu⟩
  rcases hf u hu with ⟨k, dk⟩
  exact ⟨k + 1, .serD hser hu dk⟩

private theorem d_swap_ctx {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {a b : LabeledFormula L P α}
    {Γ : Multiset (LabeledFormula L P α)} {v : L} {A : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨R, b ::ₘ a ::ₘ Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨R, a ::ₘ b ::ₘ Γ, v, A⟩ := by
  rw [Multiset.cons_swap]; exact h

private theorem d_rot3_ctx {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {a b c : LabeledFormula L P α}
    {Γ : Multiset (LabeledFormula L P α)} {v : L} {A : Formula P α}
    (h : LCalcDeriv 𝒜 ⟨R, c ::ₘ a ::ₘ b ::ₘ Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨R, a ::ₘ b ::ₘ c ::ₘ Γ, v, A⟩ := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]; exact h

/-! ### String Modality Chain Helpers for $(I_x^s)$ -/

private theorem relChain_snoc {L α : Type*} {s : List (ModalChar α)} {w₀ w u : L}
    {y : ModalChar α} {R : Multiset (RelAtom L α)} (hch : RelChain s w₀ w R) :
    RelChain (s ++ [y]) w₀ u (⟨w, y, u⟩ ::ₘ R) := by
  induction hch with
  | nil w₀ => exact .cons (.nil u)
  | @cons s₁ a b c x R₁ _ ih =>
    rw [List.cons_append, Multiset.cons_swap]
    exact .cons ih

/-- Unfolding a $\langle s \rangle A$ hypothesis along a fresh chain of relational atoms, applying
$(r_I)$ to introduce the shortcut atom $w_0 R_x w$, and concluding $w_0 : \langle x \rangle A$. -/
private theorem d_ipa_dia_aux {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {s : List (ModalChar α)} {x : ModalChar α} (hipa : AxiomSchema.ipa s x ∈ 𝒜)
    (A : Formula P α) :
    ∀ (t : List (ModalChar α)) (R_pref R : Multiset (RelAtom L α))
      (Γ : Multiset (LabeledFormula L P α)) (w₀ w : L),
      (∀ s₁, s = s₁ ++ t → RelChain s₁ w₀ w R_pref → (∀ r ∈ R_pref, r ∈ R) →
        LCalcDeriv 𝒜 ⟨R, ⟨w, Formula.diaStr t A⟩ ::ₘ Γ, w₀, A.dia x⟩) := by
  intro t
  induction t with
  | nil =>
    intro R_pref R Γ w₀ w s₁ hs hch hsub
    rw [List.append_nil] at hs; subst hs
    simp only [Formula.diaStr_nil]
    rcases d_diaR (d_id (⟨w₀, x, w⟩ ::ₘ R) Γ w A) with ⟨k, dk⟩
    exact ⟨k + 1, .ipaR hipa hch hsub dk⟩
  | cons y t ih =>
    intro R_pref R Γ w₀ w s₁ hs hch hsub
    simp only [Formula.diaStr_cons]
    refine d_diaL_fresh fun u _ => ?_
    have hch' : RelChain (s₁ ++ [y]) w₀ u (⟨w, y, u⟩ ::ₘ R_pref) := relChain_snoc hch
    have hsub' : ∀ r ∈ ⟨w, y, u⟩ ::ₘ R_pref, r ∈ ⟨w, y, u⟩ ::ₘ R := fun r hr => by
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (hsub r hr)
    exact ih (⟨w, y, u⟩ ::ₘ R_pref) (⟨w, y, u⟩ ::ₘ R) Γ w₀ u (s₁ ++ [y])
      (by simpa [List.append_assoc] using hs) hch' hsub'

/-- Unfolding a $[s] A$ conclusion along a fresh chain of relational atoms, applying $(r_I)$ to
introduce $w_0 R_x w$, and discharging $w : A$ from $w_0 : [x] A$. -/
private theorem d_ipa_box_aux {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {s : List (ModalChar α)} {x : ModalChar α} (hipa : AxiomSchema.ipa s x ∈ 𝒜)
    (A : Formula P α) :
    ∀ (t : List (ModalChar α)) (R_pref R : Multiset (RelAtom L α))
      (Γ : Multiset (LabeledFormula L P α)) (w₀ w : L),
      (∀ s₁, s = s₁ ++ t → RelChain s₁ w₀ w R_pref → (∀ r ∈ R_pref, r ∈ R) →
        LCalcDeriv 𝒜 ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, w, Formula.boxStr t A⟩) := by
  intro t
  induction t with
  | nil =>
    intro R_pref R Γ w₀ w s₁ hs hch hsub
    rw [List.append_nil] at hs; subst hs
    simp only [Formula.boxStr_nil]
    have h1 : LCalcDeriv 𝒜 ⟨⟨w₀, x, w⟩ ::ₘ R, ⟨w₀, A.box x⟩ ::ₘ Γ, w, A⟩ :=
      d_boxL (d_swap_ctx (d_id _ _ w A))
    rcases h1 with ⟨k, dk⟩
    exact ⟨k + 1, .ipaR hipa hch hsub dk⟩
  | cons y t ih =>
    intro R_pref R Γ w₀ w s₁ hs hch hsub
    simp only [Formula.boxStr_cons]
    refine d_boxR_fresh fun u _ => ?_
    have hch' : RelChain (s₁ ++ [y]) w₀ u (⟨w, y, u⟩ ::ₘ R_pref) := relChain_snoc hch
    have hsub' : ∀ r ∈ ⟨w, y, u⟩ ::ₘ R_pref, r ∈ ⟨w, y, u⟩ ::ₘ R := fun r hr => by
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (hsub r hr)
    exact ih (⟨w, y, u⟩ ::ₘ R_pref) (⟨w, y, u⟩ ::ₘ R) Γ w₀ u (s₁ ++ [y])
      (by simpa [List.append_assoc] using hs) hch' hsub'

/-! ### Translation of Hilbert Theorems to $\mathbf{L}_\Sigma(\mathcal{A})$ -/

/-- Every theorem of the Hilbert calculus $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ is
derivable at every label $w$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_of_ikmThm {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A : Formula P α} (h : IKmThm 𝒜 A) :
    ∀ w : L, LCalcDeriv 𝒜 ⟨0, 0, w, A⟩ := by
  induction h with
  | axK A B =>
    intro w
    exact d_impR (d_impR (d_swap_ctx (d_id 0 _ w A)))
  | axS A B C =>
    intro w
    refine d_impR (d_impR (d_impR ?_))
    refine d_rot3_ctx (d_impL (d_swap_ctx (d_id 0 _ w A)) ?_)
    refine d_impL ?_ (d_id 0 _ w C)
    exact d_rot3_ctx (d_impL (d_rot3_ctx (d_id 0 _ w A)) (d_id 0 _ w B))
  | andElimL A B =>
    intro w
    exact d_impR (d_andL (d_id 0 _ w A))
  | andElimR A B =>
    intro w
    exact d_impR (d_andL (d_swap_ctx (d_id 0 _ w B)))
  | andIntro A B =>
    intro w
    exact d_impR (d_impR (d_andR (d_swap_ctx (d_id 0 _ w A)) (d_id 0 _ w B)))
  | orIntroL A B =>
    intro w
    exact d_impR (d_orR₁ B (d_id 0 _ w A))
  | orIntroR A B =>
    intro w
    exact d_impR (d_orR₂ A (d_id 0 _ w B))
  | orElim A B C =>
    intro w
    refine d_impR (d_impR (d_impR (d_orL ?_ ?_)))
    · exact d_rot3_ctx (d_impL (d_swap_ctx (d_id 0 _ w A)) (d_id 0 _ w C))
    · exact d_swap_ctx (d_impL (d_swap_ctx (d_id 0 _ w B)) (d_id 0 _ w C))
  | exFalso A =>
    intro w
    exact d_impR (d_botL 0 0 w w A)
  | axA1 x A B =>
    intro w
    refine d_impR (d_impR (d_boxR_fresh fun u _ => ?_))
    refine d_boxL (d_rot3_ctx (d_boxL ?_))
    refine d_rot3_ctx (d_rot3_ctx ?_)
    refine d_impL ?_ (d_id _ _ u B)
    have h1 : LCalcDeriv 𝒜
        ⟨⟨w, x, u⟩ ::ₘ 0, ⟨u, A⟩ ::ₘ ⟨u, A.imp B⟩ ::ₘ ⟨w, A.box x⟩ ::ₘ ⟨w, (A.imp B).box x⟩ ::ₘ 0,
          u, A⟩ := d_id _ _ u A
    have heq : (⟨u, A.imp B⟩ ::ₘ ⟨w, A.box x⟩ ::ₘ ⟨w, (A.imp B).box x⟩ ::ₘ ⟨u, A⟩ ::ₘ 0 :
          Multiset (LabeledFormula L P α)) =
        ⟨u, A⟩ ::ₘ ⟨u, A.imp B⟩ ::ₘ ⟨w, A.box x⟩ ::ₘ ⟨w, (A.imp B).box x⟩ ::ₘ 0 := by
      let f₁ : LabeledFormula L P α := ⟨u, A.imp B⟩
      let f₂ : LabeledFormula L P α := ⟨w, A.box x⟩
      let f₃ : LabeledFormula L P α := ⟨w, (A.imp B).box x⟩
      let f₄ : LabeledFormula L P α := ⟨u, A⟩
      change f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ f₄ ::ₘ 0 = f₄ ::ₘ f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ 0
      rw [Multiset.cons_swap f₃ f₄, Multiset.cons_swap f₂ f₄, Multiset.cons_swap f₁ f₄]
    exact heq ▸ h1
  | axA2 x A B =>
    intro w
    refine d_andR ?_ ?_
    · refine d_impR (d_andR (d_boxR_fresh fun u _ => ?_) (d_boxR_fresh fun u _ => ?_))
      · exact d_boxL (d_swap_ctx (d_andL (d_id _ _ u A)))
      · exact d_boxL (d_swap_ctx (d_andL (d_swap_ctx (d_id _ _ u B))))
    · refine d_impR (d_andL (d_boxR_fresh fun u _ => ?_))
      exact d_andR (d_boxL (d_swap_ctx (d_id _ _ u A)))
        (d_swap_ctx (d_boxL (d_swap_ctx (d_id _ _ u B))))
  | axA3 x A B =>
    intro w
    refine d_andR ?_ ?_
    · refine d_impR (d_diaL_fresh fun u _ => d_orL ?_ ?_)
      · exact d_orR₁ (B.dia x) (d_diaR (d_id _ _ u A))
      · exact d_orR₂ (A.dia x) (d_diaR (d_id _ _ u B))
    · refine d_impR (d_orL (d_diaL_fresh fun u _ => ?_) (d_diaL_fresh fun u _ => ?_))
      · exact d_diaR (d_orR₁ B (d_id _ _ u A))
      · exact d_diaR (d_orR₂ A (d_id _ _ u B))
  | axA4 x A B =>
    intro w
    refine d_impR (d_impR (d_diaL_fresh fun u _ => ?_))
    refine d_swap_ctx (d_boxL (d_swap_ctx ?_))
    exact d_diaR (d_impL (d_rot3_ctx (d_id _ _ u A)) (d_id _ _ u B))
  | axA5 x A B =>
    intro w
    refine d_impR (d_andL (d_swap_ctx (d_diaL_fresh fun u _ => ?_)))
    refine d_swap_ctx (d_boxL ?_)
    exact d_diaR (d_andR (d_swap_ctx (d_id _ _ u A)) (d_rot3_ctx (d_id _ _ u B)))
  | axA6 x =>
    intro w
    exact d_impR (d_diaL_fresh fun u _ => d_botL _ _ u w .bot)
  | axA7 x A =>
    intro w
    refine d_andR ?_ ?_
    · refine d_impR (d_boxR_fresh fun u _ => d_convR ?_)
      exact d_diaR (d_id _ _ w A)
    · refine d_impR (d_diaL_fresh fun u _ => d_convR ?_)
      have h1 : LCalcDeriv 𝒜
          ⟨⟨u, x.conv, w⟩ ::ₘ ⟨w, x, u⟩ ::ₘ 0, ⟨u, A.box x.conv⟩ ::ₘ ⟨w, A⟩ ::ₘ 0, w, A⟩ :=
        d_swap_ctx (d_id _ _ w A)
      exact d_boxL h1
  | axA8 x A B =>
    intro w
    refine d_impR (d_boxR_fresh fun u _ => d_impR ?_)
    refine d_swap_ctx (d_impL ?_ (d_boxL (d_swap_ctx (d_id _ _ u B))))
    exact d_diaR (d_swap_ctx (d_id _ _ u A))
  | axA9 x A B =>
    intro w
    refine d_impR (d_impR (d_swap_ctx (d_diaL_fresh fun u _ => ?_)))
    refine d_swap_ctx (d_boxL (d_rot3_ctx ?_))
    exact d_diaR (d_impL (d_rot3_ctx (d_id _ _ u A)) (d_id _ _ u B))
  | @axExt ax hax A =>
    intro w
    cases ax with
    | ser x =>
      refine d_impR (d_serD_fresh (w := w) hax fun u _ => ?_)
      exact d_boxL (d_diaR (d_swap_ctx (d_id _ _ u A)))
    | ipa s x =>
      refine d_andR ?_ ?_
      · exact d_impR (d_ipa_dia_aux hax A s 0 0 0 w w [] rfl (.nil w) (fun _ h => nomatch h))
      · exact d_impR (d_ipa_box_aux hax A s 0 0 0 w w [] rfl (.nil w) (fun _ h => nomatch h))
  | @mp A B _ _ ih₁ ih₂ =>
    intro w
    have h₁ := ih₁ w
    have h₂ := ih₂ w
    have h₃ : LCalcDeriv 𝒜 ⟨0, ⟨w, A.imp B⟩ ::ₘ 0, w, B⟩ :=
      d_impL (by
        rcases h₁ with ⟨k, dk⟩
        rcases lcalc_wk_hp_admiss (R' := 0) (Γ' := {⟨w, A.imp B⟩}) dk with ⟨m, _, dm⟩
        simpa using ⟨m, dm⟩) (d_id 0 0 w B)
    exact lcalc_cut_same h₂ h₃
  | @nec x A _ ih =>
    intro w
    refine d_boxR_fresh fun u _ => ?_
    rcases ih u with ⟨k, dk⟩
    rcases lcalc_wk_hp_admiss (R' := {⟨w, x, u⟩}) (Γ' := 0) dk with ⟨m, _, dm⟩
    simpa using ⟨m, dm⟩

/-! ### Completeness and Soundness-Completeness Equivalence -/

/-- Completeness of $\mathbf{L}_\Sigma(\mathcal{A})$: every $(\Sigma, \mathcal{A})$-valid
formula $A$ is derivable as $\vdash w : A$ in $\mathbf{L}_\Sigma(\mathcal{A})$ for any label $w$. -/
theorem lcalc_complete {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A : Formula P α} (h : Valid 𝒜 A) (w : L) :
    LCalcDeriv 𝒜 ⟨0, 0, w, A⟩ :=
  lcalc_of_ikmThm (ikmThm_iff_valid.mpr h) w

/-- Soundness and completeness of $\mathbf{L}_\Sigma(\mathcal{A})$ for empty-antecedent sequents:
$\vdash w : A$ is derivable in $\mathbf{L}_\Sigma(\mathcal{A})$ if and only if $A$ is
$(\Sigma, \mathcal{A})$-valid. -/
theorem lcalc_empty_iff_valid {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A : Formula P α} (w : L) :
    LCalcDeriv 𝒜 ⟨0, 0, w, A⟩ ↔ Valid 𝒜 A :=
  ⟨fun hd => lcalcDeriv_empty_sound hd, fun h => lcalc_complete h w⟩

end Papers.arxiv_2210_17139
