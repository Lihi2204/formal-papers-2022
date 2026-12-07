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

public import Papers.arxiv_2210_17139.LabeledAdmissibility

import Mathlib.Logic.Equiv.Defs

/-!
# Height-Preserving Invertibility for Labeled Sequent Calculi

This module formalizes height-preserving invertibility of logical and structural rules in
$\mathbf{L}_\Sigma(\mathcal{A})$ from Section 3 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_orL_hp_invert`: Height-preserving invertibility of $(\lor_l)$.
* `Papers.arxiv_2210_17139.lcalc_andL_hp_invert`: Height-preserving invertibility of $(\land_l)$.
* `Papers.arxiv_2210_17139.lcalc_diaL_hp_invert`: Height-preserving invertibility of
  $(\langle x \rangle_l)$.
* `Papers.arxiv_2210_17139.lcalc_boxL_hp_invert`: Height-preserving invertibility of $([x]_l)$.
* `Papers.arxiv_2210_17139.lcalc_impL_right_hp_invert`: Height-preserving invertibility of
  $(\supset_l)$ in its right premise.
* `Papers.arxiv_2210_17139.lcalc_serD_hp_invert`,
  `Papers.arxiv_2210_17139.lcalc_ipaR_hp_invert`,
  `Papers.arxiv_2210_17139.lcalc_convR_hp_invert`: Height-preserving invertibility of the
  structural rules $(d_x)$, $(r_I)$, and $(\mathrm{cv})$.

## Source correspondence

* `lem:invert` (`body-3.tex:374`) -> `lcalc_orL_hp_invert`, `lcalc_andL_hp_invert`,
  `lcalc_diaL_hp_invert`, `lcalc_boxL_hp_invert`, `lcalc_impL_right_hp_invert`,
  `lcalc_serD_hp_invert`, `lcalc_ipaR_hp_invert`, `lcalc_convR_hp_invert`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Auxiliary Multiset and Weakening Helpers -/

private theorem multiset_cons_eq_cons_cases {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hb : b ∈ s := by
      have : b ∈ a ::ₘ s := h ▸ Multiset.mem_cons_self _ _
      exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hab)
    rcases Multiset.exists_cons_of_mem hb with ⟨u, rfl⟩
    rw [Multiset.cons_swap] at h
    exact Or.inr ⟨u, rfl, ((Multiset.cons_inj_right _).mp h).symm⟩

private theorem lcalc_wk_one_rel {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {v : L} {A : Formula P α} (r : RelAtom L α)
    (hd : LCalcDerivAt 𝒜 h ⟨R, Γ, v, A⟩) : LCalcDerivLe 𝒜 h ⟨r ::ₘ R, Γ, v, A⟩ := by
  simpa using lcalc_wk_hp_admiss (R' := {r}) (Γ' := 0) hd

private theorem lcalc_wk_one_form {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {v : L} {A : Formula P α} (lf : LabeledFormula L P α)
    (hd : LCalcDerivAt 𝒜 h ⟨R, Γ, v, A⟩) : LCalcDerivLe 𝒜 h ⟨R, lf ::ₘ Γ, v, A⟩ := by
  have hd' := lcalc_wk_hp_admiss (R' := 0) (Γ' := {lf}) hd
  rw [zero_add, add_comm, Multiset.singleton_add] at hd'
  exact hd'

private theorem multiset_cons3 {β : Type*} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private theorem labels_replace_subset {L P α : Type*} {R : Multiset (RelAtom L α)}
    {Γ Δ : Multiset (LabeledFormula L P α)} {w v : L} {F B : Formula P α}
    (hΔ : ∀ lf ∈ Δ, lf.label = w) :
    (LabeledSequent.mk R (Δ + Γ) v B).labels ⊆
      (LabeledSequent.mk R (⟨w, F⟩ ::ₘ Γ) v B).labels := by
  rintro z ((hl | ⟨lf, hlf, rfl⟩) | hl)
  · exact Or.inl (Or.inl hl)
  · rcases Multiset.mem_add.mp hlf with h1 | h2
    · exact Or.inl (Or.inr ⟨⟨w, F⟩, Multiset.mem_cons_self _ _, hΔ lf h1⟩)
    · exact Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem h2, rfl⟩)
  · exact Or.inr hl

/-! ### Generic Left-Context Replacement Invertibility -/

private theorem lcalc_replace_form_hp {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : L) (F : Formula P α) (Δ : Multiset (LabeledFormula L P α))
    (hΔ : ∀ lf ∈ Δ, lf.label = w)
    (h_atom : ∀ p : P, F ≠ .atom p) (h_bot : F ≠ .bot)
    (h_or : ∀ {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {A₁ A₂ B : Formula P α}, F = A₁.or A₂ →
      LCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A₁⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivLe 𝒜 (max h₁ h₂ + 1) ⟨R, Δ + Γ, v, B⟩)
    (h_and : ∀ {h' : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {A₁ A₂ B : Formula P α}, F = A₁.and A₂ →
      LCalcDerivAt 𝒜 h' ⟨R, ⟨w, A₁⟩ ::ₘ ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivLe 𝒜 (h' + 1) ⟨R, Δ + Γ, v, B⟩)
    (h_imp : ∀ {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {A₁ A₂ B : Formula P α}, F = A₁.imp A₂ →
      LCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A₁.imp A₂⟩ ::ₘ Γ, w, A₁⟩ →
      LCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivLe 𝒜 (max h₁ h₂ + 1) ⟨R, Δ + Γ, v, B⟩)
    (h_dia : ∀ (x : ModalChar α) (A : Formula P α), F ≠ A.dia x)
    (h_box : ∀ (x : ModalChar α) (A : Formula P α), F ≠ A.box x) :
    ∀ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {B : Formula P α},
      LCalcDerivAt 𝒜 h ⟨R, ⟨w, F⟩ ::ₘ Γ, v, B⟩ → LCalcDerivLe 𝒜 h ⟨R, Δ + Γ, v, B⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R Γ v B hd
    generalize hΛ : (LabeledSequent.mk R (⟨w, F⟩ ::ₘ Γ) v B) = Λ at hd
    cases hd with
    | @id R₀ Γ₀ w₀ p =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact False.elim (h_atom p (LabeledFormula.mk.inj heq).2)
      · rw [Multiset.add_cons]; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | @botL R₀ Γ₀ w₀ v₀ B₀ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact False.elim (h_bot (LabeledFormula.mk.inj heq).2)
      · rw [Multiset.add_cons]; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ _ _ _ _ _ hser hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk,
        .serD hser (fun hl => hfresh (labels_replace_subset hΔ hl)) dk⟩
    | @orL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rcases LabeledFormula.mk.inj heq with ⟨rfl, hF⟩
        exact h_or hF d₁ d₂
      · rw [Multiset.cons_swap] at d₁ d₂
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.add_cons] at dk₁ dk₂ ⊢
        exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ _ D₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ D₂ dk⟩
    | @orR₂ h' _ _ _ D₁ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ D₁ dk⟩
    | @andL h' _ Γ₀ w₀ _ C₁ C₂ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rcases LabeledFormula.mk.inj heq with ⟨rfl, hF⟩
        exact h_and hF d
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨R, ⟨w, F⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁, v, B⟩ :=
          multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨w, F⟩ Γ₁ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.add_cons, Multiset.add_cons] at dk
        rw [Multiset.add_cons]
        exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rcases LabeledFormula.mk.inj heq with ⟨rfl, hF⟩
        exact h_imp hF d₁ d₂
      · rw [Multiset.cons_swap] at d₁ d₂
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.add_cons] at dk₁ dk₂ ⊢
        exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rw [Multiset.cons_swap] at d
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      rw [Multiset.add_cons] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w₀ u _ x C₀ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact False.elim (h_dia x C₀ (LabeledFormula.mk.inj heq).2)
      · rw [Multiset.cons_swap] at d
        rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
        rw [Multiset.add_cons] at dk ⊢
        have hf' : u ∉ (LabeledSequent.mk R (⟨w₀, C₀.dia x⟩ ::ₘ (Δ + Γ₁)) v B).labels := by
          intro hl
          have hl' : u ∈ (LabeledSequent.mk R (Δ + (⟨w₀, C₀.dia x⟩ ::ₘ Γ₁)) v B).labels := by
            simpa [Multiset.add_cons] using hl
          have hl'' := labels_replace_subset (F := F) hΔ hl'
          exact hfresh (by simpa [Multiset.cons_swap] using hl'')
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaL hf' dk⟩
    | @diaR h' _ _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ _ _ _ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk,
        .boxR (fun hl => hfresh (labels_replace_subset hΔ hl)) dk⟩
    | @boxL h' R₀ Γ₀ w₀ u _ x C₀ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact False.elim (h_box x C₀ (LabeledFormula.mk.inj heq).2)
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, x, u⟩ ::ₘ R₀, ⟨w, F⟩ ::ₘ ⟨w₀, C₀.box x⟩ ::ₘ ⟨u, C₀⟩ ::ₘ Γ₁, v, B⟩ :=
          multiset_cons3 ⟨w₀, C₀.box x⟩ ⟨u, C₀⟩ ⟨w, F⟩ Γ₁ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.add_cons, Multiset.add_cons] at dk
        rw [Multiset.add_cons]
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' _ _ _ _ _ _ _ _ _ hipa hchain hsub d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa hchain hsub dk⟩
    | @convR h' _ _ _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩

/-! ### Logical and Structural Invertibility Lemmas -/

/-- Height-preserving invertibility of $(\lor_l)$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_orL_hp_invert {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A₁ A₂ B : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨R, ⟨w, A₁.or A₂⟩ ::ₘ Γ, v, B⟩) :
    LCalcDerivLe 𝒜 h ⟨R, ⟨w, A₁⟩ ::ₘ Γ, v, B⟩ ∧
      LCalcDerivLe 𝒜 h ⟨R, ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ := by
  constructor
  · simpa using lcalc_replace_form_hp w (A₁.or A₂) {⟨w, A₁⟩}
      (fun lf hlf => by simp [Multiset.mem_singleton.mp hlf])
      (by intro p; simp) (by simp)
      (fun hF d₁ _ => by
        cases hF; exact ⟨_, Nat.le_succ_of_le (le_max_left _ _), by simpa using d₁⟩)
      (fun hF _ => by cases hF) (fun hF _ _ => by cases hF)
      (by intro x A h; cases h) (by intro x A h; cases h) hd
  · simpa using lcalc_replace_form_hp w (A₁.or A₂) {⟨w, A₂⟩}
      (fun lf hlf => by simp [Multiset.mem_singleton.mp hlf])
      (by intro p; simp) (by simp)
      (fun hF _ d₂ => by
        cases hF; exact ⟨_, Nat.le_succ_of_le (le_max_right _ _), by simpa using d₂⟩)
      (fun hF _ => by cases hF) (fun hF _ _ => by cases hF)
      (by intro x A h; cases h) (by intro x A h; cases h) hd

/-- Height-preserving invertibility of $(\land_l)$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_andL_hp_invert {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A₁ A₂ B : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨R, ⟨w, A₁.and A₂⟩ ::ₘ Γ, v, B⟩) :
    LCalcDerivLe 𝒜 h ⟨R, ⟨w, A₁⟩ ::ₘ ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ := by
  simpa using lcalc_replace_form_hp w (A₁.and A₂) (⟨w, A₁⟩ ::ₘ {⟨w, A₂⟩})
    (fun lf hlf => by
      rcases Multiset.mem_cons.mp hlf with rfl | hlf
      · rfl
      · simp [Multiset.mem_singleton.mp hlf])
    (by intro p; simp) (by simp)
    (fun hF _ _ => by cases hF)
    (fun hF d => by cases hF; exact ⟨_, Nat.le_succ _, by simpa using d⟩)
    (fun hF _ _ => by cases hF)
    (by intro x A h; cases h) (by intro x A h; cases h) hd

/-- Height-preserving invertibility of $(\supset_l)$ in its right premise in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_impL_right_hp_invert {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w v : L} {A₁ A₂ B : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨R, ⟨w, A₁.imp A₂⟩ ::ₘ Γ, v, B⟩) :
    LCalcDerivLe 𝒜 h ⟨R, ⟨w, A₂⟩ ::ₘ Γ, v, B⟩ := by
  simpa using lcalc_replace_form_hp w (A₁.imp A₂) {⟨w, A₂⟩}
    (fun lf hlf => by simp [Multiset.mem_singleton.mp hlf])
    (by intro p; simp) (by simp)
    (fun hF _ _ => by cases hF) (fun hF _ => by cases hF)
    (fun hF _ d₂ => by cases hF; exact ⟨_, Nat.le_succ_of_le (le_max_right _ _), by simpa using d₂⟩)
    (by intro x A h; cases h) (by intro x A h; cases h) hd

/-- Height-preserving invertibility of $([x]_l)$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_boxL_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A B : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩) :
    LCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, B⟩ := by
  rcases lcalc_wk_one_form ⟨u, A⟩ hd with ⟨k, hk, dk⟩
  rw [Multiset.cons_swap] at dk
  exact ⟨k, hk, dk⟩

/-- Height-preserving invertibility of the seriality structural rule $(d_x)$. -/
theorem lcalc_serD_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨R, Γ, v, A⟩) :
    LCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ :=
  lcalc_wk_one_rel ⟨w, x, u⟩ hd

/-- Height-preserving invertibility of the path-inclusion structural rule $(r_I)$. -/
theorem lcalc_ipaR_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨R, Γ, v, A⟩) :
    LCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ :=
  lcalc_wk_one_rel ⟨w, x, u⟩ hd

/-- Height-preserving invertibility of the converse structural rule $(\mathrm{cv})$. -/
theorem lcalc_convR_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A : Formula P α}
    (hd : LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩) :
    LCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ ⟨u, x.conv, w⟩ ::ₘ R, Γ, v, A⟩ := by
  rcases lcalc_wk_one_rel ⟨u, x.conv, w⟩ hd with ⟨k, hk, dk⟩
  rw [Multiset.cons_swap] at dk
  exact ⟨k, hk, dk⟩

/-- Height-preserving invertibility of $(\langle x \rangle_l)$ in
$\mathbf{L}_\Sigma(\mathcal{A})$ for any fresh label `u`. -/
theorem lcalc_diaL_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α},
      u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels →
      LCalcDerivAt 𝒜 h ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R Γ w u v x A B hu hd
    have hwu : w ≠ u := fun h =>
      hu (Or.inl (Or.inr ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
    have huR : u ∉ labelsRel R := fun h => hu (Or.inl (Or.inl h))
    have huΓ : u ∉ labelsCtx Γ := fun h =>
      hu (Or.inl (Or.inr (by
        rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩)))
    have huv : u ≠ v := fun h => hu (Or.inr (by simp [h]))
    generalize hΛ : (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B) = Λ at hd
    cases hd with
    | @id R₀ Γ₀ w₀ p =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · rw [Multiset.cons_swap]; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | @botL R₀ Γ₀ w₀ v₀ B₀ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · rw [Multiset.cons_swap]; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ w₀ u₀ _ y _ hser hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hfin : ((LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) (⟨u, A⟩ ::ₘ Γ) v B).labels ∪
          {w₀, u₀}).Finite :=
        (LabeledSequent.mk _ _ _ _).labels_finite.union
          (Set.finite_insert.mpr (Set.finite_singleton u₀))
      rcases hfin.exists_notMem with ⟨z, hz⟩
      have hzΛ : z ∉ (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) (⟨u, A⟩ ::ₘ Γ) v B).labels :=
        fun h => hz (Or.inl h)
      have hzOld : z ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels := by
        rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
        · exact hzΛ (Or.inl (Or.inl (by
            rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
        · rcases Multiset.mem_cons.mp hlf with rfl | hlf
          · exact hzΛ (Or.inl (Or.inl ⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, Or.inl rfl⟩))
          · exact hzΛ (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))
        · exact hzΛ (Or.inr hl)
      have d' := lcalc_mapLabel_inj (Equiv.swap u₀ z).injective d
      have hfix := mapLabel_swap_of_notMem (u := u₀) (z := z) (R := R)
        (Γ := ⟨w, A.dia x⟩ ::ₘ Γ) (v := v)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at d'
      have hfin2 : ((LabeledSequent.mk (⟨Equiv.swap u₀ z w₀, y, z⟩ ::ₘ R)
          (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels ∪ {u, z}).Finite :=
        (LabeledSequent.mk _ _ _ _).labels_finite.union
          (Set.finite_insert.mpr (Set.finite_singleton z))
      rcases hfin2.exists_notMem with ⟨u', hu'⟩
      have hu'Prem : u' ∉ (LabeledSequent.mk (⟨Equiv.swap u₀ z w₀, y, z⟩ ::ₘ R)
          (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels := fun h => hu' (Or.inl h)
      rcases ih h' (Nat.lt_succ_self _) hu'Prem d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      have hz' : z ∉ (LabeledSequent.mk (⟨w, x, u'⟩ ::ₘ R) (⟨u', A⟩ ::ₘ Γ) v B).labels := by
        rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
        · rcases hl with ⟨r, hr, hrt⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · rcases hrt with h1 | h1
            · exact hzΛ (Or.inl (Or.inl ⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, Or.inl h1⟩))
            · exact hu' (Or.inr (Or.inr (by simpa using h1.symm)))
          · exact hzOld (Or.inl (Or.inl ⟨r, hr, hrt⟩))
        · rcases Multiset.mem_cons.mp hlf with rfl | hlf
          · exact hu' (Or.inr (Or.inr rfl))
          · exact hzOld (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))
        · exact hzOld (Or.inr hl)
      have dser : LCalcDerivAt 𝒜 (k + 1) ⟨⟨w, x, u'⟩ ::ₘ R, ⟨u', A⟩ ::ₘ Γ, v, B⟩ :=
        .serD hser hz' dk
      have dswap := lcalc_mapLabel_inj (Equiv.swap u' u).injective dser
      have hu'R : u' ∉ labelsRel R := fun h =>
        hu'Prem (Or.inl (Or.inl (by
          rcases h with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
      have hu'Γ : u' ∉ labelsCtx Γ := fun h =>
        hu'Prem (Or.inl (Or.inr (by
          rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩)))
      have hu'v : u' ≠ v := fun h => hu'Prem (Or.inr (by simp [h]))
      have hwu' : w ≠ u' := fun h =>
        hu'Prem (Or.inl (Or.inr ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hfix2 := mapLabel_swap_of_notMem (u := u') (z := u) (R := R) (Γ := Γ) (v := v)
        hu'R huR hu'Γ huΓ hu'v huv
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hwu' hwu, hfix2.1, hfix2.2.1, hfix2.2.2] at dswap
      exact ⟨k + 1, Nat.succ_le_succ hk, dswap⟩
    | @orL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · rw [Multiset.cons_swap] at d₁ d₂
        have hu' : ∀ C₀, u ∉ (LabeledSequent.mk R
            (⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₀⟩ ::ₘ Γ₁) v B).labels := by
          intro C₀; rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact huR hl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact huΓ ⟨⟨w₀, C₁.or C₂⟩, Multiset.mem_cons_self _ _, rfl⟩
              · exact huΓ ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩
          · exact huv (by simpa using hl)
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) (hu' C₁) d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) (hu' C₂) d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.cons_swap] at dk₁ dk₂ ⊢
        exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ D₁ D₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hu' : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v D₁).labels := hu
      rcases ih h' (Nat.lt_succ_self _) hu' d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ D₂ dk⟩
    | @orR₂ h' _ _ _ D₁ D₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hu' : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v D₂).labels := hu
      rcases ih h' (Nat.lt_succ_self _) hu' d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ D₁ dk⟩
    | @andL h' _ Γ₀ w₀ _ C₁ C₂ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨R, ⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁, v, B⟩ :=
          multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨w, A.dia x⟩ Γ₁ ▸ d
        have hu' : u ∉ (LabeledSequent.mk R
            (⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁) v B).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact huR hl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact huΓ ⟨⟨w₀, C₁.and C₂⟩, Multiset.mem_cons_self _ _, rfl⟩
              · rcases Multiset.mem_cons.mp hlf with rfl | hlf
                · exact huΓ ⟨⟨w₀, C₁.and C₂⟩, Multiset.mem_cons_self _ _, rfl⟩
                · exact huΓ ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩
          · exact huv (by simpa using hl)
        rcases ih h' (Nat.lt_succ_self _) hu' d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨⟨w, x, u⟩ ::ₘ R, ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ₁, v, B⟩ :=
          (multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨u, A⟩ Γ₁).symm ▸ dk
        rw [Multiset.cons_swap]
        exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk'⟩
    | @andR h₁ h₂ _ _ _ D₁ D₂ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hu₁ : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v D₁).labels := hu
      have hu₂ : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v D₂).labels := hu
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) hu₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) hu₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · rw [Multiset.cons_swap] at d₁ d₂
        have hw₀u : u ≠ w₀ := fun h =>
          huΓ ⟨⟨w₀, C₁.imp C₂⟩, Multiset.mem_cons_self _ _, h⟩
        have hu₁ : u ∉ (LabeledSequent.mk R
            (⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₁.imp C₂⟩ ::ₘ Γ₁) w₀ C₁).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact huR hl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · exact huΓ ⟨lf, hlf, rfl⟩
          · exact hw₀u (by simpa using hl)
        have hu₂ : u ∉ (LabeledSequent.mk R
            (⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁) v B).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact huR hl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact hw₀u rfl
              · exact huΓ ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩
          · exact huv (by simpa using hl)
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) hu₁ d₁ with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) hu₂ d₂ with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.cons_swap] at dk₁ dk₂ ⊢
        exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ C₁ C₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rw [Multiset.cons_swap] at d
      have hu' : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ ⟨v, C₁⟩ ::ₘ Γ) v C₂).labels := by
        rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
        · exact huR hl
        · rcases Multiset.mem_cons.mp hlf with rfl | hlf
          · exact hwu rfl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact huv rfl
            · exact huΓ ⟨lf, hlf, rfl⟩
        · exact huv (by simpa using hl)
      rcases ih h' (Nat.lt_succ_self _) hu' d with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w₀ u₀ _ y C₀ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
        have d' := lcalc_mapLabel_inj (Equiv.swap u₀ u).injective d
        have hfix := mapLabel_swap_of_notMem (u := u₀) (z := u) (R := R) (Γ := Γ) (v := v)
          (fun h => hfresh (Or.inl (Or.inl h))) huR
          (fun h => hfresh (Or.inl (Or.inr (by
            rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
          huΓ
          (fun h => hfresh (Or.inr (by simp [h]))) huv
        have hwu₀ : w ≠ u₀ := fun h =>
          hfresh (Or.inl (Or.inr ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
        simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
          labeledFormula_mapLabel_def, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hwu₀ hwu, hfix.1, hfix.2.1, hfix.2.2] at d'
        exact ⟨h', Nat.le_succ _, d'⟩
      · have hfin := (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R)
            (⟨w₀, C₀.dia y⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ₁) v B).labels_finite
        rcases hfin.exists_notMem with ⟨z, hz⟩
        have hzu : z ≠ u := fun h =>
          hz (Or.inl (Or.inr ⟨⟨u, A⟩, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h⟩))
        have hw₀u₀ : w₀ ≠ u₀ := fun h =>
          hfresh (Or.inl (Or.inr ⟨⟨w₀, C₀.dia y⟩, Multiset.mem_cons_self _ _, h.symm⟩))
        have hw₀z : w₀ ≠ z := fun h =>
          hz (Or.inl (Or.inr ⟨⟨w₀, C₀.dia y⟩, Multiset.mem_cons_self _ _, h.symm⟩))
        have hwz : w ≠ z := fun h =>
          hz (Or.inl (Or.inl ⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, Or.inl h.symm⟩))
        have hzOld : z ∉ (LabeledSequent.mk R
            (⟨w₀, C₀.dia y⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ Γ₁) v B).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact hz (Or.inl (Or.inl (by
              rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hw₀z rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact hwz rfl
              · exact hz (Or.inl (Or.inr ⟨lf,
                  Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf), rfl⟩))
          · exact hz (Or.inr hl)
        have d' := lcalc_mapLabel_inj (Equiv.swap u₀ z).injective d
        have hfix := mapLabel_swap_of_notMem (u := u₀) (z := z) (R := R)
          (Γ := ⟨w, A.dia x⟩ ::ₘ Γ₁) (v := v)
          (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
          (fun h => hfresh (Or.inl (Or.inr (by
            rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
          (fun h => hzOld (Or.inl (Or.inr (by
            rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
          (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
        simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
          labeledFormula_mapLabel_def, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hw₀u₀ hw₀z, hfix.1, hfix.2.1, hfix.2.2] at d'
        rw [Multiset.cons_swap] at d'
        have hu' : u ∉ (LabeledSequent.mk (⟨w₀, y, z⟩ ::ₘ R)
            (⟨w, A.dia x⟩ ::ₘ ⟨z, C₀⟩ ::ₘ Γ₁) v B).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · rcases hl with ⟨r, hr, hrt⟩
            rcases Multiset.mem_cons.mp hr with rfl | hr
            · rcases hrt with h1 | h1
              · exact huΓ ⟨⟨w₀, C₀.dia y⟩, Multiset.mem_cons_self _ _, h1⟩
              · exact hzu h1.symm
            · exact huR ⟨r, hr, hrt⟩
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact hzu rfl
              · exact huΓ ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩
          · exact huv (by simpa using hl)
        rcases ih h' (Nat.lt_succ_self _) hu' d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨⟨w₀, y, z⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R, ⟨z, C₀⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ₁, v, B⟩ := by
          simpa [Multiset.cons_swap] using dk
        rw [Multiset.cons_swap]
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaL hz dk'⟩
    | @diaR h' R₀ _ _ u₀ y C₀ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hu' : u ∉ (LabeledSequent.mk (⟨v, y, u₀⟩ ::ₘ R₀)
          (⟨w, A.dia x⟩ ::ₘ Γ) u₀ C₀).labels := by
        rintro ((hl | hl) | hl)
        · exact huR hl
        · exact hu (Or.inl (Or.inr hl))
        · exact huR ⟨⟨v, y, u₀⟩, Multiset.mem_cons_self _ _, Or.inr (by simpa using hl)⟩
      rcases ih h' (Nat.lt_succ_self _) hu' d with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk ⊢
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ _ u₀ y C₀ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hfin := (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) (⟨u, A⟩ ::ₘ Γ) v (C₀.box y)).labels_finite
      rcases hfin.exists_notMem with ⟨z, hz⟩
      have hzu : z ≠ u := fun h =>
        hz (Or.inl (Or.inr ⟨⟨u, A⟩, Multiset.mem_cons_self _ _, h⟩))
      have hvu₀ : v ≠ u₀ := fun h => hfresh (Or.inr (by simp [h]))
      have hvz : v ≠ z := fun h => hz (Or.inr (by simp [h]))
      have hzOld : z ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v (C₀.box y)).labels := by
        rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
        · exact hz (Or.inl (Or.inl (by
            rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
        · rcases Multiset.mem_cons.mp hlf with rfl | hlf
          · exact hz (Or.inl (Or.inl ⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, Or.inl rfl⟩))
          · exact hz (Or.inl (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))
        · exact hz (Or.inr hl)
      have d' := lcalc_mapLabel_inj (Equiv.swap u₀ z).injective d
      have hfix := mapLabel_swap_of_notMem (u := u₀) (z := z) (R := R)
        (Γ := ⟨w, A.dia x⟩ ::ₘ Γ) (v := v)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvu₀ hvz,
        hfix.1, hfix.2.1] at d'
      have hu' : u ∉ (LabeledSequent.mk (⟨v, y, z⟩ ::ₘ R) (⟨w, A.dia x⟩ ::ₘ Γ) z C₀).labels := by
        rintro ((hl | hl) | hl)
        · rcases hl with ⟨r, hr, hrt⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · rcases hrt with h1 | h1
            · exact huv h1
            · exact hzu h1.symm
          · exact huR ⟨r, hr, hrt⟩
        · exact hu (Or.inl (Or.inr hl))
        · exact hzu (Set.mem_singleton_iff.mp hl).symm
      rcases ih h' (Nat.lt_succ_self _) hu' d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR hz dk⟩
    | @boxL h' R₀ Γ₀ w₀ u₀ _ y C₀ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · cases heq
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, y, u₀⟩ ::ₘ R₀, ⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₀.box y⟩ ::ₘ ⟨u₀, C₀⟩ ::ₘ Γ₁, v, B⟩ :=
          multiset_cons3 ⟨w₀, C₀.box y⟩ ⟨u₀, C₀⟩ ⟨w, A.dia x⟩ Γ₁ ▸ d
        have hu' : u ∉ (LabeledSequent.mk (⟨w₀, y, u₀⟩ ::ₘ R₀)
            (⟨w, A.dia x⟩ ::ₘ ⟨w₀, C₀.box y⟩ ::ₘ ⟨u₀, C₀⟩ ::ₘ Γ₁) v B).labels := by
          rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
          · exact huR hl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hwu rfl
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact huΓ ⟨⟨w₀, C₀.box y⟩, Multiset.mem_cons_self _ _, rfl⟩
              · rcases Multiset.mem_cons.mp hlf with rfl | hlf
                · exact huR ⟨⟨w₀, y, u₀⟩, Multiset.mem_cons_self _ _, Or.inr rfl⟩
                · exact huΓ ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩
          · exact huv (by simpa using hl)
        rcases ih h' (Nat.lt_succ_self _) hu' d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨⟨w₀, y, u₀⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R₀,
              ⟨w₀, C₀.box y⟩ ::ₘ ⟨u₀, C₀⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ₁, v, B⟩ := by
          rw [Multiset.cons_swap] at dk
          exact (multiset_cons3 ⟨w₀, C₀.box y⟩ ⟨u₀, C₀⟩ ⟨u, A⟩ Γ₁).symm ▸ dk
        have heqR : ⟨w, x, u⟩ ::ₘ ⟨w₀, y, u₀⟩ ::ₘ R₀ =
            ⟨w₀, y, u₀⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R₀ := Multiset.cons_swap _ _ _
        have heqΓ : ⟨u, A⟩ ::ₘ ⟨w₀, C₀.box y⟩ ::ₘ Γ₁ =
            ⟨w₀, C₀.box y⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ₁ := Multiset.cons_swap _ _ _
        rw [heqR, heqΓ]
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk'⟩
    | @ipaR h' _ R_s _ _ y w₀ u₀ _ _ hipa hchain hsub d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hfin : ((LabeledSequent.mk (⟨w₀, y, u₀⟩ ::ₘ R)
          (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels ∪ {u}).Finite :=
        (LabeledSequent.mk _ _ _ _).labels_finite.union (Set.finite_singleton u)
      rcases hfin.exists_notMem with ⟨u', hu'⟩
      have hu'Prem : u' ∉ (LabeledSequent.mk (⟨w₀, y, u₀⟩ ::ₘ R)
          (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels := fun h => hu' (Or.inl h)
      rcases ih h' (Nat.lt_succ_self _) hu'Prem d with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      have hsub' : ∀ r ∈ R_s, r ∈ ⟨w, x, u'⟩ ::ₘ R :=
        fun r hr => Multiset.mem_cons_of_mem (hsub r hr)
      have dipa : LCalcDerivAt 𝒜 (k + 1) ⟨⟨w, x, u'⟩ ::ₘ R, ⟨u', A⟩ ::ₘ Γ, v, B⟩ :=
        .ipaR hipa hchain hsub' dk
      have dswap := lcalc_mapLabel_inj (Equiv.swap u' u).injective dipa
      have hu'R : u' ∉ labelsRel R := fun h =>
        hu'Prem (Or.inl (Or.inl (by
          rcases h with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
      have hu'Γ : u' ∉ labelsCtx Γ := fun h =>
        hu'Prem (Or.inl (Or.inr (by
          rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩)))
      have hu'v : u' ≠ v := fun h => hu'Prem (Or.inr (by simp [h]))
      have hwu' : w ≠ u' := fun h =>
        hu'Prem (Or.inl (Or.inr ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hfix := mapLabel_swap_of_notMem (u := u') (z := u) (R := R) (Γ := Γ) (v := v)
        hu'R huR hu'Γ huΓ hu'v huv
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hwu' hwu, hfix.1, hfix.2.1, hfix.2.2] at dswap
      exact ⟨k + 1, Nat.succ_le_succ hk, dswap⟩
    | @convR h' R₀ _ w₀ u₀ _ y _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have hu' : u ∉ (LabeledSequent.mk (⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, y, u₀⟩ ::ₘ R₀)
          (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels := by
        rintro ((hl | hl) | hl)
        · rcases hl with ⟨r, hr, hrt⟩
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · rcases hrt with h1 | h1
            · exact huR ⟨⟨w₀, y, u₀⟩, Multiset.mem_cons_self _ _, Or.inr h1⟩
            · exact huR ⟨⟨w₀, y, u₀⟩, Multiset.mem_cons_self _ _, Or.inl h1⟩
          · exact huR ⟨r, hr, hrt⟩
        · exact hu (Or.inl (Or.inr hl))
        · exact hu (Or.inr hl)
      rcases ih h' (Nat.lt_succ_self _) hu' d with ⟨k, hk, dk⟩
      have dk' : LCalcDerivAt 𝒜 k
          ⟨⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, y, u₀⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R₀, ⟨u, A⟩ ::ₘ Γ, v, B⟩ :=
        (multiset_cons3 ⟨u₀, y.conv, w₀⟩ ⟨w₀, y, u₀⟩ ⟨w, x, u⟩ R₀).symm ▸ dk
      rw [Multiset.cons_swap]
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk'⟩

end Papers.arxiv_2210_17139
