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

public import Papers.arxiv_2210_17139.LabeledInvertibility

/-!
# Height-Preserving Contraction for Labeled Sequent Calculi

This module formalizes height-preserving admissibility of relational contraction
$(\mathrm{ctr}_r)$ and formula contraction $(\mathrm{ctr}_f)$ in
$\mathbf{L}_\Sigma(\mathcal{A})$ from Section 3 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms, together with iterated contraction corollaries used in cut-elimination.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_ctrRel_hp_admiss`: Height-preserving admissibility of
  relational contraction $(\mathrm{ctr}_r)$.
* `Papers.arxiv_2210_17139.lcalc_ctrForm_hp_admiss`: Height-preserving admissibility of
  formula contraction $(\mathrm{ctr}_f)$.
* `Papers.arxiv_2210_17139.lcalc_ctrRel_add_admiss`,
  `Papers.arxiv_2210_17139.lcalc_ctrForm_add_admiss`: Iterated contraction of duplicated
  multisets of relational atoms and labeled formulas.

## Source correspondence

* `lem:ctr-admiss` (`body-3.tex:439`) -> `lcalc_ctrRel_hp_admiss`, `lcalc_ctrForm_hp_admiss`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Multiset Case-Splitting Helpers -/

private theorem multiset_cons3 {β : Type*} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private theorem multiset_cons_cons_eq_cons_cases {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ a ::ₘ s = b ::ₘ t) :
    (a = b ∧ a ::ₘ s = t) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hb : b ∈ s := by
      have : b ∈ a ::ₘ a ::ₘ s := h ▸ Multiset.mem_cons_self _ _
      have h1 := (Multiset.mem_cons.mp this).resolve_left (Ne.symm hab)
      exact (Multiset.mem_cons.mp h1).resolve_left (Ne.symm hab)
    rcases Multiset.exists_cons_of_mem hb with ⟨u, rfl⟩
    have h' : b ::ₘ a ::ₘ a ::ₘ u = b ::ₘ t := by
      calc b ::ₘ a ::ₘ a ::ₘ u = a ::ₘ a ::ₘ b ::ₘ u := (multiset_cons3 a a b u).symm
        _ = b ::ₘ t := h
    exact Or.inr ⟨u, rfl, ((Multiset.cons_inj_right _).mp h').symm⟩

private theorem multiset_cons4_swap2 {β : Type*} (a b c d : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ s = c ::ₘ d ::ₘ a ::ₘ b ::ₘ s := by
  rw [multiset_cons3 a b c, Multiset.cons_swap b d, Multiset.cons_swap a d]

private theorem multiset_cons4_mid {β : Type*} (a b c d : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ s = a ::ₘ c ::ₘ b ::ₘ d ::ₘ s := by
  rw [Multiset.cons_swap b c]

/-! ### Height-Preserving Contraction -/

/-- Height-preserving admissibility of relational contraction $(\mathrm{ctr}_r)$ in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_ctrRel_hp_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {r : RelAtom L α} {R : Multiset (RelAtom L α)}
      {Γ : Multiset (LabeledFormula L P α)} {v : L} {A : Formula P α},
      LCalcDerivAt 𝒜 h ⟨r ::ₘ r ::ₘ R, Γ, v, A⟩ → LCalcDerivLe 𝒜 h ⟨r ::ₘ R, Γ, v, A⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro r R Γ v A hd
    have hlbl : (LabeledSequent.mk (r ::ₘ R) Γ v A).labels ⊆
        (LabeledSequent.mk (r ::ₘ r ::ₘ R) Γ v A).labels := by
      rintro z ((⟨a, ha, hat⟩ | hl) | hl)
      · exact Or.inl (Or.inl ⟨a, Multiset.mem_cons_of_mem ha, hat⟩)
      · exact Or.inl (Or.inr hl)
      · exact Or.inr hl
    generalize hΛ : (LabeledSequent.mk (r ::ₘ r ::ₘ R) Γ v A) = Λ at hd
    cases hd with
    | id _ _ _ _ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | botL _ _ _ _ _ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ w₀ u _ x _ hser hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have d' : LCalcDerivAt 𝒜 h' ⟨r ::ₘ r ::ₘ ⟨w₀, x, u⟩ ::ₘ R, Γ, v, A⟩ :=
        (multiset_cons3 r r ⟨w₀, x, u⟩ R).symm ▸ d
      rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser (fun h => hfresh (hlbl h)) dk⟩
    | @orL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
    | @orR₁ h' _ _ _ _ A₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
    | @orR₂ h' _ _ _ A₁ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
    | @andL h' _ _ _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w₀ u _ x C₀ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have d' : LCalcDerivAt 𝒜 h' ⟨r ::ₘ r ::ₘ ⟨w₀, x, u⟩ ::ₘ R, ⟨u, C₀⟩ ::ₘ Γ₀, v, A⟩ :=
        (multiset_cons3 r r ⟨w₀, x, u⟩ R).symm ▸ d
      rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaL (fun h => hfresh (hlbl h)) dk⟩
    | @diaR h' R₀ _ _ u x A₀ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR, rfl, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hR with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
      · have d' : LCalcDerivAt 𝒜 h' ⟨r ::ₘ r ::ₘ ⟨v, x, u⟩ ::ₘ R₁, Γ, u, A₀⟩ :=
          (multiset_cons3 r r ⟨v, x, u⟩ R₁).symm ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.cons_swap] at dk ⊢
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ _ u x C₀ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have d' : LCalcDerivAt 𝒜 h' ⟨r ::ₘ r ::ₘ ⟨v, x, u⟩ ::ₘ R, Γ, u, C₀⟩ :=
        (multiset_cons3 r r ⟨v, x, u⟩ R).symm ▸ d
      rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR (fun h => hfresh (hlbl h)) dk⟩
    | @boxL h' R₀ Γ₀ w₀ u _ x C₀ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR, rfl, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hR with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨r ::ₘ r ::ₘ ⟨w₀, x, u⟩ ::ₘ R₁, ⟨w₀, C₀.box x⟩ ::ₘ ⟨u, C₀⟩ ::ₘ Γ₀, v, A⟩ :=
          (multiset_cons3 r r ⟨w₀, x, u⟩ R₁).symm ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.cons_swap] at dk ⊢
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
    | @ipaR h' _ R_s _ _ x w₀ u₀ _ _ hipa hchain hsub d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have d' : LCalcDerivAt 𝒜 h' ⟨r ::ₘ r ::ₘ ⟨w₀, x, u₀⟩ ::ₘ R, Γ, v, A⟩ :=
        (multiset_cons3 r r ⟨w₀, x, u₀⟩ R).symm ▸ d
      rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      have hsub' : ∀ a ∈ R_s, a ∈ r ::ₘ R := fun a ha => by
        rcases Multiset.mem_cons.mp (hsub a ha) with rfl | h1
        · exact Multiset.mem_cons_self _ _
        · exact h1
      exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa hchain hsub' dk⟩
    | @convR h' R₀ _ w₀ u₀ _ x _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨hR, rfl, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hR with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, x, u₀⟩ ::ₘ ⟨w₀, x, u₀⟩ ::ₘ ⟨u₀, x.conv, w₀⟩ ::ₘ R, Γ, v, A⟩ :=
          (multiset_cons3 ⟨w₀, x, u₀⟩ ⟨w₀, x, u₀⟩ ⟨u₀, x.conv, w₀⟩ R).symm ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.cons_swap] at dk
        exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨r ::ₘ r ::ₘ ⟨u₀, x.conv, w₀⟩ ::ₘ ⟨w₀, x, u₀⟩ ::ₘ R₁, Γ, v, A⟩ :=
          multiset_cons4_swap2 ⟨u₀, x.conv, w₀⟩ ⟨w₀, x, u₀⟩ r r R₁ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨⟨u₀, x.conv, w₀⟩ ::ₘ ⟨w₀, x, u₀⟩ ::ₘ r ::ₘ R₁, Γ, v, A⟩ :=
          (multiset_cons3 ⟨u₀, x.conv, w₀⟩ ⟨w₀, x, u₀⟩ r R₁).symm ▸ dk
        rw [Multiset.cons_swap]
        exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk'⟩

/-- Height-preserving admissibility of formula contraction $(\mathrm{ctr}_f)$ in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_ctrForm_hp_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} :
    ∀ {h : ℕ} {R : Multiset (RelAtom L α)} {lf : LabeledFormula L P α}
      {Γ : Multiset (LabeledFormula L P α)} {u : L} {B : Formula P α},
      LCalcDerivAt 𝒜 h ⟨R, lf ::ₘ lf ::ₘ Γ, u, B⟩ → LCalcDerivLe 𝒜 h ⟨R, lf ::ₘ Γ, u, B⟩ := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R lf Γ u B hd
    have hlbl : (LabeledSequent.mk R (lf ::ₘ Γ) u B).labels ⊆
        (LabeledSequent.mk R (lf ::ₘ lf ::ₘ Γ) u B).labels := by
      rintro z ((hl | ⟨a, ha, rfl⟩) | hl)
      · exact Or.inl (Or.inl hl)
      · exact Or.inl (Or.inr ⟨a, Multiset.mem_cons_of_mem ha, rfl⟩)
      · exact Or.inr hl
    generalize hΛ : (LabeledSequent.mk R (lf ::ₘ lf ::ₘ Γ) u B) = Λ at hd
    cases hd with
    | @id R₀ Γ₀ w₀ p =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
      · rw [Multiset.cons_swap]; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | @botL R₀ Γ₀ w₀ v₀ B₀ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, _⟩ | ⟨Γ₁, rfl, rfl⟩
      · exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
      · rw [Multiset.cons_swap]; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD h' _ _ _ _ _ _ _ hser hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser (fun h => hfresh (hlbl h)) dk⟩
    | @orL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rw [Multiset.cons_swap] at d₁ d₂
        rcases (lcalc_orL_hp_invert d₁).1 with ⟨k₁, hk₁, dk₁⟩
        rcases (lcalc_orL_hp_invert d₂).2 with ⟨k₂, hk₂, dk₂⟩
        rcases ih k₁ (Nat.lt_succ_of_le (hk₁.trans (le_max_left _ _))) dk₁ with ⟨m₁, hm₁, dm₁⟩
        rcases ih k₂ (Nat.lt_succ_of_le (hk₂.trans (le_max_right _ _))) dk₂ with ⟨m₂, hm₂, dm₂⟩
        exact ⟨max m₁ m₂ + 1,
          Nat.succ_le_succ (max_le_max (hm₁.trans hk₁) (hm₂.trans hk₂)), .orL dm₁ dm₂⟩
      · have d₁' : LCalcDerivAt 𝒜 h₁ ⟨R, lf ::ₘ lf ::ₘ ⟨w₀, C₁⟩ ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 lf lf ⟨w₀, C₁⟩ Γ₁).symm ▸ d₁
        have d₂' : LCalcDerivAt 𝒜 h₂ ⟨R, lf ::ₘ lf ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 lf lf ⟨w₀, C₂⟩ Γ₁).symm ▸ d₂
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁' with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂' with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.cons_swap] at dk₁ dk₂ ⊢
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
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨R, ⟨w₀, C₁.and C₂⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ, u, B⟩ :=
          multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨w₀, C₁.and C₂⟩ Γ ▸ d
        rcases lcalc_andL_hp_invert d' with ⟨k₁, hk₁, dk₁⟩
        have dk₁' : LCalcDerivAt 𝒜 k₁
            ⟨R, ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ, u, B⟩ :=
          multiset_cons4_mid ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ Γ ▸ dk₁
        rcases ih k₁ (Nat.lt_succ_of_le hk₁) dk₁' with ⟨k₂, hk₂, dk₂⟩
        have dk₂' : LCalcDerivAt 𝒜 k₂
            ⟨R, ⟨w₀, C₂⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ Γ, u, B⟩ :=
          (multiset_cons3 ⟨w₀, C₂⟩ ⟨w₀, C₂⟩ ⟨w₀, C₁⟩ Γ).symm ▸ dk₂
        rcases ih k₂ (Nat.lt_succ_of_le (hk₂.trans hk₁)) dk₂' with ⟨k₃, hk₃, dk₃⟩
        rw [Multiset.cons_swap] at dk₃
        exact ⟨k₃ + 1, Nat.succ_le_succ (hk₃.trans (hk₂.trans hk₁)), .andL dk₃⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨R, lf ::ₘ lf ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁, u, B⟩ :=
          multiset_cons4_swap2 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ lf lf Γ₁ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨R, ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ lf ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ lf Γ₁).symm ▸ dk
        rw [Multiset.cons_swap]
        exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk'⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
    | @impL h₁ h₂ _ Γ₀ w₀ _ C₁ C₂ _ d₁ d₂ =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁ with ⟨k₁, hk₁, dk₁⟩
        rw [Multiset.cons_swap] at d₂
        rcases lcalc_impL_right_hp_invert d₂ with ⟨k₂, hk₂, dk₂⟩
        rcases ih k₂ (Nat.lt_succ_of_le (hk₂.trans (le_max_right _ _))) dk₂ with ⟨m₂, hm₂, dm₂⟩
        exact ⟨max k₁ m₂ + 1,
          Nat.succ_le_succ (max_le_max hk₁ (hm₂.trans hk₂)), .impL dk₁ dm₂⟩
      · have d₁' : LCalcDerivAt 𝒜 h₁ ⟨R, lf ::ₘ lf ::ₘ ⟨w₀, C₁.imp C₂⟩ ::ₘ Γ₁, w₀, C₁⟩ :=
          (multiset_cons3 lf lf ⟨w₀, C₁.imp C₂⟩ Γ₁).symm ▸ d₁
        have d₂' : LCalcDerivAt 𝒜 h₂ ⟨R, lf ::ₘ lf ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 lf lf ⟨w₀, C₂⟩ Γ₁).symm ▸ d₂
        rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) d₁' with ⟨k₁, hk₁, dk₁⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) d₂' with ⟨k₂, hk₂, dk₂⟩
        rw [Multiset.cons_swap] at dk₁ dk₂ ⊢
        exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
    | @impR h' _ _ _ C₁ C₂ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      have d' : LCalcDerivAt 𝒜 h' ⟨R, lf ::ₘ lf ::ₘ ⟨u, C₁⟩ ::ₘ Γ, u, C₂⟩ :=
        (multiset_cons3 lf lf ⟨u, C₁⟩ Γ).symm ▸ d
      rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL h' _ Γ₀ w₀ v₀ _ x C₀ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · rw [Multiset.cons_swap] at d
        have hfin := (LabeledSequent.mk (⟨w₀, x, v₀⟩ ::ₘ R)
            (⟨w₀, C₀.dia x⟩ ::ₘ ⟨v₀, C₀⟩ ::ₘ Γ) u B).labels_finite
        rcases hfin.exists_notMem with ⟨z, hz⟩
        rcases lcalc_diaL_hp_invert hz d with ⟨k₁, hk₁, dk₁⟩
        rcases lcalc_subst_hp_admiss v₀ z dk₁ with ⟨k₂, hk₂, dk₂⟩
        have hzR : z ∉ labelsRel R := fun h =>
          hz (Or.inl (Or.inl (by
            rcases h with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)))
        have hzΓ : z ∉ labelsCtx Γ := fun h =>
          hz (Or.inl (Or.inr (by
            rcases h with ⟨a, ha, rfl⟩
            exact ⟨a, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha), rfl⟩)))
        have hzw₀ : w₀ ≠ z := fun h =>
          hz (Or.inl (Or.inl ⟨⟨w₀, x, v₀⟩, Multiset.mem_cons_self _ _, Or.inl h.symm⟩))
        have hzv₀ : v₀ ≠ z := fun h =>
          hz (Or.inl (Or.inl ⟨⟨w₀, x, v₀⟩, Multiset.mem_cons_self _ _, Or.inr h.symm⟩))
        have hzu : u ≠ z := fun h => hz (Or.inr (by simp [h]))
        have hRfix : R.map (RelAtom.mapLabel (substLabel v₀ z)) = R :=
          rels_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hzR (h ▸ hy))
        have hΓfix : Γ.map (LabeledFormula.mapLabel (substLabel v₀ z)) = Γ :=
          ctx_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hzΓ (h ▸ hy))
        simp only [labeledSequent_subst_def, labeledSequent_mapLabel_def, Multiset.map_cons,
          relAtom_mapLabel_def, labeledFormula_mapLabel_def, substLabel_self_eq,
          substLabel_ne_eq hzw₀, substLabel_ne_eq hzv₀, substLabel_ne_eq hzu,
          hRfix, hΓfix] at dk₂
        rcases lcalc_ctrRel_hp_admiss dk₂ with ⟨k₃, hk₃, dk₃⟩
        rcases ih k₃ (Nat.lt_succ_of_le (hk₃.trans (hk₂.trans hk₁))) dk₃ with ⟨k₄, hk₄, dk₄⟩
        exact ⟨k₄ + 1, Nat.succ_le_succ (hk₄.trans (hk₃.trans (hk₂.trans hk₁))),
          .diaL (fun h => hfresh (hlbl h)) dk₄⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, x, v₀⟩ ::ₘ R, lf ::ₘ lf ::ₘ ⟨v₀, C₀⟩ ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 lf lf ⟨v₀, C₀⟩ Γ₁).symm ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        rw [Multiset.cons_swap] at dk ⊢
        have hf' : v₀ ∉ (LabeledSequent.mk R (⟨w₀, C₀.dia x⟩ ::ₘ lf ::ₘ Γ₁) u B).labels := by
          intro hl
          have hl1 : v₀ ∈ (LabeledSequent.mk R (lf ::ₘ ⟨w₀, C₀.dia x⟩ ::ₘ Γ₁) u B).labels := by
            simpa [Multiset.cons_swap] using hl
          have hl2 := hlbl hl1
          exact hfresh (by simpa [multiset_cons3] using hl2)
        exact ⟨k + 1, Nat.succ_le_succ hk, .diaL hf' dk⟩
    | @diaR h' _ _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaR dk⟩
    | @boxR h' _ _ _ _ _ _ hfresh d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR (fun h => hfresh (hlbl h)) dk⟩
    | @boxL h' R₀ Γ₀ w₀ v₀ _ x C₀ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
      rcases multiset_cons_cons_eq_cons_cases hΓ with ⟨rfl, rfl⟩ | ⟨Γ₁, rfl, rfl⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, x, v₀⟩ ::ₘ R₀, ⟨w₀, C₀.box x⟩ ::ₘ ⟨w₀, C₀.box x⟩ ::ₘ ⟨v₀, C₀⟩ ::ₘ Γ, u, B⟩ :=
          multiset_cons3 ⟨w₀, C₀.box x⟩ ⟨v₀, C₀⟩ ⟨w₀, C₀.box x⟩ Γ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk⟩
      · have d' : LCalcDerivAt 𝒜 h'
            ⟨⟨w₀, x, v₀⟩ ::ₘ R₀, lf ::ₘ lf ::ₘ ⟨w₀, C₀.box x⟩ ::ₘ ⟨v₀, C₀⟩ ::ₘ Γ₁, u, B⟩ :=
          multiset_cons4_swap2 ⟨w₀, C₀.box x⟩ ⟨v₀, C₀⟩ lf lf Γ₁ ▸ d
        rcases ih h' (Nat.lt_succ_self _) d' with ⟨k, hk, dk⟩
        have dk' : LCalcDerivAt 𝒜 k
            ⟨⟨w₀, x, v₀⟩ ::ₘ R₀, ⟨w₀, C₀.box x⟩ ::ₘ ⟨v₀, C₀⟩ ::ₘ lf ::ₘ Γ₁, u, B⟩ :=
          (multiset_cons3 ⟨w₀, C₀.box x⟩ ⟨v₀, C₀⟩ lf Γ₁).symm ▸ dk
        rw [Multiset.cons_swap]
        exact ⟨k + 1, Nat.succ_le_succ hk, .boxL dk'⟩
    | @ipaR h' _ _ _ _ _ _ _ _ _ hipa hchain hsub d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .ipaR hipa hchain hsub dk⟩
    | @convR h' _ _ _ _ _ _ _ d =>
      rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih h' (Nat.lt_succ_self _) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .convR dk⟩

/-! ### Iterated Contraction Corollaries -/

/-- Iterated relational contraction: contracting a duplicated multiset `R` of relational atoms. -/
theorem lcalc_ctrRel_add_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) :
    ∀ {R₀ : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v : L} {A : Formula P α},
      LCalcDeriv 𝒜 ⟨R + R + R₀, Γ, v, A⟩ → LCalcDeriv 𝒜 ⟨R + R₀, Γ, v, A⟩ := by
  induction R using Multiset.induction_on with
  | empty => intro R₀ Γ v A hd; simpa using hd
  | cons r R ih =>
    intro R₀ Γ v A ⟨h, hd⟩
    have hd' : LCalcDerivAt 𝒜 h ⟨r ::ₘ r ::ₘ (R + R + R₀), Γ, v, A⟩ := by
      have heq : (r ::ₘ R) + (r ::ₘ R) + R₀ = r ::ₘ r ::ₘ (R + R + R₀) := by
        simp [Multiset.cons_add, Multiset.add_cons]
      exact heq ▸ hd
    rcases lcalc_ctrRel_hp_admiss hd' with ⟨k, _, dk⟩
    have dk' : LCalcDeriv 𝒜 ⟨R + R + (r ::ₘ R₀), Γ, v, A⟩ :=
      ⟨k, by
        have heq : r ::ₘ (R + R + R₀) = R + R + (r ::ₘ R₀) := by simp [Multiset.add_cons]
        exact heq ▸ dk⟩
    rcases ih dk' with ⟨m, dm⟩
    exact ⟨m, by
      have heq : R + (r ::ₘ R₀) = (r ::ₘ R) + R₀ := by
        simp [Multiset.add_cons, Multiset.cons_add]
      exact heq ▸ dm⟩

/-- Iterated formula contraction: contracting a duplicated multiset `Γ` of labeled formulas. -/
theorem lcalc_ctrForm_add_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (Γ : Multiset (LabeledFormula L P α)) :
    ∀ {R : Multiset (RelAtom L α)} {Γ₀ : Multiset (LabeledFormula L P α)}
      {v : L} {A : Formula P α},
      LCalcDeriv 𝒜 ⟨R, Γ + Γ + Γ₀, v, A⟩ → LCalcDeriv 𝒜 ⟨R, Γ + Γ₀, v, A⟩ := by
  induction Γ using Multiset.induction_on with
  | empty => intro R Γ₀ v A hd; simpa using hd
  | cons lf Γ ih =>
    intro R Γ₀ v A ⟨h, hd⟩
    have hd' : LCalcDerivAt 𝒜 h ⟨R, lf ::ₘ lf ::ₘ (Γ + Γ + Γ₀), v, A⟩ := by
      have heq : (lf ::ₘ Γ) + (lf ::ₘ Γ) + Γ₀ = lf ::ₘ lf ::ₘ (Γ + Γ + Γ₀) := by
        simp [Multiset.cons_add, Multiset.add_cons]
      exact heq ▸ hd
    rcases lcalc_ctrForm_hp_admiss hd' with ⟨k, _, dk⟩
    have dk' : LCalcDeriv 𝒜 ⟨R, Γ + Γ + (lf ::ₘ Γ₀), v, A⟩ :=
      ⟨k, by
        have heq : lf ::ₘ (Γ + Γ + Γ₀) = Γ + Γ + (lf ::ₘ Γ₀) := by simp [Multiset.add_cons]
        exact heq ▸ dk⟩
    rcases ih dk' with ⟨m, dm⟩
    exact ⟨m, by
      have heq : Γ + (lf ::ₘ Γ₀) = (lf ::ₘ Γ) + Γ₀ := by
        simp [Multiset.add_cons, Multiset.cons_add]
      exact heq ▸ dm⟩

end Papers.arxiv_2210_17139
