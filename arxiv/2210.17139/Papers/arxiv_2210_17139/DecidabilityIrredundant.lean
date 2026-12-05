module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilityLemma3

/-!
# Irredundant Derivations, Appendix Lemma 3(2), and Height Bound

This module defines irredundant bounded derivations (`app-decid-proof.tex:77`), proves Appendix
Lemma 3(2) (`app-decid-proof.tex:85`), establishes the computable branch-height upper bound from
Appendix Lemma 2, and provides canonical fresh-label alpha-renaming preserving irredundancy and
height for Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural
Refinement"* (`arXiv:2210.17139v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.IrredundantDerivUnder`, `Papers.arxiv_2210_17139.IrredundantDeriv`:
  Irredundant bounded derivations (`app-decid-proof.tex:77`), in which no sequent $\Lambda_a$
  occurs strictly above a sequent $\Lambda_b$ with $\Lambda_a \preceq \Lambda_b$.
* `Papers.arxiv_2210_17139.rcalcDeriv_of_irredundantDerivUnder`: Soundness back to
  $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.exists_irredundantDerivUnder_of_boundedDerivAt`,
  `Papers.arxiv_2210_17139.exists_irredundantDeriv_of_rcalcDeriv`: Appendix Lemma 3(2)
  (`app-decid-proof.tex:85`).
* `Papers.arxiv_2210_17139.irredundantDerivUnder_height_bound`,
  `Papers.arxiv_2210_17139.irredundantDeriv_height_lt`: Branch-height upper bound via Appendix
  Lemma 2.
* `Papers.arxiv_2210_17139.irredundantDerivUnder_swap_nonbase`: Swapping non-base labels
  preserves irredundancy and height (used to fix fresh-label choices in proof search).

## Source correspondence

* Irredundant derivations (`app-decid-proof.tex:77`) -> `IrredundantDerivUnder`, `IrredundantDeriv`
* Appendix Lemma 3(2) (`app-decid-proof.tex:85`) -> `exists_irredundantDeriv_of_rcalcDeriv`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-- An *irredundant bounded derivation* of `Λ` relative to `Λ₀` under an ancestor list `anc` of
strictly lower sequents on the branch: every sequent in the derivation is bounded relative to `Λ₀`
and satisfies `∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ Λ Λ'`. Indexed by branch height `h`. -/
inductive IrredundantDerivUnder {L P α : Type*} [DecidableEq L] (𝒜 : Set (AxiomSchema α))
    (Λ₀ : LabeledSequent L P α) :
    List (LabeledSequent L P α) → ℕ → LabeledSequent L P α → Prop
  | id {anc : List (LabeledSequent L P α)} (R : Multiset (RelAtom L α))
      (Γ : Multiset (LabeledFormula L P α)) (w₀ : L) (p : P)
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ anc 0 ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩
  | botL {anc : List (LabeledSequent L P α)} (R : Multiset (RelAtom L α))
      (Γ : Multiset (LabeledFormula L P α)) (w₀ u₀ : L) (A : Formula P α)
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ anc 0 ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩
  | serD {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, v₀, A⟩ Λ')
      (hser : AxiomSchema.ser x ∈ 𝒜) (hfresh : u₀ ∉ (LabeledSequent.mk R Γ v₀ A).labels) :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, v₀, A⟩ :: anc) h ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, v₀, A⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, v₀, A⟩
  | orL {anc : List (LabeledSequent L P α)} {h₁ h₂ : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩ :: anc) h₁
        ⟨R, ⟨w₀, A⟩ ::ₘ Γ, u₀, C⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩ :: anc) h₂
        ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (max h₁ h₂ + 1) ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩
  | orR₁ {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A₁ : Formula P α} (A₂ : Formula P α)
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A₁.or A₂⟩ :: anc) h ⟨R, Γ, w₀, A₁⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | orR₂ {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} (A₁ : Formula P α) {A₂ : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A₁.or A₂⟩ :: anc) h ⟨R, Γ, w₀, A₂⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | andL {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩ :: anc) h
        ⟨R, ⟨w₀, A⟩ ::ₘ ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩
  | andR {anc : List (LabeledSequent L P α)} {h₁ h₂ : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.and B⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A.and B⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A.and B⟩ :: anc) h₁ ⟨R, Γ, w₀, A⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A.and B⟩ :: anc) h₂ ⟨R, Γ, w₀, B⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (max h₁ h₂ + 1) ⟨R, Γ, w₀, A.and B⟩
  | impL {anc : List (LabeledSequent L P α)} {h₁ h₂ : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩ :: anc) h₁
        ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, w₀, A⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩ :: anc) h₂
        ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (max h₁ h₂ + 1) ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩
  | impR {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.imp B⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A.imp B⟩ Λ') :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A.imp B⟩ :: anc) h ⟨R, ⟨w₀, A⟩ ::ₘ Γ, w₀, B⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, w₀, A.imp B⟩
  | diaL {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩ Λ')
      (hfresh : u₀ ∉ (LabeledSequent.mk R (⟨w₀, A.dia x⟩ ::ₘ Γ) v₀ B).labels) :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩ :: anc) h
        ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩
  | boxR {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.box x⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A.box x⟩ Λ')
      (hfresh : u₀ ∉ (LabeledSequent.mk R Γ w₀ (A.box x)).labels) :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A.box x⟩ :: anc) h ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, u₀, A⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, w₀, A.box x⟩
  | propDia {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.dia x⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, Γ, w₀, A.dia x⟩ Λ')
      (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, Γ, w₀, A.dia x⟩ :: anc) h ⟨R, Γ, u₀, A⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, Γ, w₀, A.dia x⟩
  | propBox {anc : List (LabeledSequent L P α)} {h : ℕ}
      {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩)
      (hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩ Λ')
      (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      IrredundantDerivUnder 𝒜 Λ₀ (⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩ :: anc) h
        ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      IrredundantDerivUnder 𝒜 Λ₀ anc (h + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩

/-- An irredundant derivation of `Λ₀` (with empty initial ancestor list). -/
def IrredundantDeriv {L P α : Type*} [DecidableEq L] (𝒜 : Set (AxiomSchema α))
    (Λ₀ : LabeledSequent L P α) : Prop :=
  ∃ h, IrredundantDerivUnder 𝒜 Λ₀ [] h Λ₀

/-- Every irredundant derivation yields a derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDeriv_of_irredundantDerivUnder {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {anc : List (LabeledSequent L P α)}
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : IrredundantDerivUnder 𝒜 Λ₀ anc h Λ) :
    RCalcDeriv 𝒜 Λ := by
  induction hd with
  | id R Γ w₀ p _ _ => exact ⟨0, .id R Γ w₀ p⟩
  | botL R Γ w₀ u₀ A _ _ => exact ⟨0, .botL R Γ w₀ u₀ A⟩
  | serD _ _ hser hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .serD hser hfresh dk⟩
  | orL _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .orL d₁ d₂⟩
  | orR₁ A₂ _ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₁ A₂ dk⟩
  | orR₂ A₁ _ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₂ A₁ dk⟩
  | andL _ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .andL dk⟩
  | andR _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .andR d₁ d₂⟩
  | impL _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .impL d₁ d₂⟩
  | impR _ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .impR dk⟩
  | diaL _ _ hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .diaL hfresh dk⟩
  | boxR _ _ hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .boxR hfresh dk⟩
  | propDia _ _ hpath _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .propDia hpath dk⟩
  | propBox _ _ hpath _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .propBox hpath dk⟩

/-- Given a bounded derivation of `Λ` relative to `Λ₀` under an ancestor list `anc` whose members
have no bounded derivation of size `≤ n`, `Λ` admits an irredundant derivation under `anc`. -/
theorem exists_irredundantDerivUnder_of_boundedDerivAt {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} :
    ∀ (n : ℕ) (anc : List (LabeledSequent L P α)) (Λ : LabeledSequent L P α),
      (∀ Λ' ∈ anc, IsBoundedSeq Λ₀ Λ' ∧ ∀ m ≤ n, ¬ BoundedDerivAt 𝒜 Λ₀ m Λ') →
      BoundedDerivAt 𝒜 Λ₀ n Λ →
      ∃ h, IrredundantDerivUnder 𝒜 Λ₀ anc h Λ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro anc Λ hanc hd
    classical
    have hex : ∃ m, BoundedDerivAt 𝒜 Λ₀ m Λ := ⟨n, hd⟩
    let m := Nat.find hex
    have hm_le : m ≤ n := Nat.find_min' hex hd
    have hdm : BoundedDerivAt 𝒜 Λ₀ m Λ := Nat.find_spec hex
    have hmin : ∀ k < m, ¬ BoundedDerivAt 𝒜 Λ₀ k Λ := fun k hk => Nat.find_min hex hk
    have hirr : ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ Λ Λ' := by
      intro Λ' hΛ' hle
      rcases boundedDerivAt_of_boundedLe m hle (hanc Λ' hΛ').1 hdm with ⟨k, hk, dk⟩
      exact (hanc Λ' hΛ').2 k (le_trans hk hm_le) dk
    have hanc_ext : ∀ {k : ℕ}, k < m →
        ∀ Λ' ∈ (Λ :: anc), IsBoundedSeq Λ₀ Λ' ∧ ∀ j ≤ k, ¬ BoundedDerivAt 𝒜 Λ₀ j Λ' := by
      intro k hk Λ' hΛ'
      rcases List.mem_cons.mp hΛ' with rfl | hΛ''
      · exact ⟨isBoundedSeq_of_boundedDerivAt hdm, fun j hj => hmin j (lt_of_le_of_lt hj hk)⟩
      · exact ⟨(hanc Λ' hΛ'').1, fun j hj =>
          (hanc Λ' hΛ'').2 j (le_trans hj (le_trans (le_of_lt hk) hm_le))⟩
    generalize hm_eq : m = m' at hdm
    cases hdm with
    | leaf _ h => exact False.elim h
    | id R Γ w₀ p hb => exact ⟨0, .id R Γ w₀ p hb hirr⟩
    | botL R Γ w₀ u₀ A hb => exact ⟨0, .botL R Γ w₀ u₀ A hb hirr⟩
    | @serD k _ _ _ _ _ _ _ hb hser hfresh d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .serD hb hirr hser hfresh dh⟩
    | @orL k₁ k₂ _ _ _ _ _ _ _ hb d₁ d₂ =>
      rcases ih k₁ (by omega) _ _ (hanc_ext (by omega)) d₁ with ⟨h₁, dh₁⟩
      rcases ih k₂ (by omega) _ _ (hanc_ext (by omega)) d₂ with ⟨h₂, dh₂⟩
      exact ⟨max h₁ h₂ + 1, .orL hb hirr dh₁ dh₂⟩
    | @orR₁ k _ _ _ _ A₂ hb d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .orR₁ A₂ hb hirr dh⟩
    | @orR₂ k _ _ _ A₁ _ hb d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .orR₂ A₁ hb hirr dh⟩
    | @andL k _ _ _ _ _ _ _ hb d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .andL hb hirr dh⟩
    | @andR k₁ k₂ _ _ _ _ _ hb d₁ d₂ =>
      rcases ih k₁ (by omega) _ _ (hanc_ext (by omega)) d₁ with ⟨h₁, dh₁⟩
      rcases ih k₂ (by omega) _ _ (hanc_ext (by omega)) d₂ with ⟨h₂, dh₂⟩
      exact ⟨max h₁ h₂ + 1, .andR hb hirr dh₁ dh₂⟩
    | @impL k₁ k₂ _ _ _ _ _ _ _ hb d₁ d₂ =>
      rcases ih k₁ (by omega) _ _ (hanc_ext (by omega)) d₁ with ⟨h₁, dh₁⟩
      rcases ih k₂ (by omega) _ _ (hanc_ext (by omega)) d₂ with ⟨h₂, dh₂⟩
      exact ⟨max h₁ h₂ + 1, .impL hb hirr dh₁ dh₂⟩
    | @impR k _ _ _ _ _ hb d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .impR hb hirr dh⟩
    | @diaL k _ _ _ _ _ _ _ _ hb hfresh d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .diaL hb hirr hfresh dh⟩
    | @boxR k _ _ _ _ _ _ hb hfresh d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .boxR hb hirr hfresh dh⟩
    | @propDia k _ _ _ _ _ _ hb hp d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .propDia hb hirr hp dh⟩
    | @propBox k _ _ _ _ _ _ _ _ hb hp d' =>
      rcases ih k (by omega) _ _ (hanc_ext (by omega)) d' with ⟨h, dh⟩
      exact ⟨h + 1, .propBox hb hirr hp dh⟩

/-- In a simple intuitionistic grammar logic, every $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivable
sequent $\Lambda_0$ admits an irredundant bounded derivation. -/
theorem exists_irredundantDeriv_of_rcalcDeriv {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} (hS : IsSimpleGrammarLogic 𝒜) {Λ₀ : LabeledSequent L P α}
    (hd : RCalcDeriv 𝒜 Λ₀) : IrredundantDeriv 𝒜 Λ₀ := by
  rcases exists_boundedDeriv_of_rcalcDeriv hS hd with ⟨n, dn⟩
  exact exists_irredundantDerivUnder_of_boundedDerivAt n [] Λ₀ (fun _ h => nomatch h) dn

/-- Exact computable height bound for irredundant derivations: if `anc` is a pairwise non-redundant
ancestor list of bounded sequents (newer first: `i < j → ¬ BoundedLe Λ₀ anc[i] anc[j]`), then any
`IrredundantDerivUnder 𝒜 Λ₀ anc h Λ` satisfies
`anc.length + h < boundedCodeCardBound Λ₀ (card α + card α)`. -/
theorem irredundantDerivUnder_height_bound {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] [Fintype α] {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α}
    {anc : List (LabeledSequent L P α)} {h : ℕ} {Λ : LabeledSequent L P α}
    (hd : IrredundantDerivUnder 𝒜 Λ₀ anc h Λ) :
    (∀ x ∈ anc, IsBoundedSeq Λ₀ x) →
    (∀ (i j : Fin anc.length), i < j → ¬ BoundedLe Λ₀ (anc.get i) (anc.get j)) →
    anc.length + h < boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α) := by
  have hcons_inv : ∀ (L_cur : LabeledSequent L P α) (l : List (LabeledSequent L P α)),
      IsBoundedSeq Λ₀ L_cur → (∀ x ∈ l, IsBoundedSeq Λ₀ x) →
      (∀ x ∈ l, ¬ BoundedLe Λ₀ L_cur x) →
      (∀ (i j : Fin l.length), i < j → ¬ BoundedLe Λ₀ (l.get i) (l.get j)) →
      (∀ x ∈ L_cur :: l, IsBoundedSeq Λ₀ x) ∧
      (∀ (i j : Fin (L_cur :: l).length), i < j →
        ¬ BoundedLe Λ₀ ((L_cur :: l).get i) ((L_cur :: l).get j)) := by
    intro L_cur l hLb hlb hirr hpair
    refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hLb) (hlb x), ?_⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.lt_irrefl 0 hij)
      | succ j' => exact hirr (l.get j') (List.get_mem l j')
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j' => exact hpair i' j' (Nat.succ_lt_succ_iff.mp hij)
  have hbase : ∀ (L_cur : LabeledSequent L P α) (l : List (LabeledSequent L P α)),
      IsBoundedSeq Λ₀ L_cur → (∀ x ∈ l, IsBoundedSeq Λ₀ x) →
      (∀ x ∈ l, ¬ BoundedLe Λ₀ L_cur x) →
      (∀ (i j : Fin l.length), i < j → ¬ BoundedLe Λ₀ (l.get i) (l.get j)) →
      l.length < boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α) := by
    intro L_cur l hLb hlb hirr hpair
    by_contra hnot
    push Not at hnot
    have hinv := hcons_inv L_cur l hLb hlb hirr hpair
    let seq : Fin (L_cur :: l).length → {Λ' : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ'} :=
      fun i => ⟨(L_cur :: l).get i, hinv.1 _ (List.get_mem _ i)⟩
    have hgt : boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α) < (L_cur :: l).length := by
      simp only [List.length_cons]; omega
    rcases exists_boundedEquiv_of_length_gt Λ₀ hgt seq with ⟨i, j, hij, heq⟩
    exact hinv.2 i j hij heq.1
  induction hd with
  | id _ _ _ _ hb hirr => intro hlb hpair; exact hbase _ _ hb hlb hirr hpair
  | botL _ _ _ _ _ hb hirr => intro hlb hpair; exact hbase _ _ hb hlb hirr hpair
  | serD hb hirr _ _ _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | orL hb hirr _ _ ih₁ ih₂ =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have h1 := ih₁ hb' hp'; have h2 := ih₂ hb' hp'; simp only [List.length_cons] at h1 h2; omega
  | orR₁ _ hb hirr _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | orR₂ _ hb hirr _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | andL hb hirr _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | andR hb hirr _ _ ih₁ ih₂ =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have h1 := ih₁ hb' hp'; have h2 := ih₂ hb' hp'; simp only [List.length_cons] at h1 h2; omega
  | impL hb hirr _ _ ih₁ ih₂ =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have h1 := ih₁ hb' hp'; have h2 := ih₂ hb' hp'; simp only [List.length_cons] at h1 h2; omega
  | impR hb hirr _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | diaL hb hirr _ _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | boxR hb hirr _ _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | propDia hb hirr _ _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega
  | propBox hb hirr _ _ ih =>
    intro hlb hpair
    rcases hcons_inv _ _ hb hlb hirr hpair with ⟨hb', hp'⟩
    have := ih hb' hp'; simp only [List.length_cons] at this; omega

/-- Every irredundant derivation of `Λ₀` has height strictly less than
`boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α)`. -/
theorem irredundantDeriv_height_lt {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    [Fintype α] {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {h : ℕ}
    (hd : IrredundantDerivUnder 𝒜 Λ₀ [] h Λ₀) :
    h < boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α) := by
  simpa using irredundantDerivUnder_height_bound hd (fun _ h => nomatch h) (fun i => Fin.elim0 i)

/-- Height-preserving swap of two non-base labels on `IrredundantDerivUnder`, keeping the ancestor
list `anc` unchanged (since non-base label swapping is a $\cong$-isomorphism!). -/
theorem irredundantDerivUnder_swap_nonbase {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {a b : L}
    (ha : a ∉ Λ₀.labels) (hb : b ∉ Λ₀.labels) :
    ∀ {anc : List (LabeledSequent L P α)} {h : ℕ} {Λ : LabeledSequent L P α},
      IrredundantDerivUnder 𝒜 Λ₀ anc h Λ →
      IrredundantDerivUnder 𝒜 Λ₀ anc h (Λ.mapLabel (Equiv.swap a b)) := by
  let σ : L ≃ L := Equiv.swap a b
  have hfix₀ : ∀ z ∈ Λ₀.labels, σ z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hz)) (fun h => hb (h ▸ hz))
  have hfix₀_symm : ∀ z ∈ Λ₀.labels, σ.symm z = z := fun z hz => by
    rw [Equiv.symm_apply_eq]; exact (hfix₀ z hz).symm
  have hle_fwd : ∀ Λ₁ : LabeledSequent L P α, BoundedLe Λ₀ Λ₁ (Λ₁.mapLabel σ) := by
    intro Λ₁
    exact ⟨rfl, σ, hfix₀, fun u B h => Multiset.mem_map_of_mem _ h, rfl,
      fun r hr => Multiset.mem_map_of_mem _ hr⟩
  have hle_bwd : ∀ Λ₁ : LabeledSequent L P α, BoundedLe Λ₀ (Λ₁.mapLabel σ) Λ₁ := by
    intro Λ₁
    refine ⟨rfl, σ.symm, hfix₀_symm, ?_, by simp [labeledSequent_mapLabel_def], ?_⟩
    · intro u B h
      rw [labeledSequent_mapLabel_def] at h
      rcases Multiset.mem_map.mp h with ⟨⟨z, C⟩, hz, heq⟩
      simp only [labeledFormula_mapLabel_def, LabeledFormula.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simpa using hz
    · intro r hr
      rw [labeledSequent_mapLabel_def] at hr
      rcases Multiset.mem_map.mp hr with ⟨⟨s, c, t⟩, hr', rfl⟩
      simpa [relAtom_mapLabel_def] using hr'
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
          rw [Equiv.apply_symm_apply] at h1; exact h1 ▸ hz
      · intro z; rfl
    | @cons r steps hv' hsrc htgt ih =>
      rcases ih with ⟨E', hrels', hlbl', hdep'⟩
      have hsrc' : σ r.src ∈ E'.labels := by rw [hlbl']; simpa [RelExt.labels_def] using hsrc
      have htgt' : σ r.tgt ∉ E'.labels := fun h => by
        have h1 := (hlbl' (σ r.tgt)).mp h; simp only [Equiv.symm_apply_apply] at h1; exact htgt h1
      refine ⟨E'.snoc (σ r.src) r.char (σ r.tgt) hsrc' htgt', ?_, ?_, ?_⟩
      · change ⟨σ r.src, r.char, σ r.tgt⟩ ::ₘ E'.rels =
          (r ::ₘ extRels Λ₀ steps).map (RelAtom.mapLabel σ)
        rw [Multiset.map_cons, hrels']; cases r; rfl
      · intro z
        change z ∈ insert (σ r.tgt) E'.labels ↔ σ.symm z ∈ insert r.tgt (extLabels Λ₀ steps)
        simp only [Set.mem_insert_iff]
        exact ⟨fun h => h.elim (fun h => Or.inl (h ▸ Equiv.symm_apply_apply σ r.tgt))
            (fun hz => Or.inr ((hlbl' z).mp hz)),
          fun h => h.elim (fun h => Or.inl ((Equiv.symm_apply_eq σ).mp h))
            (fun hz => Or.inr ((hlbl' z).mpr hz))⟩
      · intro z
        by_cases hzt : z = σ r.tgt
        · subst hzt; rw [E'.depth_snoc_self, hdep' (σ r.src)]; simp [RelExt.depth_def]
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
  have hirr_map : ∀ {anc : List (LabeledSequent L P α)} {Λ : LabeledSequent L P α},
      (∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ Λ Λ') →
      ∀ Λ' ∈ anc, ¬ BoundedLe Λ₀ (Λ.mapLabel σ) Λ' := by
    intro anc Λ hirr Λ' hΛ' hle
    exact hirr Λ' hΛ' (boundedLe_trans (hle_fwd Λ) hle)
  have hcons_sub : ∀ {anc₁ anc₂ : List (LabeledSequent L P α)} (Λ₁ : LabeledSequent L P α),
      (∀ Λ₂ ∈ anc₂, ∃ Λ₃ ∈ anc₁, BoundedLe Λ₀ Λ₂ Λ₃) →
      ∀ Λ₂ ∈ Λ₁ :: anc₂, ∃ Λ₃ ∈ Λ₁ :: anc₁, BoundedLe Λ₀ Λ₂ Λ₃ := by
    intro anc₁ anc₂ Λ₁ hsub x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨x, List.mem_cons_self, boundedLe_refl Λ₀ x⟩
    · rcases hsub x hx' with ⟨y, hy, hxy⟩
      exact ⟨y, List.mem_cons_of_mem Λ₁ hy, hxy⟩
  have hirr_sub : ∀ {anc₁ anc₂ : List (LabeledSequent L P α)} {Λ : LabeledSequent L P α},
      (∀ Λ₂ ∈ anc₂, ∃ Λ₁ ∈ anc₁, BoundedLe Λ₀ Λ₂ Λ₁) →
      (∀ Λ₁ ∈ anc₁, ¬ BoundedLe Λ₀ Λ Λ₁) →
      ∀ Λ₂ ∈ anc₂, ¬ BoundedLe Λ₀ Λ Λ₂ := by
    intro anc₁ anc₂ Λ hsub hirr Λ₂ hΛ₂ hle
    rcases hsub Λ₂ hΛ₂ with ⟨Λ₁, hΛ₁, h21⟩
    exact hirr Λ₁ hΛ₁ (boundedLe_trans hle h21)
  have hanc_replace : ∀ {anc₁ anc₂ : List (LabeledSequent L P α)} {h : ℕ}
      {Λ : LabeledSequent L P α},
      (∀ Λ₂ ∈ anc₂, ∃ Λ₁ ∈ anc₁, BoundedLe Λ₀ Λ₂ Λ₁) →
      IrredundantDerivUnder 𝒜 Λ₀ anc₁ h Λ → IrredundantDerivUnder 𝒜 Λ₀ anc₂ h Λ := by
    intro anc₁ anc₂ h Λ hsub hd
    induction hd generalizing anc₂ with
    | id R Γ w₀ p hb hirr => exact .id R Γ w₀ p hb (hirr_sub hsub hirr)
    | botL R Γ w₀ u₀ A hb hirr => exact .botL R Γ w₀ u₀ A hb (hirr_sub hsub hirr)
    | serD hb hirr hser hfresh _ ih =>
      exact .serD hb (hirr_sub hsub hirr) hser hfresh (ih (hcons_sub _ hsub))
    | orL hb hirr _ _ ih₁ ih₂ =>
      exact .orL hb (hirr_sub hsub hirr) (ih₁ (hcons_sub _ hsub)) (ih₂ (hcons_sub _ hsub))
    | orR₁ A₂ hb hirr _ ih =>
      exact .orR₁ A₂ hb (hirr_sub hsub hirr) (ih (hcons_sub _ hsub))
    | orR₂ A₁ hb hirr _ ih =>
      exact .orR₂ A₁ hb (hirr_sub hsub hirr) (ih (hcons_sub _ hsub))
    | andL hb hirr _ ih =>
      exact .andL hb (hirr_sub hsub hirr) (ih (hcons_sub _ hsub))
    | andR hb hirr _ _ ih₁ ih₂ =>
      exact .andR hb (hirr_sub hsub hirr) (ih₁ (hcons_sub _ hsub)) (ih₂ (hcons_sub _ hsub))
    | impL hb hirr _ _ ih₁ ih₂ =>
      exact .impL hb (hirr_sub hsub hirr) (ih₁ (hcons_sub _ hsub)) (ih₂ (hcons_sub _ hsub))
    | impR hb hirr _ ih =>
      exact .impR hb (hirr_sub hsub hirr) (ih (hcons_sub _ hsub))
    | diaL hb hirr hfresh _ ih =>
      exact .diaL hb (hirr_sub hsub hirr) hfresh (ih (hcons_sub _ hsub))
    | boxR hb hirr hfresh _ ih =>
      exact .boxR hb (hirr_sub hsub hirr) hfresh (ih (hcons_sub _ hsub))
    | propDia hb hirr hp _ ih =>
      exact .propDia hb (hirr_sub hsub hirr) hp (ih (hcons_sub _ hsub))
    | propBox hb hirr hp _ ih =>
      exact .propBox hb (hirr_sub hsub hirr) hp (ih (hcons_sub _ hsub))
  have hanc_swap : ∀ {anc : List (LabeledSequent L P α)} {h : ℕ} {Λ₁ Λ₂ : LabeledSequent L P α},
      IrredundantDerivUnder 𝒜 Λ₀ (Λ₁ :: anc) h Λ₂ →
      IrredundantDerivUnder 𝒜 Λ₀ (Λ₁.mapLabel σ :: anc) h Λ₂ := by
    intro anc h Λ₁ Λ₂ hd
    refine hanc_replace (fun x hx => ?_) hd
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨Λ₁, List.mem_cons_self, hle_bwd Λ₁⟩
    · exact ⟨x, List.mem_cons_of_mem Λ₁ hx', boundedLe_refl Λ₀ x⟩
  intro anc h Λ hd
  induction hd with
  | id _ _ _ _ hb hirr =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.id _ _ _ _
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
  | botL _ _ _ _ _ hb hirr =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.botL _ _ _ _ _
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
  | serD hb hirr hser hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      IrredundantDerivUnder.serD (hmap_bd hb) (hirr_map hirr) hser (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using hanc_swap ih)
  | orL hb hirr _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.orL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih₁)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih₂)
  | orR₁ A₂ hb hirr _ ih =>
    exact .orR₁ A₂ (hmap_bd hb) (hirr_map hirr) (hanc_swap ih)
  | orR₂ A₁ hb hirr _ ih =>
    exact .orR₂ A₁ (hmap_bd hb) (hirr_map hirr) (hanc_swap ih)
  | andL hb hirr _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.andL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih)
  | andR hb hirr _ _ ih₁ ih₂ =>
    exact .andR (hmap_bd hb) (hirr_map hirr) (hanc_swap ih₁) (hanc_swap ih₂)
  | impL hb hirr _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.impL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih₁)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih₂)
  | impR hb hirr _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.impR (hmap_bd hb) (hirr_map hirr)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih)
  | @diaL _ _ R Γ w₁ u₁ v₁ x A B hb hirr hfresh _ ih =>
    have hf' : σ u₁ ∉ (LabeledSequent.mk (R.map (RelAtom.mapLabel σ))
        (⟨σ w₁, A.dia x⟩ ::ₘ Γ.map (LabeledFormula.mapLabel σ)) (σ v₁) B).labels := by
      simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using
        hfresh_map hfresh
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.diaL
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
        hf'
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def,
          labeledFormula_mapLabel_def] using hanc_swap ih)
  | boxR hb hirr hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      IrredundantDerivUnder.boxR (hmap_bd hb) (hirr_map hirr) (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using hanc_swap ih)
  | propDia hb hirr hpath _ ih =>
    exact .propDia (hmap_bd hb) (hirr_map hirr) (hpath_map hpath) (hanc_swap ih)
  | propBox hb hirr hpath _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      IrredundantDerivUnder.propBox
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hmap_bd hb)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hirr_map hirr)
        (hpath_map hpath)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using hanc_swap ih)

end Papers.arxiv_2210_17139
