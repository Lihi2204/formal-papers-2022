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

public import Papers.arxiv_2210_17139.DecidabilitySearchEngine

/-!
# Computable Proof Search and Decidability (Theorems 14 and 15)

This module assembles the genuinely computable, axiom-free decision procedures and proves
Theorems 14 (`thm:proof-search`, `app-decid-proof.tex:96-102`) and 15
(`thm:decid-simple-int-gram-logics`, `body-6.tex:562-564`, `app-decid-proof.tex:105-111`) of
Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v2`), under standard Lean axioms.

The core decision functions `decideSeqStateBool` and `decideValidBool` are purely computable
`Bool`-valued algorithms over `SeqState P α` using **zero Lean axioms** (neither `Classical.choice`,
`propext`, nor `Quot.sound`), and `decideRCalcBool` lifts `decideSeqStateBool` to multiset-backed
`LabeledSequent ℕ P α` via `Quot.lift` without `Classical.choice`. Constructive `Decidable`
instances for `RCalcDeriv`, `SequentValid` (on relational forests), `Valid`, and `IKmThm` are built
directly from these procedures via `decidable_of_iff`.

## Main declarations

* `Papers.arxiv_2210_17139.decideSeqStateBool`,
  `Papers.arxiv_2210_17139.decideSeqStateBool_eq_true_iff_rcalcDeriv`: Zero-axiom computable
  decision procedure for $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability on `SeqState P α`.
* `Papers.arxiv_2210_17139.decideRCalcBool`,
  `Papers.arxiv_2210_17139.decideRCalcBool_eq_true_iff`,
  `Papers.arxiv_2210_17139.decideRCalcBool_iff_sequentValid_of_isRelForest`,
  `Papers.arxiv_2210_17139.decidableRCalcDerivSimple`,
  `Papers.arxiv_2210_17139.decidableSequentValidSimple`: Theorem 14 (`thm:proof-search`,
  `app-decid-proof.tex:96-102`).
* `Papers.arxiv_2210_17139.decideValidBool`,
  `Papers.arxiv_2210_17139.decideValidBool_eq_true_iff`,
  `Papers.arxiv_2210_17139.decideValidBool_eq_true_iff_ikmThm`,
  `Papers.arxiv_2210_17139.decidableValidSimple`,
  `Papers.arxiv_2210_17139.decidableIKmThmSimple`: Theorem 15
  (`thm:decid-simple-int-gram-logics`, `body-6.tex:562-564`, `app-decid-proof.tex:105-111`).

## Source correspondence

* `thm:proof-search` (`app-decid-proof.tex:96-102`) -> `decideSeqStateBool`,
  `decideSeqStateBool_iff_sequentValid_of_isRelForest`, `decideRCalcBool`,
  `decideRCalcBool_eq_true_iff`, `decideRCalcBool_iff_sequentValid_of_isRelForest`,
  `decidableRCalcDerivSimple`, `decidableSequentValidSimple`
* `thm:decid-simple-int-gram-logics` (`body-6.tex:562-564`, `app-decid-proof.tex:105-111`) ->
  `decideValidBool`, `decideValidBool_eq_true_iff`, `decideValidBool_eq_true_iff_ikmThm`,
  `decidableValidSimple`, `decidableIKmThmSimple`

## Formalization Notes

In `thm:proof-search` (`app-decid-proof.tex:97`), deciding $\models_{\mathcal{A}}^\Sigma \Lambda$
via proof search in $\mathbf{L}^*_\Sigma(\mathcal{A})$ relies on sequent soundness and completeness
of $\mathbf{L}^*_\Sigma(\mathcal{A})$, which holds on all relational forests (`IsRelForest Λ.rels`,
including all empty-antecedent sequents $\vdash w : A$), whereas unrestricted sequent soundness on
cyclic $\mathcal{R}$ fails (`cyclic_sequent_counterexample` in `LabeledSoundness.lean`; see
`README.md#formalization-notes`). Accordingly, `decideRCalcBool` unconditionally decides
`RCalcDeriv 𝒜 Λ` for every labeled sequent `Λ`, and decides `SequentValid 𝒜 Λ` whenever
`IsRelForest Λ.rels`.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Top-Level Zero-Axiom Decision Procedures and Theorems 14 & 15 -/

/-- Zero-axiom computable decision procedure for $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability
of a concrete `SeqState P α` in a simple intuitionistic grammar logic. -/
def decideSeqStateBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α)) (s₀ : SeqState P α) : Bool :=
  searchIrredBool axList chars s₀ (searchHeightBound s₀ chars.length)
    s₀.labelsList (fun _ => 0) [] s₀

/-- Correctness of `decideSeqStateBool` for $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability. -/
theorem decideSeqStateBool_eq_true_iff_rcalcDeriv {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (s₀ : SeqState P α) :
    decideSeqStateBool axList chars s₀ = true ↔
      RCalcDeriv ({ax | ax ∈ axList} : Set (AxiomSchema α)) s₀.toSequent := by
  constructor
  · exact searchIrredBool_sound hS hchars s₀ _ _ _ _ _
  · intro hd
    have hfin : Fintype α := by
      classical
      let f : ModalChar α → α := fun c => match c with | .fwd a => a | .bwd a => a
      have hsurj : ∀ a : α, a ∈ (chars.map f).toFinset := fun a =>
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨.fwd a, hchars (.fwd a), rfl⟩)
      exact ⟨(chars.map f).toFinset, hsurj⟩
    rcases exists_irredundantDeriv_of_rcalcDeriv hS hd with ⟨h, hd_irr⟩
    have hlt : h < boundedCodeCardBound s₀.toSequent (Fintype.card α + Fintype.card α) :=
      irredundantDeriv_height_lt hd_irr
    have hcard_chars : Fintype.card α + Fintype.card α ≤ chars.length := by
      calc
        Fintype.card α + Fintype.card α = Fintype.card (ModalChar α) := card_modalChar.symm
        _ ≤ chars.toFinset.card := by
          apply Finset.card_le_card
          intro c _; exact List.mem_toFinset.mpr (hchars c)
        _ ≤ chars.length := List.toFinset_card_le chars
    have hle : h ≤ searchHeightBound s₀ chars.length :=
      le_trans (le_of_lt hlt) (boundedCodeCardBound_le_searchHeightBound s₀ hcard_chars)
    exact searchIrredBool_complete (anc := []) hS hchars s₀ hd_irr _ hle s₀.labelsList (fun _ => 0)
      (RelExt.base s₀.toSequent) rfl (fun z => SeqState.mem_labelsList_iff) (fun _ _ => rfl)

/-- When `s₀.toSequent.rels` is a relational forest, `decideSeqStateBool` decides sequent validity
$\models_{\mathcal{A}}^\Sigma s_0$ on concrete `SeqState P α`. -/
theorem decideSeqStateBool_iff_sequentValid_of_isRelForest {P α : Type*}
    [DecidableEq P] [DecidableEq α] {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) {s₀ : SeqState P α} (hF : IsRelForest s₀.toSequent.rels) :
    decideSeqStateBool axList chars s₀ = true ↔
      SequentValid ({ax | ax ∈ axList} : Set (AxiomSchema α)) s₀.toSequent :=
  (decideSeqStateBool_eq_true_iff_rcalcDeriv hS hchars s₀).trans
    (rcalcDeriv_iff_sequentValid_of_isRelForest hF)

/-- Permutation invariance of `decideSeqStateBool` in the relational and context lists. -/
theorem decideSeqStateBool_congr_perm {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) {R₁ R₂ : List (RelAtom ℕ α)} {Γ₁ Γ₂ : List (LabeledFormula ℕ P α)}
    (hR : R₁.Perm R₂) (hΓ : Γ₁.Perm Γ₂) (w₀ : ℕ) (A : Formula P α) :
    decideSeqStateBool axList chars ⟨R₁, Γ₁, w₀, A⟩ =
      decideSeqStateBool axList chars ⟨R₂, Γ₂, w₀, A⟩ := by
  have heq : (SeqState.mk R₁ Γ₁ w₀ A).toSequent = (SeqState.mk R₂ Γ₂ w₀ A).toSequent := by
    simp only [SeqState.toSequent_def]
    rw [Multiset.coe_eq_coe.mpr hR, Multiset.coe_eq_coe.mpr hΓ]
  apply Bool.eq_iff_iff.mpr
  rw [decideSeqStateBool_eq_true_iff_rcalcDeriv hS hchars,
    decideSeqStateBool_eq_true_iff_rcalcDeriv hS hchars, heq]

/-- Computable decision procedure on multiset-backed `LabeledSequent ℕ P α` lifted from
`decideSeqStateBool` via `Quot.lift` (uses no `Classical.choice`). -/
def decideRCalcBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (Λ₀ : LabeledSequent ℕ P α) : Bool :=
  Quot.liftOn Λ₀.rels
    (fun Rl => Quot.liftOn Λ₀.ctx
      (fun Γl => decideSeqStateBool axList chars ⟨Rl, Γl, Λ₀.conclLabel, Λ₀.conclForm⟩)
      (fun _ _ hΓ => decideSeqStateBool_congr_perm hS hchars (List.Perm.refl Rl) hΓ _ _))
    (fun _ _ hR => by
      induction Λ₀.ctx using Quot.inductionOn with
      | _ Γl => exact decideSeqStateBool_congr_perm hS hchars hR (List.Perm.refl Γl) _ _)

/-- Correctness of `decideRCalcBool`: decides `RCalcDeriv 𝒜 Λ₀` for every labeled sequent `Λ₀`. -/
theorem decideRCalcBool_eq_true_iff {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (Λ₀ : LabeledSequent ℕ P α) :
    decideRCalcBool axList chars hS hchars Λ₀ = true ↔
      RCalcDeriv ({ax | ax ∈ axList} : Set (AxiomSchema α)) Λ₀ := by
  rcases Λ₀ with ⟨R, Γ, w₀, A⟩
  rcases Quotient.exists_rep R with ⟨Rl, rfl⟩
  rcases Quotient.exists_rep Γ with ⟨Γl, rfl⟩
  exact decideSeqStateBool_eq_true_iff_rcalcDeriv hS hchars ⟨Rl, Γl, w₀, A⟩

/-- In a simple intuitionistic grammar logic with finite modal alphabet enumerated by `chars`,
`decideRCalcBool` decides sequent validity $\models_{\mathcal{A}}^\Sigma \Lambda_0$ for every
relational-forest labeled sequent $\Lambda_0$. -/
theorem decideRCalcBool_iff_sequentValid_of_isRelForest {P α : Type*}
    [DecidableEq P] [DecidableEq α] {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) {Λ₀ : LabeledSequent ℕ P α} (hF : IsRelForest Λ₀.rels) :
    decideRCalcBool axList chars hS hchars Λ₀ = true ↔
      SequentValid ({ax | ax ∈ axList} : Set (AxiomSchema α)) Λ₀ :=
  (decideRCalcBool_eq_true_iff hS hchars Λ₀).trans
    (rcalcDeriv_iff_sequentValid_of_isRelForest hF)

/-- Constructive `Decidable` instance for $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability on
`LabeledSequent ℕ P α`, built directly from `decideRCalcBool`. -/
def decidableRCalcDerivSimple {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (Λ₀ : LabeledSequent ℕ P α) :
    Decidable (RCalcDeriv ({ax | ax ∈ axList} : Set (AxiomSchema α)) Λ₀) :=
  decidable_of_iff (decideRCalcBool axList chars hS hchars Λ₀ = true)
    (decideRCalcBool_eq_true_iff hS hchars Λ₀)

/-- Constructive `Decidable` instance for `SequentValid` on relational-forest sequents in simple
intuitionistic grammar logics. -/
def decidableSequentValidSimple {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (Λ₀ : LabeledSequent ℕ P α) (hF : IsRelForest Λ₀.rels) :
    Decidable (SequentValid ({ax | ax ∈ axList} : Set (AxiomSchema α)) Λ₀) :=
  decidable_of_iff (decideRCalcBool axList chars hS hchars Λ₀ = true)
    (decideRCalcBool_iff_sequentValid_of_isRelForest hS hchars hF)

/-- Zero-axiom computable decision procedure for formula validity in a simple intuitionistic grammar
logic. -/
def decideValidBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α)) (A : Formula P α) : Bool :=
  decideSeqStateBool axList chars ⟨[], [], 0, A⟩

/-- `decideValidBool` is a genuinely computable (zero-axiom) decision procedure for semantic
validity `Valid 𝒜 A` in any simple intuitionistic grammar logic over a finite modal alphabet. -/
theorem decideValidBool_eq_true_iff {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (A : Formula P α) :
    decideValidBool axList chars A = true ↔
      Valid ({ax | ax ∈ axList} : Set (AxiomSchema α)) A :=
  (decideSeqStateBool_eq_true_iff_rcalcDeriv hS hchars ⟨[], [], 0, A⟩).trans
    rcalc_empty_iff_valid

/-- `decideValidBool` decides whether $A$ is a theorem of
$\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ for any simple intuitionistic grammar logic over a
finite modal alphabet. -/
theorem decideValidBool_eq_true_iff_ikmThm {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (A : Formula P α) :
    decideValidBool axList chars A = true ↔
      IKmThm ({ax | ax ∈ axList} : Set (AxiomSchema α)) A :=
  (decideValidBool_eq_true_iff hS hchars A).trans ikmThm_iff_valid.symm

/-- Constructive `Decidable` instance for `Valid` in simple intuitionistic grammar logics, backed
directly by the zero-axiom procedure `decideValidBool`. -/
def decidableValidSimple {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (A : Formula P α) :
    Decidable (Valid ({ax | ax ∈ axList} : Set (AxiomSchema α)) A) :=
  decidable_of_iff (decideValidBool axList chars A = true)
    (decideValidBool_eq_true_iff hS hchars A)

/-- Constructive `Decidable` instance for `IKmThm` in simple intuitionistic grammar logics, backed
directly by the zero-axiom procedure `decideValidBool`. -/
def decidableIKmThmSimple {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (A : Formula P α) :
    Decidable (IKmThm ({ax | ax ∈ axList} : Set (AxiomSchema α)) A) :=
  decidable_of_iff (decideValidBool axList chars A = true)
    (decideValidBool_eq_true_iff_ikmThm hS hchars A)

/-! ### Executable Sanity Checks for the Zero-Axiom Decision Procedure -/

/-- Non-vacuity check: `decideValidBool` evaluates by kernel reduction (`rfl`) to `true` on the
valid intuitionistic identity $p \supset p$ in $\mathsf{IK_m}(\{a, \overline{a}\})$. -/
theorem decideValidBool_imp_self_true :
    decideValidBool (P := Fin 1) (α := Fin 1) [] [.fwd 0, .bwd 0]
      ((Formula.atom 0).imp (.atom 0)) = true := rfl

/-- Non-vacuity check: `decideValidBool` evaluates by kernel reduction (`rfl`) to `false` on the
invalid atomic formula $p$ in $\mathsf{IK_m}(\{a, \overline{a}\})$. -/
theorem decideValidBool_atom_false :
    decideValidBool (P := Fin 1) (α := Fin 1) [] [.fwd 0, .bwd 0]
      (Formula.atom 0) = false := rfl

/-- Non-vacuity check: `decideValidBool` evaluates by kernel reduction (`rfl`) to `true` on the
reflexivity instance $p \supset \langle a \rangle p$ in $\mathsf{IK_m}(\Sigma, \{T_a\})$, using
rule $(r_{\langle a \rangle})$. -/
theorem decideValidBool_refl_dia_true :
    decideValidBool (P := Fin 1) (α := Fin 1) [axiomT (.fwd 0)] [.fwd 0, .bwd 0]
      ((Formula.atom 0).imp ((Formula.atom 0).dia (.fwd 0))) = true := rfl

/-- Non-vacuity check: `decideValidBool` evaluates by kernel reduction (`rfl`) to `false` on
$p \supset \langle a \rangle p$ without reflexivity in $\mathsf{IK_m}(\Sigma, \emptyset)$. -/
theorem decideValidBool_no_refl_dia_false :
    decideValidBool (P := Fin 1) (α := Fin 1) [] [.fwd 0, .bwd 0]
      ((Formula.atom 0).imp ((Formula.atom 0).dia (.fwd 0))) = false := rfl

end Papers.arxiv_2210_17139
