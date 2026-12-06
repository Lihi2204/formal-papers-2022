module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Tong, Dag Westerståhl, "Carnap's
   problem for intuitionistic propositional logic", arXiv:2207.14705,
   https://arxiv.org/abs/2207.14705. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Lattice.Image

/-!
# Sublogics and Algebraic Fragments of Intuitionistic Propositional Logic (Section 5.2)

Formalization of the fragment languages `L_Φ`, natural deduction `⊢_Φ`, Fact 5.1, and
equation (14) in Section 5.2 of Haotian Tong and Dag Westerståhl, *"Carnap's problem for
intuitionistic propositional logic"* (`arXiv:2207.14705v3`), under standard Lean axioms:

1. **Fragment languages `L_Φ` and natural deduction `⊢_Φ`**: Propositional languages indexed by a
   connective subset `Φ ⊆ {¬, ∧, ∨, →}` (`FragFormula P Φ`) with the standard natural deduction
   rules (`FragProvable`), including `Γ ⊢_∅ φ ↔ φ ∈ Γ`.
2. **Fact 5.1 (Algebraic categoricity of `{∧, ∨}` and `{¬, ∧, ∨}`)**:
   - Signature `{∧, ∨}`: an algebraic interpretation is consistent with `⊢_{∧∨}` if and only if
     it is a distributive lattice (`fact5_1a`, `fact5_1a_of_infinite`), and `⊢_{∧∨}` has no
     theorems (`not_fragProvable_empty_andOr`).
   - Signature `{¬, ∧, ∨}`: a nonempty algebraic interpretation is consistent with `⊢_{¬∧∨}` if
     and only if it is a pseudo-complemented distributive lattice (`fact5_1b`,
     `fact5_1b_of_infinite`).
3. **Equation (14) (Algebraic categoricity of `⊢_∨`) and equation (15)**:
   - Signature `{∨}`: an algebraic interpretation is consistent with `⊢_∨` if and only if it is
     a join-semilattice (`algCategoricity_or`, `algCategoricity_or_of_infinite`).
   - Syntactic characterization `Γ ⊢_∨ φ ↔ ∃ ψ ∈ Γ, varSet ψ ⊆ varSet φ`
     (`orProvable_iff_exists_varSet_subset`).

## Main declarations

- `Connective`, `FragFormula`, `FragProvable`, `phiEmpty`, `phiAnd`, `phiOr`, `phiNeg`,
  `phiAndOr`, `phiNegAndOr`, `phiFull`, `fragProvable_empty_iff`.
- `AndOrAlgInterpretation`, `AndOrAlgInterpretation.ofDistribLattice`, `fact5_1a_of_infinite`,
  `fact5_1a`, `not_fragProvable_empty_andOr`, `linearOrder_consistentWith_andOr`.
- `PseudoComplementedDistribLattice`, `NegAndOrAlgInterpretation`,
  `NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice`, `fact5_1b_of_infinite`,
  `fact5_1b`.
- `OrAlgInterpretation`, `OrAlgInterpretation.ofSemilatticeSup`, `algCategoricity_or_of_infinite`,
  `algCategoricity_or`, `orProvable_iff_exists_varSet_subset`.
-/

public section

universe u

namespace Papers.arxiv_2207_14705

/-! ### Fragment Languages `L_Φ` and Natural Deduction `⊢_Φ` -/

section FragmentSyntax

/-- The four propositional connectives `{¬, ∧, ∨, →}` considered in Section 5.2. -/
inductive Connective : Type where
  /-- Negation `¬`. -/
  | neg : Connective
  /-- Conjunction `∧`. -/
  | and : Connective
  /-- Disjunction `∨`. -/
  | or : Connective
  /-- Implication `→`. -/
  | imp : Connective
  deriving DecidableEq

/-- Propositional formulas `L_Φ` over atoms `P` restricted to connectives satisfying `Φ`. -/
inductive FragFormula (P : Type u) (Φ : Connective → Prop) : Type u where
  /-- Atomic variable `p : P`. -/
  | var (p : P) : FragFormula P Φ
  /-- Negation `¬ φ` when `Φ .neg`. -/
  | neg (h : Φ .neg) (φ : FragFormula P Φ) : FragFormula P Φ
  /-- Conjunction `φ ∧ ψ` when `Φ .and`. -/
  | and (h : Φ .and) (φ ψ : FragFormula P Φ) : FragFormula P Φ
  /-- Disjunction `φ ∨ ψ` when `Φ .or`. -/
  | or (h : Φ .or) (φ ψ : FragFormula P Φ) : FragFormula P Φ
  /-- Implication `φ → ψ` when `Φ .imp`. -/
  | imp (h : Φ .imp) (φ ψ : FragFormula P Φ) : FragFormula P Φ

/-- Set of propositional variables occurring in `φ : FragFormula P Φ`. -/
@[expose]
def FragFormula.varSet {P : Type*} {Φ : Connective → Prop} : FragFormula P Φ → Set P
  | .var p => {p}
  | .neg _ φ => φ.varSet
  | .and _ φ ψ => φ.varSet ∪ ψ.varSet
  | .or _ φ ψ => φ.varSet ∪ ψ.varSet
  | .imp _ φ ψ => φ.varSet ∪ ψ.varSet

/-- Variable set of `FragFormula.var p` is `{p}`. -/
@[simp]
lemma FragFormula.varSet_var {P : Type*} {Φ : Connective → Prop} (p : P) :
    (FragFormula.var (Φ := Φ) p).varSet = {p} := rfl

/-- Variable set of `FragFormula.or` is the union of the disjunct variable sets. -/
@[simp]
lemma FragFormula.varSet_or {P : Type*} {Φ : Connective → Prop} (h : Φ .or)
    (φ ψ : FragFormula P Φ) :
    (FragFormula.or h φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Natural deduction consequence relation `⊢_Φ` for the connective subset `Φ`, using the
`¬`-introduction and `¬`-elimination rules of Section 5.2 (Footnote 15). -/
inductive FragProvable {P : Type*} {Φ : Connective → Prop} :
    Set (FragFormula P Φ) → FragFormula P Φ → Prop where
  /-- Hypothesis rule `φ ∈ Γ → Γ ⊢ φ`. -/
  | hyp {Γ φ} : φ ∈ Γ → FragProvable Γ φ
  /-- `¬`-elimination: `Γ ⊢ ψ` and `Γ ⊢ ¬ψ` imply `Γ ⊢ φ`. -/
  | neg_elim {Γ φ ψ} (h : Φ .neg) :
      FragProvable Γ ψ → FragProvable Γ (.neg h ψ) → FragProvable Γ φ
  /-- `¬`-introduction: `insert φ Γ ⊢ ψ` and `insert φ Γ ⊢ ¬ψ` imply `Γ ⊢ ¬φ`. -/
  | neg_intro {Γ φ ψ} (h : Φ .neg) :
      FragProvable (insert φ Γ) ψ → FragProvable (insert φ Γ) (.neg h ψ) →
        FragProvable Γ (.neg h φ)
  /-- `∧`-introduction: `Γ ⊢ φ` and `Γ ⊢ ψ` imply `Γ ⊢ φ ∧ ψ`. -/
  | and_intro {Γ φ ψ} (h : Φ .and) :
      FragProvable Γ φ → FragProvable Γ ψ → FragProvable Γ (.and h φ ψ)
  /-- Left `∧`-elimination: `Γ ⊢ φ ∧ ψ` implies `Γ ⊢ φ`. -/
  | and_elim_left {Γ φ ψ} (h : Φ .and) :
      FragProvable Γ (.and h φ ψ) → FragProvable Γ φ
  /-- Right `∧`-elimination: `Γ ⊢ φ ∧ ψ` implies `Γ ⊢ ψ`. -/
  | and_elim_right {Γ φ ψ} (h : Φ .and) :
      FragProvable Γ (.and h φ ψ) → FragProvable Γ ψ
  /-- Left `∨`-introduction: `Γ ⊢ φ` implies `Γ ⊢ φ ∨ ψ`. -/
  | or_intro_left {Γ φ ψ} (h : Φ .or) :
      FragProvable Γ φ → FragProvable Γ (.or h φ ψ)
  /-- Right `∨`-introduction: `Γ ⊢ ψ` implies `Γ ⊢ φ ∨ ψ`. -/
  | or_intro_right {Γ φ ψ} (h : Φ .or) :
      FragProvable Γ ψ → FragProvable Γ (.or h φ ψ)
  /-- `∨`-elimination: `Γ ⊢ φ ∨ ψ`, `insert φ Γ ⊢ χ`, `insert ψ Γ ⊢ χ` imply `Γ ⊢ χ`. -/
  | or_elim {Γ φ ψ χ} (h : Φ .or) :
      FragProvable Γ (.or h φ ψ) →
        FragProvable (insert φ Γ) χ → FragProvable (insert ψ Γ) χ → FragProvable Γ χ
  /-- `→`-introduction: `insert φ Γ ⊢ ψ` implies `Γ ⊢ φ → ψ`. -/
  | imp_intro {Γ φ ψ} (h : Φ .imp) :
      FragProvable (insert φ Γ) ψ → FragProvable Γ (.imp h φ ψ)
  /-- `→`-elimination: `Γ ⊢ φ → ψ` and `Γ ⊢ φ` imply `Γ ⊢ ψ`. -/
  | imp_elim {Γ φ ψ} (h : Φ .imp) :
      FragProvable Γ (.imp h φ ψ) → FragProvable Γ φ → FragProvable Γ ψ

/-- Monotonicity (weakening) for `FragProvable`. -/
theorem FragProvable.mono {P : Type*} {Φ : Connective → Prop}
    {Γ Δ : Set (FragFormula P Φ)} {φ : FragFormula P Φ}
    (hsub : Γ ⊆ Δ) (h : FragProvable Γ φ) : FragProvable Δ φ := by
  induction h generalizing Δ with
  | hyp hmem => exact .hyp (hsub hmem)
  | neg_elim h _ _ ih₁ ih₂ => exact .neg_elim h (ih₁ hsub) (ih₂ hsub)
  | neg_intro h _ _ ih₁ ih₂ =>
    exact .neg_intro h (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub))
  | and_intro h _ _ ih₁ ih₂ => exact .and_intro h (ih₁ hsub) (ih₂ hsub)
  | and_elim_left h _ ih => exact .and_elim_left h (ih hsub)
  | and_elim_right h _ ih => exact .and_elim_right h (ih hsub)
  | or_intro_left h _ ih => exact .or_intro_left h (ih hsub)
  | or_intro_right h _ ih => exact .or_intro_right h (ih hsub)
  | or_elim h _ _ _ ih₁ ih₂ ih₃ =>
    exact .or_elim h (ih₁ hsub) (ih₂ (Set.insert_subset_insert hsub))
      (ih₃ (Set.insert_subset_insert hsub))
  | imp_intro h _ ih => exact .imp_intro h (ih (Set.insert_subset_insert hsub))
  | imp_elim h _ _ ih₁ ih₂ => exact .imp_elim h (ih₁ hsub) (ih₂ hsub)

/-- Syntactic compactness for `FragProvable`: `Γ ⊢_Φ φ` holds iff some finite subset `Δ ⊆ Γ`
proves `φ`. -/
theorem FragProvable.iff_exists_finset_subset {P : Type*} {Φ : Connective → Prop}
    {Γ : Set (FragFormula P Φ)} {φ : FragFormula P Φ} :
    FragProvable Γ φ ↔ ∃ Δ : Finset (FragFormula P Φ), ↑Δ ⊆ Γ ∧ FragProvable (↑Δ) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Δ, hsub, hΔ⟩ ↦ hΔ.mono hsub⟩
  induction h with
  | @hyp Γ ψ hmem => exact ⟨{ψ}, by simpa using hmem, .hyp (by simp)⟩
  | neg_elim hc _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hs₂, hd₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simp [hs₁, hs₂],
      .neg_elim hc (hd₁.mono (by simp)) (hd₂.mono (by simp))⟩
  | @neg_intro Γ α ψ hc _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hs₂, hd₂⟩
    refine ⟨(Δ₁ ∪ Δ₂).erase α, ?_, .neg_intro (ψ := ψ) hc ?_ ?_⟩
    · intro x hx
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hx) with ⟨hne, hmem⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Set.mem_insert_iff.mp (hs₁ h1)).resolve_left hne
      · exact (Set.mem_insert_iff.mp (hs₂ h2)).resolve_left hne
    · refine hd₁.mono fun x hx ↦ ?_
      by_cases hxa : x = α
      · simp [hxa]
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hxa, Finset.mem_union_left _ hx⟩))
    · refine hd₂.mono fun x hx ↦ ?_
      by_cases hxa : x = α
      · simp [hxa]
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hxa, Finset.mem_union_right _ hx⟩))
  | and_intro hc _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hs₂, hd₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simp [hs₁, hs₂],
      .and_intro hc (hd₁.mono (by simp)) (hd₂.mono (by simp))⟩
  | and_elim_left hc _ ih =>
    rcases ih with ⟨Δ, hs, hd⟩; exact ⟨Δ, hs, .and_elim_left hc hd⟩
  | and_elim_right hc _ ih =>
    rcases ih with ⟨Δ, hs, hd⟩; exact ⟨Δ, hs, .and_elim_right hc hd⟩
  | or_intro_left hc _ ih =>
    rcases ih with ⟨Δ, hs, hd⟩; exact ⟨Δ, hs, .or_intro_left hc hd⟩
  | or_intro_right hc _ ih =>
    rcases ih with ⟨Δ, hs, hd⟩; exact ⟨Δ, hs, .or_intro_right hc hd⟩
  | @or_elim Γ α β χ hc _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨Δ₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hs₂, hd₂⟩
    rcases ih₃ with ⟨Δ₃, hs₃, hd₃⟩
    refine ⟨Δ₁ ∪ (Δ₂.erase α ∪ Δ₃.erase β), ?_, .or_elim hc (hd₁.mono (by simp)) ?_ ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h1 | h23
      · exact hs₁ h1
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · rcases Finset.mem_erase.mp h2 with ⟨hne, hm⟩
          exact (Set.mem_insert_iff.mp (hs₂ hm)).resolve_left hne
        · rcases Finset.mem_erase.mp h3 with ⟨hne, hm⟩
          exact (Set.mem_insert_iff.mp (hs₃ hm)).resolve_left hne
    · refine hd₂.mono fun x hx ↦ ?_
      by_cases hxa : x = α
      · simp [hxa]
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxa, hx⟩))))
    · refine hd₃.mono fun x hx ↦ ?_
      by_cases hxb : x = β
      · simp [hxb]
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxb, hx⟩))))
  | @imp_intro Γ α β hc _ ih =>
    rcases ih with ⟨Δ, hs, hd⟩
    refine ⟨Δ.erase α, ?_, .imp_intro hc ?_⟩
    · intro x hx
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hx) with ⟨hne, hm⟩
      exact (Set.mem_insert_iff.mp (hs hm)).resolve_left hne
    · refine hd.mono fun x hx ↦ ?_
      by_cases hxa : x = α
      · simp [hxa]
      · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxa, hx⟩))
  | imp_elim hc _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hs₂, hd₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simp [hs₁, hs₂],
      .imp_elim hc (hd₁.mono (by simp)) (hd₂.mono (by simp))⟩

/-- Empty connective subset `∅`. -/
@[expose] def phiEmpty : Connective → Prop := fun _ ↦ False

/-- Conjunction-only connective subset `{∧}`. -/
@[expose] def phiAnd : Connective → Prop := fun c ↦ c = .and

/-- Disjunction-only connective subset `{∨}`. -/
@[expose] def phiOr : Connective → Prop := fun c ↦ c = .or

@[simp] lemma phiOr_neg : ¬ phiOr .neg := by simp [phiOr]
@[simp] lemma phiOr_and : ¬ phiOr .and := by simp [phiOr]
@[simp] lemma phiOr_imp : ¬ phiOr .imp := by simp [phiOr]

/-- Negation-only connective subset `{¬}`. -/
@[expose] def phiNeg : Connective → Prop := fun c ↦ c = .neg

@[simp] lemma phiNeg_and : ¬ phiNeg .and := by simp [phiNeg]
@[simp] lemma phiNeg_or : ¬ phiNeg .or := by simp [phiNeg]
@[simp] lemma phiNeg_imp : ¬ phiNeg .imp := by simp [phiNeg]

/-- Positive lattice connective subset `{∧, ∨}`. -/
@[expose] def phiAndOr : Connective → Prop := fun c ↦ c = .and ∨ c = .or

/-- Negation-lattice connective subset `{¬, ∧, ∨}`. -/
@[expose] def phiNegAndOr : Connective → Prop := fun c ↦ c = .neg ∨ c = .and ∨ c = .or

/-- Full connective set `{¬, ∧, ∨, →}`. -/
@[expose] def phiFull : Connective → Prop := fun _ ↦ True

/-- For `Φ = ∅`, natural deduction reduces to set membership (`Γ ⊢_∅ φ ↔ φ ∈ Γ`). -/
theorem fragProvable_empty_iff {P : Type*} {Γ : Set (FragFormula P phiEmpty)}
    {φ : FragFormula P phiEmpty} :
    FragProvable Γ φ ↔ φ ∈ Γ := by
  refine ⟨fun h ↦ ?_, .hyp⟩
  induction h with
  | hyp hmem => exact hmem
  | neg_elim hc | neg_intro hc | and_intro hc | and_elim_left hc | and_elim_right hc
  | or_intro_left hc | or_intro_right hc | or_elim hc | imp_intro hc | imp_elim hc =>
    exact hc.elim

end FragmentSyntax

/-! ### Fact 5.1(a): Algebraic Categoricity of `⊢_{∧∨}` -/

section Fact51a

/-- Algebraic interpretation in signature `{∧, ∨}`: `a ≤ b ↔ a ∧ b = a` is a partial order. -/
@[ext]
structure AndOrAlgInterpretation (A : Type*) where
  /-- Conjunction operation `∧`. -/
  and : A → A → A
  /-- Disjunction operation `∨`. -/
  or : A → A → A
  /-- Reflexivity `a ∧ a = a`. -/
  and_self : ∀ a : A, and a a = a
  /-- Transitivity of `a ∧ b = a`. -/
  and_trans : ∀ a b c : A, and a b = a → and b c = b → and a c = a
  /-- Antisymmetry of `a ∧ b = a`. -/
  and_antisymm : ∀ a b : A, and a b = a → and b a = b → a = b

namespace AndOrAlgInterpretation

/-- Induced order `a ≤ b ↔ a ∧ b = a`. -/
@[expose]
def le {A : Type*} (A_alg : AndOrAlgInterpretation A) (a b : A) : Prop :=
  A_alg.and a b = a

/-- Compositional evaluation of `FragFormula P phiAndOr` in `A_alg`. -/
@[expose]
def eval {P A : Type*} (A_alg : AndOrAlgInterpretation A) (v : P → A) :
    FragFormula P phiAndOr → A
  | .var p => v p
  | .and _ φ ψ => A_alg.and (A_alg.eval v φ) (A_alg.eval v ψ)
  | .or _ φ ψ => A_alg.or (A_alg.eval v φ) (A_alg.eval v ψ)
  | .neg h _ => False.elim (by simp [phiAndOr] at h)
  | .imp h _ _ => False.elim (by simp [phiAndOr] at h)

/-- Canonical `AndOrAlgInterpretation` on any `DistribLattice L`. -/
@[expose]
def ofDistribLattice (L : Type*) [DistribLattice L] : AndOrAlgInterpretation L where
  and := (· ⊓ ·)
  or := (· ⊔ ·)
  and_self := inf_idem
  and_trans _ _ _ hab hbc := inf_eq_left.mpr ((inf_eq_left.mp hab).trans (inf_eq_left.mp hbc))
  and_antisymm _ _ hab hba := (inf_eq_left.mp hab).antisymm (inf_eq_left.mp hba)

/-- Consistency of `A_alg` with a consequence relation on `FragFormula P phiAndOr`. -/
@[expose]
def ConsistentWith {P A : Type*} (A_alg : AndOrAlgInterpretation A)
    (entails : Set (FragFormula P phiAndOr) → FragFormula P phiAndOr → Prop) : Prop :=
  ∀ (Γ : Finset (FragFormula P phiAndOr)) (φ : FragFormula P phiAndOr), entails (↑Γ) φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ)

end AndOrAlgInterpretation

private lemma phiAndOr_and : phiAndOr .and := Or.inl rfl
private lemma phiAndOr_or : phiAndOr .or := Or.inr rfl

private noncomputable def threeDistinctOfInfinite (P : Type*) [Infinite P] :
    {t : P × P × P // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} := by
  classical
  let p : P := Classical.arbitrary P
  have hq := Infinite.exists_notMem_finset ({p} : Finset P)
  let q : P := Classical.choose hq
  have hqp : q ≠ p := fun h ↦ Classical.choose_spec hq (Finset.mem_singleton.mpr h)
  have hr := Infinite.exists_notMem_finset ({p, q} : Finset P)
  let r : P := Classical.choose hr
  have hrnot : r ∉ ({p, q} : Finset P) := Classical.choose_spec hr
  have hrp : r ≠ p := fun h ↦ hrnot (h ▸ Finset.mem_insert_self p {q})
  have hrq : r ≠ q := fun h ↦ hrnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
  exact ⟨(p, q, r), hqp.symm, hrp.symm, hrq.symm⟩

private def val3 {P A : Type*} [DecidableEq P] (p q : P) (a b c : A) : P → A :=
  fun x ↦ if x = p then a else if x = q then b else c

private lemma ofDistribLattice_consistentWith {P L : Type*} [DistribLattice L] :
    (AndOrAlgInterpretation.ofDistribLattice L).ConsistentWith
      (FragProvable (Φ := phiAndOr) (P := P)) := by
  intro Γ φ hΓ v c hc
  change c ⊓ (AndOrAlgInterpretation.ofDistribLattice L).eval v φ = c
  rw [inf_eq_left]
  have hgen : ∀ {Δ : Set (FragFormula P phiAndOr)} {ψ : FragFormula P phiAndOr},
      FragProvable Δ ψ → ∀ d : L,
        (∀ θ ∈ Δ, d ≤ (AndOrAlgInterpretation.ofDistribLattice L).eval v θ) →
        d ≤ (AndOrAlgInterpretation.ofDistribLattice L).eval v ψ := by
    intro Δ ψ hprov
    induction hprov with
    | hyp hmem => intro d hd; exact hd _ hmem
    | neg_elim hc | neg_intro hc | imp_intro hc | imp_elim hc => simp [phiAndOr] at hc
    | and_intro _ _ _ ih₁ ih₂ => intro d hd; exact le_inf (ih₁ d hd) (ih₂ d hd)
    | and_elim_left _ _ ih => intro d hd; exact (ih d hd).trans inf_le_left
    | and_elim_right _ _ ih => intro d hd; exact (ih d hd).trans inf_le_right
    | or_intro_left _ _ ih => intro d hd; exact (ih d hd).trans le_sup_left
    | or_intro_right _ _ ih => intro d hd; exact (ih d hd).trans le_sup_right
    | @or_elim Δ α β χ _ _ _ _ ih₁ ih₂ ih₃ =>
      intro d hd
      have h1 : d ≤ (AndOrAlgInterpretation.ofDistribLattice L).eval v α ⊔
          (AndOrAlgInterpretation.ofDistribLattice L).eval v β := ih₁ d hd
      have h2 : d ⊓ (AndOrAlgInterpretation.ofDistribLattice L).eval v α ≤
          (AndOrAlgInterpretation.ofDistribLattice L).eval v χ := by
        refine ih₂ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      have h3 : d ⊓ (AndOrAlgInterpretation.ofDistribLattice L).eval v β ≤
          (AndOrAlgInterpretation.ofDistribLattice L).eval v χ := by
        refine ih₃ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      calc
        d = d ⊓ ((AndOrAlgInterpretation.ofDistribLattice L).eval v α ⊔
            (AndOrAlgInterpretation.ofDistribLattice L).eval v β) := (inf_eq_left.mpr h1).symm
        _ = (d ⊓ (AndOrAlgInterpretation.ofDistribLattice L).eval v α) ⊔
            (d ⊓ (AndOrAlgInterpretation.ofDistribLattice L).eval v β) := inf_sup_left _ _ _
        _ ≤ (AndOrAlgInterpretation.ofDistribLattice L).eval v χ := sup_le h2 h3
  exact hgen hΓ c fun θ hθ ↦ inf_eq_left.mp (hc θ hθ)

/-- Construct a `DistribLattice A` from an `AndOrAlgInterpretation A` consistent with
`⊢_{∧∨}` over an infinite variable type `P`. -/
@[instance_reducible]
noncomputable def AndOrAlgInterpretation.toDistribLatticeOfInfinite {P A : Type*} [Infinite P]
    (A_alg : AndOrAlgInterpretation A)
    (h : A_alg.ConsistentWith (FragProvable (Φ := phiAndOr) (P := P))) :
    DistribLattice A := by
  classical
  let ⟨⟨p, q, r⟩, hpq, hpr, hqr⟩ := threeDistinctOfInfinite P
  have inf_le_left' : ∀ a b : A, A_alg.le (A_alg.and a b) a := fun a b ↦ by
    have hprov : FragProvable (↑({.and phiAndOr_and (.var p) (.var q)} :
        Finset (FragFormula P phiAndOr))) (.var p) :=
      .and_elim_left phiAndOr_and (ψ := .var q) (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a b a) (A_alg.and a b) fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3, hpq.symm] using
        A_alg.and_self (A_alg.and a b)
    simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3] using hle
  have inf_le_right' : ∀ a b : A, A_alg.le (A_alg.and a b) b := fun a b ↦ by
    have hprov : FragProvable (↑({.and phiAndOr_and (.var p) (.var q)} :
        Finset (FragFormula P phiAndOr))) (.var q) :=
      .and_elim_right phiAndOr_and (φ := .var p) (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a b a) (A_alg.and a b) fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3, hpq.symm] using
        A_alg.and_self (A_alg.and a b)
    simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have le_inf' : ∀ a b c : A, A_alg.le a b → A_alg.le a c → A_alg.le a (A_alg.and b c) :=
    fun a b c hab hac ↦ by
      have hprov : FragProvable (↑({.var p, .var q} : Finset (FragFormula P phiAndOr)))
          (.and phiAndOr_and (.var p) (.var q)) :=
        .and_intro phiAndOr_and (.hyp (by simp)) (.hyp (by simp))
      have hle := h _ _ hprov (val3 p q b c a) a fun θ hθ ↦ by
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · simpa [AndOrAlgInterpretation.eval, val3] using hab
        · rw [Finset.mem_singleton.mp hθ']
          simpa [AndOrAlgInterpretation.eval, val3, hpq.symm] using hac
      simpa [AndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have le_sup_left' : ∀ a b : A, A_alg.le a (A_alg.or a b) := fun a b ↦ by
    have hprov : FragProvable (↑({.var p} : Finset (FragFormula P phiAndOr)))
        (.or phiAndOr_or (.var p) (.var q)) :=
      .or_intro_left phiAndOr_or (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a b a) a fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3] using A_alg.and_self a
    simpa [AndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have le_sup_right' : ∀ a b : A, A_alg.le b (A_alg.or a b) := fun a b ↦ by
    have hprov : FragProvable (↑({.var q} : Finset (FragFormula P phiAndOr)))
        (.or phiAndOr_or (.var p) (.var q)) :=
      .or_intro_right phiAndOr_or (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a b a) b fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3, hpq.symm] using
        A_alg.and_self b
    simpa [AndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have sup_le' : ∀ a b c : A, A_alg.le a c → A_alg.le b c → A_alg.le (A_alg.or a b) c :=
    fun a b c hac hbc ↦ by
      let ψ : FragFormula P phiAndOr :=
        .or phiAndOr_or (.and phiAndOr_and (.var p) (.var r))
          (.and phiAndOr_and (.var q) (.var r))
      have hprov : FragProvable (↑({ψ} : Finset (FragFormula P phiAndOr))) (.var r) :=
        .or_elim phiAndOr_or
          (φ := .and phiAndOr_and (.var p) (.var r))
          (ψ := .and phiAndOr_and (.var q) (.var r))
          (.hyp (by simp [ψ]))
          (.and_elim_right phiAndOr_and (φ := .var p) (.hyp (by simp)))
          (.and_elim_right phiAndOr_and (φ := .var q) (.hyp (by simp)))
      have hev : (A_alg.eval (val3 p q a b c) ψ) = A_alg.or a b := by
        simp [ψ, AndOrAlgInterpretation.eval, val3, hpq.symm, hpr.symm, hqr.symm,
          (show A_alg.and a c = a from hac), (show A_alg.and b c = b from hbc)]
      have hle := h _ _ hprov (val3 p q a b c) (A_alg.or a b) fun θ hθ ↦ by
        rw [Finset.mem_singleton.mp hθ, hev]
        exact A_alg.and_self _
      simpa [AndOrAlgInterpretation.eval, val3, hpr.symm, hqr.symm] using hle
  let instL : Lattice A :=
    { le := A_alg.le
      le_refl := A_alg.and_self
      le_trans := A_alg.and_trans
      le_antisymm := A_alg.and_antisymm
      inf := A_alg.and
      inf_le_left := inf_le_left'
      inf_le_right := inf_le_right'
      le_inf := le_inf'
      sup := A_alg.or
      le_sup_left := le_sup_left'
      le_sup_right := le_sup_right'
      sup_le := sup_le' }
  have hdist : ∀ a b c : A, (a ⊔ b) ⊓ c ≤ (a ⊓ c) ⊔ (b ⊓ c) := fun a b c ↦ by
    let α : FragFormula P phiAndOr :=
      .and phiAndOr_and (.or phiAndOr_or (.var p) (.var q)) (.var r)
    let β : FragFormula P phiAndOr :=
      .or phiAndOr_or (.and phiAndOr_and (.var p) (.var r))
        (.and phiAndOr_and (.var q) (.var r))
    have hprov : FragProvable (↑({α} : Finset (FragFormula P phiAndOr))) β :=
      .or_elim phiAndOr_or (φ := .var p) (ψ := .var q)
        (.and_elim_left phiAndOr_and (ψ := .var r) (.hyp (by simp [α])))
        (.or_intro_left phiAndOr_or (.and_intro phiAndOr_and (.hyp (by simp))
          (.and_elim_right phiAndOr_and (φ := .or phiAndOr_or (.var p) (.var q))
            (.hyp (by simp [α])))))
        (.or_intro_right phiAndOr_or (.and_intro phiAndOr_and (.hyp (by simp))
          (.and_elim_right phiAndOr_and (φ := .or phiAndOr_or (.var p) (.var q))
            (.hyp (by simp [α])))))
    have hle := h _ _ hprov (val3 p q a b c) (A_alg.and (A_alg.or a b) c) fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [α, AndOrAlgInterpretation.le, AndOrAlgInterpretation.eval, val3,
        hpq.symm, hpr.symm, hqr.symm] using A_alg.and_self _
    exact (by simpa [β, AndOrAlgInterpretation.eval, val3, hpq.symm, hpr.symm, hqr.symm] using
      hle : A_alg.le (A_alg.and (A_alg.or a b) c) (A_alg.or (A_alg.and a c) (A_alg.and b c)))
  refine { le_sup_inf := fun x y z ↦ ?_ }
  calc
    (x ⊔ y) ⊓ (x ⊔ z) ≤ (x ⊓ (x ⊔ z)) ⊔ (y ⊓ (x ⊔ z)) := hdist x y (x ⊔ z)
    _ ≤ x ⊔ (y ⊓ (x ⊔ z)) := sup_le_sup_right inf_le_left _
    _ ≤ x ⊔ ((y ⊓ x) ⊔ (y ⊓ z)) := sup_le_sup_left (by
      calc y ⊓ (x ⊔ z) = (x ⊔ z) ⊓ y := inf_comm _ _
      _ ≤ (x ⊓ y) ⊔ (z ⊓ y) := hdist x z y
      _ = (y ⊓ x) ⊔ (y ⊓ z) := by rw [inf_comm x y, inf_comm z y]) x
    _ = (x ⊔ (y ⊓ x)) ⊔ (y ⊓ z) := (sup_assoc _ _ _).symm
    _ = x ⊔ (y ⊓ z) := by rw [sup_of_le_left (inf_le_right : y ⊓ x ≤ x)]

/-- Fact 5.1(a) over `[Infinite P]`: `A_alg` is consistent with `⊢_{∧∨}` iff it is a distributive
lattice. -/
theorem fact5_1a_of_infinite {P A : Type*} [Infinite P] (A_alg : AndOrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiAndOr) (P := P)) ↔
      ∃ inst : DistribLattice A, @AndOrAlgInterpretation.ofDistribLattice A inst = A_alg :=
  ⟨fun h ↦ ⟨A_alg.toDistribLatticeOfInfinite h, rfl⟩,
    fun ⟨_, h⟩ ↦ h ▸ ofDistribLattice_consistentWith⟩

/-- Fact 5.1(a) over `ℕ`: `A_alg` is consistent with `⊢_{∧∨}` iff it is a distributive lattice. -/
theorem fact5_1a {A : Type*} (A_alg : AndOrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiAndOr) (P := ℕ)) ↔
      ∃ inst : DistribLattice A, @AndOrAlgInterpretation.ofDistribLattice A inst = A_alg :=
  fact5_1a_of_infinite A_alg

/-- The logic `⊢_{∧∨}` has no theorems (Section 5.2, Footnote 16). -/
theorem not_fragProvable_empty_andOr {P : Type*} (φ : FragFormula P phiAndOr) :
    ¬ FragProvable (Φ := phiAndOr) (P := P) ∅ φ := by
  intro hφ
  have heval : ∀ ψ : FragFormula P phiAndOr,
      (AndOrAlgInterpretation.ofDistribLattice Bool).eval (fun _ ↦ false) ψ = false := by
    intro ψ
    induction ψ with
    | var _ => rfl
    | and _ _ _ ih₁ ih₂ =>
      change (AndOrAlgInterpretation.ofDistribLattice Bool).and _ _ = false
      rw [ih₁, ih₂]; decide
    | or _ _ _ ih₁ ih₂ =>
      change (AndOrAlgInterpretation.ofDistribLattice Bool).or _ _ = false
      rw [ih₁, ih₂]; decide
    | neg h _ => simp [phiAndOr] at h
    | imp h _ _ => simp [phiAndOr] at h
  have hle := @ofDistribLattice_consistentWith P Bool _ ∅ φ (by simpa using hφ)
    (fun _ ↦ false) true (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim)
  rw [heval φ] at hle
  simp [AndOrAlgInterpretation.le, AndOrAlgInterpretation.ofDistribLattice] at hle

/-- Non-vacuity witness for Fact 5.1(a): any linearly ordered set (e.g. unbounded `ℤ`) is
consistent with `⊢_{∧∨}`. -/
theorem linearOrder_consistentWith_andOr {P L : Type*} [LinearOrder L] :
    (AndOrAlgInterpretation.ofDistribLattice L).ConsistentWith
      (FragProvable (Φ := phiAndOr) (P := P)) :=
  ofDistribLattice_consistentWith

end Fact51a

/-! ### Fact 5.1(b): Algebraic Categoricity of `⊢_{¬∧∨}` -/

section Fact51b

/-- A pseudo-complemented distributive lattice: a bounded distributive lattice in which each
element `a` has a maximum element `aᶜ` satisfying `a ⊓ b = ⊥` (Section 5.2, Footnote 16). -/
class PseudoComplementedDistribLattice (A : Type*) extends DistribLattice A, BoundedOrder A,
    Compl A where
  /-- Universal property of pseudo-complementation: `b ≤ aᶜ ↔ a ⊓ b = ⊥`. -/
  le_compl_iff_inf_eq_bot : ∀ a b : A, b ≤ aᶜ ↔ a ⊓ b = ⊥

/-- In a `PseudoComplementedDistribLattice`, `aᶜ` is the maximum of `{b | a ⊓ b = ⊥}`. -/
theorem PseudoComplementedDistribLattice.isGreatest_compl {A : Type*}
    [PseudoComplementedDistribLattice A] (a : A) :
    IsGreatest {b : A | a ⊓ b = ⊥} aᶜ :=
  ⟨(PseudoComplementedDistribLattice.le_compl_iff_inf_eq_bot a aᶜ).mp le_rfl,
    fun _ hb ↦ (PseudoComplementedDistribLattice.le_compl_iff_inf_eq_bot a _).mpr hb⟩

/-- Every Heyting algebra is a `PseudoComplementedDistribLattice`. -/
@[expose, instance_reducible]
def PseudoComplementedDistribLattice.ofHeytingAlgebra (H : Type*) [HeytingAlgebra H] :
    PseudoComplementedDistribLattice H where
  le_compl_iff_inf_eq_bot a b := by
    rw [le_compl_iff_disjoint_left, disjoint_iff]

/-- Algebraic interpretation in signature `{¬, ∧, ∨}`: `a ≤ b ↔ a ∧ b = a` is a partial order. -/
@[ext]
structure NegAndOrAlgInterpretation (A : Type*) where
  /-- Negation operation `¬`. -/
  neg : A → A
  /-- Conjunction operation `∧`. -/
  and : A → A → A
  /-- Disjunction operation `∨`. -/
  or : A → A → A
  /-- Reflexivity `a ∧ a = a`. -/
  and_self : ∀ a : A, and a a = a
  /-- Transitivity of `a ∧ b = a`. -/
  and_trans : ∀ a b c : A, and a b = a → and b c = b → and a c = a
  /-- Antisymmetry of `a ∧ b = a`. -/
  and_antisymm : ∀ a b : A, and a b = a → and b a = b → a = b

namespace NegAndOrAlgInterpretation

/-- Induced order `a ≤ b ↔ a ∧ b = a`. -/
@[expose]
def le {A : Type*} (A_alg : NegAndOrAlgInterpretation A) (a b : A) : Prop :=
  A_alg.and a b = a

/-- Compositional evaluation of `FragFormula P phiNegAndOr` in `A_alg`. -/
@[expose]
def eval {P A : Type*} (A_alg : NegAndOrAlgInterpretation A) (v : P → A) :
    FragFormula P phiNegAndOr → A
  | .var p => v p
  | .neg _ φ => A_alg.neg (A_alg.eval v φ)
  | .and _ φ ψ => A_alg.and (A_alg.eval v φ) (A_alg.eval v ψ)
  | .or _ φ ψ => A_alg.or (A_alg.eval v φ) (A_alg.eval v ψ)
  | .imp h _ _ => False.elim (by simp [phiNegAndOr] at h)

/-- Canonical `NegAndOrAlgInterpretation` on any `PseudoComplementedDistribLattice A`. -/
@[expose]
def ofPseudoComplementedDistribLattice (A : Type*) [PseudoComplementedDistribLattice A] :
    NegAndOrAlgInterpretation A where
  neg := (·ᶜ)
  and := (· ⊓ ·)
  or := (· ⊔ ·)
  and_self := inf_idem
  and_trans _ _ _ hab hbc := inf_eq_left.mpr ((inf_eq_left.mp hab).trans (inf_eq_left.mp hbc))
  and_antisymm _ _ hab hba := (inf_eq_left.mp hab).antisymm (inf_eq_left.mp hba)

/-- Consistency of `A_alg` with a consequence relation on `FragFormula P phiNegAndOr`. -/
@[expose]
def ConsistentWith {P A : Type*} (A_alg : NegAndOrAlgInterpretation A)
    (entails : Set (FragFormula P phiNegAndOr) → FragFormula P phiNegAndOr → Prop) : Prop :=
  ∀ (Γ : Finset (FragFormula P phiNegAndOr)) (φ : FragFormula P phiNegAndOr), entails (↑Γ) φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ)

end NegAndOrAlgInterpretation

private lemma phiNegAndOr_neg : phiNegAndOr .neg := Or.inl rfl
private lemma phiNegAndOr_and : phiNegAndOr .and := Or.inr (Or.inl rfl)
private lemma phiNegAndOr_or : phiNegAndOr .or := Or.inr (Or.inr rfl)

private lemma ofPseudoComplementedDistribLattice_consistentWith {P A : Type*}
    [PseudoComplementedDistribLattice A] :
    (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).ConsistentWith
      (FragProvable (Φ := phiNegAndOr) (P := P)) := by
  intro Γ φ hΓ v c hc
  change c ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v φ = c
  rw [inf_eq_left]
  have hgen : ∀ {Δ : Set (FragFormula P phiNegAndOr)} {ψ : FragFormula P phiNegAndOr},
      FragProvable Δ ψ → ∀ d : A,
        (∀ θ ∈ Δ, d ≤ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v θ) →
        d ≤ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v ψ := by
    intro Δ ψ hprov
    induction hprov with
    | hyp hmem => intro d hd; exact hd _ hmem
    | imp_intro hc | imp_elim hc => simp [phiNegAndOr] at hc
    | @neg_elim Δ α ψ _ _ _ ih₁ ih₂ =>
      intro d hd
      have h1 := ih₁ d hd
      have h2 : d ≤
          ((NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v ψ)ᶜ :=
        ih₂ d hd
      have hbot : d ≤ ⊥ := by
        calc
          d ≤ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v ψ ⊓ d :=
            le_inf h1 le_rfl
          _ = ⊥ := (PseudoComplementedDistribLattice.le_compl_iff_inf_eq_bot _ _).mp h2
      exact hbot.trans bot_le
    | @neg_intro Δ α ψ _ _ _ ih₁ ih₂ =>
      intro d hd
      have h1 : d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α ≤
          (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v ψ := by
        refine ih₁ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      have h2 : d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α ≤
          ((NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v ψ)ᶜ := by
        refine ih₂ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      have hinf : (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α ⊓
          d = ⊥ := by
        rw [inf_comm]
        exact le_bot_iff.mp ((le_inf h1 le_rfl).trans_eq
          ((PseudoComplementedDistribLattice.le_compl_iff_inf_eq_bot _ _).mp h2))
      exact (PseudoComplementedDistribLattice.le_compl_iff_inf_eq_bot _ _).mpr hinf
    | and_intro _ _ _ ih₁ ih₂ => intro d hd; exact le_inf (ih₁ d hd) (ih₂ d hd)
    | and_elim_left _ _ ih => intro d hd; exact (ih d hd).trans inf_le_left
    | and_elim_right _ _ ih => intro d hd; exact (ih d hd).trans inf_le_right
    | or_intro_left _ _ ih => intro d hd; exact (ih d hd).trans le_sup_left
    | or_intro_right _ _ ih => intro d hd; exact (ih d hd).trans le_sup_right
    | @or_elim Δ α β χ _ _ _ _ ih₁ ih₂ ih₃ =>
      intro d hd
      have h1 := ih₁ d hd
      have h2 : d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α ≤
          (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v χ := by
        refine ih₂ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      have h3 : d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v β ≤
          (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v χ := by
        refine ih₃ _ fun θ hθ ↦ ?_
        rcases Set.mem_insert_iff.mp hθ with rfl | hmem
        · exact inf_le_right
        · exact inf_le_left.trans (hd θ hmem)
      calc
        d = d ⊓ ((NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α ⊔
            (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v β) :=
          (inf_eq_left.mpr h1).symm
        _ = (d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v α) ⊔
            (d ⊓ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v β) :=
          inf_sup_left _ _ _
        _ ≤ (NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A).eval v χ :=
          sup_le h2 h3
  exact hgen hΓ c fun θ hθ ↦ inf_eq_left.mp (hc θ hθ)

private def liftAndOrToNegAndOr {P : Type*} :
    FragFormula P phiAndOr → FragFormula P phiNegAndOr
  | .var x => .var x
  | .and _ φ ψ => .and phiNegAndOr_and (liftAndOrToNegAndOr φ) (liftAndOrToNegAndOr ψ)
  | .or _ φ ψ => .or phiNegAndOr_or (liftAndOrToNegAndOr φ) (liftAndOrToNegAndOr ψ)
  | .neg hc _ | .imp hc _ _ => False.elim (by simp [phiAndOr] at hc)

/-- Construct a `PseudoComplementedDistribLattice A` from a nonempty `NegAndOrAlgInterpretation A`
consistent with `⊢_{¬∧∨}` over an infinite variable type `P`. -/
@[instance_reducible]
noncomputable def NegAndOrAlgInterpretation.toPseudoComplementedDistribLatticeOfInfinite
    {P A : Type*} [Infinite P] [Nonempty A] (A_alg : NegAndOrAlgInterpretation A)
    (h : A_alg.ConsistentWith (FragProvable (Φ := phiNegAndOr) (P := P))) :
    PseudoComplementedDistribLattice A := by
  classical
  let ⟨⟨p, q, r⟩, hpq, _, _⟩ := threeDistinctOfInfinite P
  let reduct : AndOrAlgInterpretation A :=
    { and := A_alg.and
      or := A_alg.or
      and_self := A_alg.and_self
      and_trans := A_alg.and_trans
      and_antisymm := A_alg.and_antisymm }
  have hred : reduct.ConsistentWith (FragProvable (Φ := phiAndOr) (P := P)) := by
    have hev : ∀ (v : P → A) (φ : FragFormula P phiAndOr),
        reduct.eval v φ = A_alg.eval v (liftAndOrToNegAndOr φ) := by
      intro v φ
      induction φ with
      | var _ => rfl
      | and _ _ _ ih₁ ih₂ =>
        simp [reduct, liftAndOrToNegAndOr, AndOrAlgInterpretation.eval,
          NegAndOrAlgInterpretation.eval, ih₁, ih₂]
      | or _ _ _ ih₁ ih₂ =>
        simp [reduct, liftAndOrToNegAndOr, AndOrAlgInterpretation.eval,
          NegAndOrAlgInterpretation.eval, ih₁, ih₂]
      | neg hc _ | imp hc _ _ => simp [phiAndOr] at hc
    have hprov_lift : ∀ {Δ : Set (FragFormula P phiAndOr)} {φ : FragFormula P phiAndOr},
        FragProvable Δ φ → FragProvable (liftAndOrToNegAndOr '' Δ) (liftAndOrToNegAndOr φ) := by
      intro Δ φ hprov
      induction hprov with
      | hyp hmem => exact .hyp (Set.mem_image_of_mem liftAndOrToNegAndOr hmem)
      | neg_elim hc | neg_intro hc | imp_intro hc | imp_elim hc => simp [phiAndOr] at hc
      | and_intro _ _ _ ih₁ ih₂ => exact .and_intro phiNegAndOr_and ih₁ ih₂
      | and_elim_left _ _ ih => exact .and_elim_left phiNegAndOr_and ih
      | and_elim_right _ _ ih => exact .and_elim_right phiNegAndOr_and ih
      | or_intro_left _ _ ih => exact .or_intro_left phiNegAndOr_or ih
      | or_intro_right _ _ ih => exact .or_intro_right phiNegAndOr_or ih
      | or_elim _ _ _ _ ih₁ ih₂ ih₃ =>
        exact .or_elim phiNegAndOr_or ih₁ (by simpa [Set.image_insert_eq] using ih₂)
          (by simpa [Set.image_insert_eq] using ih₃)
    intro Γ φ hΓ v c hc
    have hle := h (Γ.image liftAndOrToNegAndOr) (liftAndOrToNegAndOr φ)
      (by simpa [Finset.coe_image] using hprov_lift hΓ) v c fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨α, hα, rfl⟩
        simpa [NegAndOrAlgInterpretation.le, AndOrAlgInterpretation.le, reduct, hev] using
          hc α hα
    simpa [NegAndOrAlgInterpretation.le, AndOrAlgInterpretation.le, reduct, hev] using hle
  let instDL : DistribLattice A := reduct.toDistribLatticeOfInfinite hred
  let a₀ : A := Classical.arbitrary A
  let botA : A := A_alg.and a₀ (A_alg.neg a₀)
  let topA : A := A_alg.neg botA
  have hbot_le : ∀ x : A, A_alg.le botA x := fun x ↦ by
    have hprov : FragProvable (↑({.var p, .neg phiNegAndOr_neg (.var p)} :
        Finset (FragFormula P phiNegAndOr))) (.var q) :=
      .neg_elim phiNegAndOr_neg (ψ := .var p) (.hyp (by simp)) (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a₀ x x) botA fun θ hθ ↦ by
      rcases Finset.mem_insert.mp hθ with rfl | hθ'
      · simp only [NegAndOrAlgInterpretation.eval, val3, ↓reduceIte]
        exact @inf_le_left A _ a₀ (A_alg.neg a₀)
      · rw [Finset.mem_singleton.mp hθ']
        simp only [NegAndOrAlgInterpretation.eval, val3, ↓reduceIte]
        exact @inf_le_right A _ a₀ (A_alg.neg a₀)
    simpa [NegAndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have h_and_neg : ∀ a : A, A_alg.and a (A_alg.neg a) = botA := fun a ↦ by
    apply A_alg.and_antisymm _ _ _ (hbot_le _)
    have hprov : FragProvable (↑({.var p, .neg phiNegAndOr_neg (.var p)} :
        Finset (FragFormula P phiNegAndOr))) (.var q) :=
      .neg_elim phiNegAndOr_neg (ψ := .var p) (.hyp (by simp)) (.hyp (by simp))
    have hle := h _ _ hprov (val3 p q a botA botA) (A_alg.and a (A_alg.neg a)) fun θ hθ ↦ by
      rcases Finset.mem_insert.mp hθ with rfl | hθ'
      · simp only [NegAndOrAlgInterpretation.eval, val3, ↓reduceIte]
        exact @inf_le_left A _ a (A_alg.neg a)
      · rw [Finset.mem_singleton.mp hθ']
        simp only [NegAndOrAlgInterpretation.eval, val3, ↓reduceIte]
        exact @inf_le_right A _ a (A_alg.neg a)
    simpa [NegAndOrAlgInterpretation.le, NegAndOrAlgInterpretation.eval, val3, hpq.symm] using hle
  have hle_top : ∀ x : A, A_alg.le x topA := fun x ↦ by
    have hprov : FragProvable (∅ : Set (FragFormula P phiNegAndOr))
        (.neg phiNegAndOr_neg (.and phiNegAndOr_and (.var p) (.neg phiNegAndOr_neg (.var p)))) :=
      .neg_intro phiNegAndOr_neg (ψ := .var p)
        (.and_elim_left phiNegAndOr_and (ψ := .neg phiNegAndOr_neg (.var p)) (.hyp (by simp)))
        (.and_elim_right phiNegAndOr_and (φ := .var p) (.hyp (by simp)))
    have hle := h ∅ _ (by simpa using hprov) (fun _ ↦ a₀) x
      (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim)
    simpa [NegAndOrAlgInterpretation.eval, topA, botA] using hle
  have hle_compl : ∀ a b : A, A_alg.le b (A_alg.neg a) ↔ A_alg.and a b = botA := by
    intro a b
    refine ⟨fun hba ↦ ?_, fun hab ↦ ?_⟩
    · have hle1 : A_alg.le (A_alg.and a b) (A_alg.and a (A_alg.neg a)) :=
        le_inf (inf_le_left (a := a) (b := b))
          ((inf_le_right (a := a) (b := b)).trans hba)
      rw [h_and_neg a] at hle1
      exact A_alg.and_antisymm _ _ hle1 (hbot_le _)
    · have hprov : FragProvable
          (↑({.var q, .neg phiNegAndOr_neg (.and phiNegAndOr_and (.var p) (.var q))} :
            Finset (FragFormula P phiNegAndOr))) (.neg phiNegAndOr_neg (.var p)) :=
        .neg_intro phiNegAndOr_neg (ψ := .and phiNegAndOr_and (.var p) (.var q))
          (.and_intro phiNegAndOr_and (.hyp (by simp)) (.hyp (by simp)))
          (.hyp (by simp))
      have hle := h _ _ hprov (val3 p q a b b) b fun θ hθ ↦ by
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · simpa [NegAndOrAlgInterpretation.le, NegAndOrAlgInterpretation.eval, val3,
            hpq.symm] using A_alg.and_self b
        · rw [Finset.mem_singleton.mp hθ']
          have hev : A_alg.eval (val3 p q a b b)
              (.neg phiNegAndOr_neg (.and phiNegAndOr_and (.var p) (.var q))) = topA := by
            simp [NegAndOrAlgInterpretation.eval, val3, hpq.symm, hab, topA]
          rw [hev]
          exact hle_top b
      simpa [NegAndOrAlgInterpretation.eval, val3] using hle
  exact
    { instDL with
      bot := botA
      bot_le := hbot_le
      top := topA
      le_top := hle_top
      compl := A_alg.neg
      le_compl_iff_inf_eq_bot := hle_compl }

/-- Fact 5.1(b) over `[Infinite P]` and `[Nonempty A]`: `A_alg` is consistent with `⊢_{¬∧∨}` iff
it is a pseudo-complemented distributive lattice. -/
theorem fact5_1b_of_infinite {P A : Type*} [Infinite P] [Nonempty A]
    (A_alg : NegAndOrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiNegAndOr) (P := P)) ↔
      ∃ inst : PseudoComplementedDistribLattice A,
        @NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A inst = A_alg :=
  ⟨fun h ↦ ⟨A_alg.toPseudoComplementedDistribLatticeOfInfinite h, rfl⟩,
    fun ⟨_, h⟩ ↦ h ▸ ofPseudoComplementedDistribLattice_consistentWith⟩

/-- Fact 5.1(b) over `ℕ` for nonempty carriers: `A_alg` is consistent with `⊢_{¬∧∨}` iff it is
a pseudo-complemented distributive lattice. -/
theorem fact5_1b {A : Type*} [Nonempty A] (A_alg : NegAndOrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiNegAndOr) (P := ℕ)) ↔
      ∃ inst : PseudoComplementedDistribLattice A,
        @NegAndOrAlgInterpretation.ofPseudoComplementedDistribLattice A inst = A_alg :=
  fact5_1b_of_infinite A_alg

end Fact51b

/-! ### Equation (14) and Equation (15): Algebraic Categoricity of `⊢_∨` -/

section DisjunctionFragment

/-- Algebraic interpretation in signature `{∨}`: `a ≤ b ↔ a ∨ b = b` is a partial order. -/
@[ext]
structure OrAlgInterpretation (A : Type*) where
  /-- Disjunction operation `∨`. -/
  or : A → A → A
  /-- Reflexivity `a ∨ a = a`. -/
  or_self : ∀ a : A, or a a = a
  /-- Transitivity of `a ∨ b = b`. -/
  or_trans : ∀ a b c : A, or a b = b → or b c = c → or a c = c
  /-- Antisymmetry of `a ∨ b = b`. -/
  or_antisymm : ∀ a b : A, or a b = b → or b a = a → a = b

namespace OrAlgInterpretation

/-- Induced order `a ≤ b ↔ a ∨ b = b` (Section 5.2, Footnote 17). -/
@[expose]
def le {A : Type*} (A_alg : OrAlgInterpretation A) (a b : A) : Prop :=
  A_alg.or a b = b

/-- Compositional evaluation of `FragFormula P phiOr` in `A_alg`. -/
@[expose]
def eval {P A : Type*} (A_alg : OrAlgInterpretation A) (v : P → A) : FragFormula P phiOr → A
  | .var p => v p
  | .or _ φ ψ => A_alg.or (A_alg.eval v φ) (A_alg.eval v ψ)
  | .neg h _ | .and h _ _ | .imp h _ _ => False.elim (by simp [phiOr] at h)

/-- Canonical `OrAlgInterpretation` on any `SemilatticeSup S`. -/
@[expose]
def ofSemilatticeSup (S : Type*) [SemilatticeSup S] : OrAlgInterpretation S where
  or := (· ⊔ ·)
  or_self := sup_idem
  or_trans _ _ _ hab hbc := sup_eq_right.mpr ((sup_eq_right.mp hab).trans (sup_eq_right.mp hbc))
  or_antisymm _ _ hab hba := (sup_eq_right.mp hab).antisymm (sup_eq_right.mp hba)

/-- Consistency of `A_alg` with a consequence relation on `FragFormula P phiOr`. -/
@[expose]
def ConsistentWith {P A : Type*} (A_alg : OrAlgInterpretation A)
    (entails : Set (FragFormula P phiOr) → FragFormula P phiOr → Prop) : Prop :=
  ∀ (Γ : Finset (FragFormula P phiOr)) (φ : FragFormula P phiOr), entails (↑Γ) φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ)

end OrAlgInterpretation

private lemma phiOr_or : phiOr .or := rfl

private lemma fragProvable_or_of_var_mem {P : Type*} {p : P} {φ : FragFormula P phiOr}
    (hp : p ∈ φ.varSet) :
    FragProvable ({.var p} : Set (FragFormula P phiOr)) φ := by
  induction φ with
  | var q =>
    simp only [FragFormula.varSet_var, Set.mem_singleton_iff] at hp
    subst hp
    exact .hyp (by simp)
  | or h φ ψ ih₁ ih₂ =>
    rcases hp with h1 | h2
    · exact .or_intro_left h (ih₁ h1)
    · exact .or_intro_right h (ih₂ h2)
  | neg hc _ | and hc _ _ | imp hc _ _ => simp [phiOr] at hc

private lemma fragProvable_or_of_varSet_subset {P : Type*} {ψ φ : FragFormula P phiOr}
    (hsub : ψ.varSet ⊆ φ.varSet) :
    FragProvable ({ψ} : Set (FragFormula P phiOr)) φ := by
  induction ψ with
  | var p => exact fragProvable_or_of_var_mem (hsub (by simp))
  | or h α β ih₁ ih₂ =>
    have h1 : FragProvable (insert α ({.or h α β} : Set (FragFormula P phiOr))) φ :=
      (ih₁ (Set.Subset.trans Set.subset_union_left hsub)).mono (by simp)
    have h2 : FragProvable (insert β ({.or h α β} : Set (FragFormula P phiOr))) φ :=
      (ih₂ (Set.Subset.trans Set.subset_union_right hsub)).mono (by simp)
    exact .or_elim h (.hyp (by simp)) h1 h2
  | neg hc _ | and hc _ _ | imp hc _ _ => simp [phiOr] at hc

/-- Equation (15) of Section 5.2: `Γ ⊢_∨ φ` holds iff some premise `ψ ∈ Γ` has all of its
propositional variables occurring in `φ`. -/
theorem orProvable_iff_exists_varSet_subset {P : Type*}
    {Γ : Set (FragFormula P phiOr)} {φ : FragFormula P phiOr} :
    FragProvable Γ φ ↔ ∃ ψ ∈ Γ, ψ.varSet ⊆ φ.varSet := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ, hsub⟩ ↦
    (fragProvable_or_of_varSet_subset hsub).mono (Set.singleton_subset_iff.mpr hψ)⟩
  induction h with
  | @hyp Δ χ hmem => exact ⟨χ, hmem, Set.Subset.rfl⟩
  | neg_elim hc | neg_intro hc | and_intro hc | and_elim_left hc | and_elim_right hc
  | imp_intro hc | imp_elim hc => simp [phiOr] at hc
  | or_intro_left _ _ ih =>
    rcases ih with ⟨ψ, hψ, hsub⟩
    exact ⟨ψ, hψ, hsub.trans Set.subset_union_left⟩
  | or_intro_right _ _ ih =>
    rcases ih with ⟨ψ, hψ, hsub⟩
    exact ⟨ψ, hψ, hsub.trans Set.subset_union_right⟩
  | @or_elim Δ α β χ _ _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨ψ, hψ, hsub₁⟩
    rcases ih₂ with ⟨ψ₂, hψ₂, hsub₂⟩
    rcases ih₃ with ⟨ψ₃, hψ₃, hsub₃⟩
    rcases Set.mem_insert_iff.mp hψ₂ with rfl | hm₂
    · rcases Set.mem_insert_iff.mp hψ₃ with rfl | hm₃
      · exact ⟨ψ, hψ, hsub₁.trans (Set.union_subset hsub₂ hsub₃)⟩
      · exact ⟨ψ₃, hm₃, hsub₃⟩
    · exact ⟨ψ₂, hm₂, hsub₂⟩

private lemma ofSemilatticeSup_consistentWith {P S : Type*} [SemilatticeSup S] :
    (OrAlgInterpretation.ofSemilatticeSup S).ConsistentWith
      (FragProvable (Φ := phiOr) (P := P)) := by
  intro Γ φ hΓ v c hc
  change c ⊔ (OrAlgInterpretation.ofSemilatticeSup S).eval v φ =
    (OrAlgInterpretation.ofSemilatticeSup S).eval v φ
  rw [sup_eq_right]
  obtain ⟨ψ, hψΓ, hsub⟩ := orProvable_iff_exists_varSet_subset.mp hΓ
  have hψ' : c ≤ (OrAlgInterpretation.ofSemilatticeSup S).eval v ψ :=
    sup_eq_right.mp (hc ψ (Finset.mem_coe.mp hψΓ))
  have hmono : ∀ {α β : FragFormula P phiOr}, α.varSet ⊆ β.varSet →
      (OrAlgInterpretation.ofSemilatticeSup S).eval v α ≤
        (OrAlgInterpretation.ofSemilatticeSup S).eval v β := by
    intro α β hαβ
    induction α with
    | var p =>
      have hp : p ∈ β.varSet := hαβ (by simp)
      clear hαβ
      induction β with
      | var q =>
        simp only [FragFormula.varSet_var, Set.mem_singleton_iff] at hp
        subst hp; exact le_rfl
      | or _ β₁ β₂ ih₁ ih₂ =>
        rcases hp with h1 | h2
        · exact (ih₁ h1).trans le_sup_left
        · exact (ih₂ h2).trans le_sup_right
      | neg hc _ | and hc _ _ | imp hc _ _ => simp [phiOr] at hc
    | or _ α₁ α₂ ih₁ ih₂ =>
      exact sup_le (ih₁ (Set.Subset.trans Set.subset_union_left hαβ))
        (ih₂ (Set.Subset.trans Set.subset_union_right hαβ))
    | neg hc _ | and hc _ _ | imp hc _ _ => simp [phiOr] at hc
  exact hψ'.trans (hmono hsub)

/-- Construct a `SemilatticeSup A` from an `OrAlgInterpretation A` consistent with `⊢_∨` over an
infinite variable type `P`. -/
@[instance_reducible]
noncomputable def OrAlgInterpretation.toSemilatticeSupOfInfinite {P A : Type*} [Infinite P]
    (A_alg : OrAlgInterpretation A)
    (h : A_alg.ConsistentWith (FragProvable (Φ := phiOr) (P := P))) : SemilatticeSup A := by
  classical
  let ⟨⟨p, q, r⟩, hpq, hpr, hqr⟩ := threeDistinctOfInfinite P
  have le_sup_left' : ∀ a b : A, A_alg.le a (A_alg.or a b) := fun a b ↦ by
    have hprov : FragProvable (↑({.var p} : Finset (FragFormula P phiOr)))
        (.or phiOr_or (.var p) (.var q)) := .or_intro_left phiOr_or (.hyp (by simp))
    simpa [OrAlgInterpretation.le, OrAlgInterpretation.eval, val3, hpq.symm] using
      h _ _ hprov (val3 p q a b a) a fun θ hθ ↦ by
        rw [Finset.mem_singleton.mp hθ]
        simpa [OrAlgInterpretation.le, OrAlgInterpretation.eval, val3] using A_alg.or_self a
  have le_sup_right' : ∀ a b : A, A_alg.le b (A_alg.or a b) := fun a b ↦ by
    have hprov : FragProvable (↑({.var q} : Finset (FragFormula P phiOr)))
        (.or phiOr_or (.var p) (.var q)) := .or_intro_right phiOr_or (.hyp (by simp))
    simpa [OrAlgInterpretation.le, OrAlgInterpretation.eval, val3, hpq.symm] using
      h _ _ hprov (val3 p q a b a) b fun θ hθ ↦ by
        rw [Finset.mem_singleton.mp hθ]
        simpa [OrAlgInterpretation.le, OrAlgInterpretation.eval, val3, hpq.symm] using
          A_alg.or_self b
  have or_assoc' : ∀ a b c : A, A_alg.or (A_alg.or a b) c = A_alg.or a (A_alg.or b c) := by
    intro a b c
    let α : FragFormula P phiOr := .or phiOr_or (.or phiOr_or (.var p) (.var q)) (.var r)
    let β : FragFormula P phiOr := .or phiOr_or (.var p) (.or phiOr_or (.var q) (.var r))
    have h1 : FragProvable (↑({α} : Finset (FragFormula P phiOr))) β :=
      orProvable_iff_exists_varSet_subset.mpr ⟨α, by simp, by simp [α, β]⟩
    have h2 : FragProvable (↑({β} : Finset (FragFormula P phiOr))) α :=
      orProvable_iff_exists_varSet_subset.mpr ⟨β, by simp, by simp [α, β]⟩
    have hle1 := h _ _ h1 (val3 p q a b c) (A_alg.or (A_alg.or a b) c) fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [α, OrAlgInterpretation.le, OrAlgInterpretation.eval, val3,
        hpq.symm, hpr.symm, hqr.symm] using A_alg.or_self _
    have hle2 := h _ _ h2 (val3 p q a b c) (A_alg.or a (A_alg.or b c)) fun θ hθ ↦ by
      rw [Finset.mem_singleton.mp hθ]
      simpa [β, OrAlgInterpretation.le, OrAlgInterpretation.eval, val3,
        hpq.symm, hpr.symm, hqr.symm] using A_alg.or_self _
    simp only [α, β, OrAlgInterpretation.le, OrAlgInterpretation.eval, val3,
      hpq.symm, hpr.symm, hqr.symm, ↓reduceIte] at hle1 hle2
    exact A_alg.or_antisymm _ _ hle1 hle2
  exact
    { le := A_alg.le
      le_refl := A_alg.or_self
      le_trans := A_alg.or_trans
      le_antisymm := A_alg.or_antisymm
      sup := A_alg.or
      le_sup_left := le_sup_left'
      le_sup_right := le_sup_right'
      sup_le := fun a b c hac hbc ↦ by
        change A_alg.or (A_alg.or a b) c = c
        rw [or_assoc', hbc, hac] }

/-- Equation (14) of Section 5.2 over `[Infinite P]`: `A_alg` is consistent with `⊢_∨` iff it is
a join-semilattice. -/
theorem algCategoricity_or_of_infinite {P A : Type*} [Infinite P] (A_alg : OrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiOr) (P := P)) ↔
      ∃ inst : SemilatticeSup A, @OrAlgInterpretation.ofSemilatticeSup A inst = A_alg :=
  ⟨fun h ↦ ⟨A_alg.toSemilatticeSupOfInfinite h, rfl⟩,
    fun ⟨_, h⟩ ↦ h ▸ ofSemilatticeSup_consistentWith⟩

/-- Equation (14) of Section 5.2 over `ℕ`: `A_alg` is consistent with `⊢_∨` iff it is a
join-semilattice. -/
theorem algCategoricity_or {A : Type*} (A_alg : OrAlgInterpretation A) :
    A_alg.ConsistentWith (FragProvable (Φ := phiOr) (P := ℕ)) ↔
      ∃ inst : SemilatticeSup A, @OrAlgInterpretation.ofSemilatticeSup A inst = A_alg :=
  algCategoricity_or_of_infinite A_alg

end DisjunctionFragment

end Papers.arxiv_2207_14705
