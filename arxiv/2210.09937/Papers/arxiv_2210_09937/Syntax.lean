module

/- Source paper attribution (adapted work):
   Adapted from: Tiziano Dalmonte, "Wijesekera-style constructive modal logics",
   arXiv:2210.09937 (2022-10-18, version suffix unspecified in source metadata),
   https://arxiv.org/abs/2210.09937. Copyright (c) 2022 Tiziano Dalmonte,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Set.Basic

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.ZeroCons

/-!
# Modal Language, System Taxonomy, Complexity, Variables, and Sequent Formulas

Foundational syntactic definitions for the fourteen modal systems studied in Tiziano Dalmonte,
*Wijesekera-style constructive modal logics* (`arXiv:2210.09937`), over an arbitrary
universe-polymorphic propositional variable carrier `Atm : Type u`.

## Main declarations

- `Papers.arxiv_2210_09937.ModalSystem`: enumeration of the 14 modal logics/calculi (`EM`,
  `EMN`, `EMC`, `K`, `EMP`, `EMNP`, `EMD`, `EMND`, `EMCD`, `KD`, `EMT`, `EMNT`, `EMCT`, `KT`),
  together with structural classifiers (`hasN`, `hasC`, `hasAxiomP`, `hasDirectP`, `hasRuleP`,
  `hasD`, `hasT`) and their inclusion `PartialOrder`.
- `Papers.arxiv_2210_09937.Form`: propositional modal formulas with primitive atoms, $\bot$,
  $\land$, $\lor$, $\to$, $\Box$, and $\Diamond$, plus derived `top`, `neg`, and `biimp`.
- `Papers.arxiv_2210_09937.Form.complexity`, `Papers.arxiv_2210_09937.Form.atomSet`,
  `Papers.arxiv_2210_09937.Form.varSet`, `Papers.arxiv_2210_09937.Form.subformulas`:
  formula complexity, atom/variable sets, and finite subformula sets.
- `Papers.arxiv_2210_09937.boxMultiset`, `Papers.arxiv_2210_09937.diaMultiset`,
  `Papers.arxiv_2210_09937.optDisj`, `Papers.arxiv_2210_09937.conjList`,
  `Papers.arxiv_2210_09937.disjList`, `Papers.arxiv_2210_09937.conjMultiset`,
  `Papers.arxiv_2210_09937.disjMultiset`, `Papers.arxiv_2210_09937.seqFormula`,
  `Papers.arxiv_2210_09937.cSeqFormula`: modalized multiset lifts and formula interpretations
  of constructive and classical sequents.

## Source correspondence

- Grammar and derived connectives (Sec. 2): `Papers.arxiv_2210_09937.Form`,
  `Papers.arxiv_2210_09937.Form.top`, `Papers.arxiv_2210_09937.Form.neg`,
  `Papers.arxiv_2210_09937.Form.biimp`.
- Fourteen modal systems and inclusion diagram (Sec. 2, Fig. 1; Sec. 3, Fig. 5):
  `Papers.arxiv_2210_09937.ModalSystem`, `Papers.arxiv_2210_09937.ModalSystem.instPartialOrder`.
- Sequent formula interpretation $\bigwedge \Gamma \to \bigvee \Delta$ (Sec. 2):
  `Papers.arxiv_2210_09937.conjList`, `Papers.arxiv_2210_09937.disjList`,
  `Papers.arxiv_2210_09937.seqFormula`, `Papers.arxiv_2210_09937.cSeqFormula`.
- Formula complexity for cut admissibility (Sec. 3.1):
  `Papers.arxiv_2210_09937.Form.complexity`.
- Variable set $\mathrm{var}(A) = \{\bot\} \cup \{p \in \mathrm{Atm} \mid p \text{ occurs in } A\}$
  (Sec. 3.3): `Papers.arxiv_2210_09937.Form.atomSet`, `Papers.arxiv_2210_09937.Form.varSet`,
  `Papers.arxiv_2210_09937.Form.varSetMultiset`, `Papers.arxiv_2210_09937.Form.varSetOpt`.

## Formalization Notes

None in syntax definitions; see `README.md#formalization-notes` for downstream sequent-rule and
canonical-model
discrepancies.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### The Fourteen Modal Systems and Their Feature Classifiers -/

/-- The fourteen classical (and corresponding constructive W-) modal systems considered in
Dalmonte (`arXiv:2210.09937`). -/
inductive ModalSystem : Type
  | EM | EMN | EMC | K
  | EMP | EMNP
  | EMD | EMND | EMCD | KD
  | EMT | EMNT | EMCT | KT
  deriving DecidableEq, Repr

namespace ModalSystem

/-- List enumerating all 14 modal systems. -/
def all : List ModalSystem :=
  [.EM, .EMN, .EMC, .K, .EMP, .EMNP, .EMD, .EMND, .EMCD, .KD, .EMT, .EMNT, .EMCT, .KT]

/-- Definitional expansion of `ModalSystem.all`. -/
lemma all_def :
    all = [.EM, .EMN, .EMC, .K, .EMP, .EMNP, .EMD, .EMND, .EMCD, .KD,
      .EMT, .EMNT, .EMCT, .KT] :=
  rfl

/-- Every `ModalSystem` belongs to `ModalSystem.all`. -/
@[simp] theorem mem_all (L : ModalSystem) : L ∈ all := by
  cases L <;> decide

/-- `ModalSystem` is inhabited by `EM`. -/
instance instInhabited : Inhabited ModalSystem := ⟨.EM⟩

/-- `ModalSystem` is nontrivial (`EM ≠ K`). -/
instance instNontrivial : Nontrivial ModalSystem := ⟨⟨.EM, .K, by decide⟩⟩

/-- Whether the system includes the necessitation / nullary regularity axiom `N` (`□⊤`). -/
@[simp, grind =] def hasN : ModalSystem → Bool
  | .EMN | .K | .EMNP | .EMND | .KD | .EMNT | .KT => true
  | _ => false

/-- Whether the system includes the regularity / agglomeration principle `C` (`C□`, `K◇`). -/
@[simp, grind =] def hasC : ModalSystem → Bool
  | .EMC | .K | .EMCD | .KD | .EMCT | .KT => true
  | _ => false

/-- Whether the system extends `EM` or `EMN` specifically with the axiom `P` (`¬□⊥` / `◇⊤`)
rather than `D` or `T`. -/
@[simp, grind =] def hasAxiomP : ModalSystem → Bool
  | .EMP | .EMNP => true
  | _ => false

/-- Whether the constructive axiomatization lists `P◇` (`◇⊤`) explicitly as an axiom
(`WMP`, `WMNP`, `WMD`, `WMCD`). -/
@[simp, grind =] def hasDirectP : ModalSystem → Bool
  | .EMP | .EMNP | .EMD | .EMCD => true
  | _ => false

/-- Whether the non-`C` sequent calculi explicitly include the rules `P□` and `P◇`
(`EMP`, `EMNP`, `EMD`, `EMND`). -/
@[simp, grind =] def hasRuleP : ModalSystem → Bool
  | .EMP | .EMNP | .EMD | .EMND => true
  | _ => false

/-- Whether the system includes the seriality / `D` principle (`□A → ◇A`). -/
@[simp, grind =] def hasD : ModalSystem → Bool
  | .EMD | .EMND | .EMCD | .KD => true
  | _ => false

/-- Whether the system includes the reflexivity / `T` principles (`□A → A`, `A → ◇A`). -/
@[simp, grind =] def hasT : ModalSystem → Bool
  | .EMT | .EMNT | .EMCT | .KT => true
  | _ => false

/-- Effective `P` strength: `true` for systems extending `EMP` (including `*D` and `*T`). -/
@[simp, grind =] def hasEffectiveP (L : ModalSystem) : Bool :=
  L.hasAxiomP || L.hasD || L.hasT

/-- Definitional expansion of `ModalSystem.hasEffectiveP`. -/
lemma hasEffectiveP_def (L : ModalSystem) :
    L.hasEffectiveP = (L.hasAxiomP || L.hasD || L.hasT) :=
  rfl

/-- Effective `D` strength: `true` for systems extending `EMD` (including `*T`). -/
@[simp, grind =] def hasEffectiveD (L : ModalSystem) : Bool :=
  L.hasD || L.hasT

/-- Definitional expansion of `ModalSystem.hasEffectiveD`. -/
lemma hasEffectiveD_def (L : ModalSystem) : L.hasEffectiveD = (L.hasD || L.hasT) := rfl

private def sigTuple (L : ModalSystem) : Bool × Bool × Bool × Bool × Bool :=
  (L.hasN, L.hasC, L.hasEffectiveP, L.hasEffectiveD, L.hasT)

private theorem sigTuple_injective {L₁ L₂ : ModalSystem} (h : sigTuple L₁ = sigTuple L₂) :
    L₁ = L₂ := by
  cases L₁ <;> cases L₂ <;> first | rfl | exact absurd h (by decide)

/-- Inclusion order on the 14 modal systems corresponding to Figs. 1 and 5:
`L₁ ≤ L₂` iff every structural feature active in `L₁` is active (or implied) in `L₂`. -/
instance instLE : LE ModalSystem where
  le L₁ L₂ :=
    (L₁.hasN → L₂.hasN) ∧ (L₁.hasC → L₂.hasC) ∧
    (L₁.hasEffectiveP → L₂.hasEffectiveP) ∧ (L₁.hasEffectiveD → L₂.hasEffectiveD) ∧
    (L₁.hasT → L₂.hasT)

/-- Characterization of `L₁ ≤ L₂` in `ModalSystem`. -/
@[grind =] theorem le_iff {L₁ L₂ : ModalSystem} :
    L₁ ≤ L₂ ↔
      (L₁.hasN → L₂.hasN) ∧ (L₁.hasC → L₂.hasC) ∧
      (L₁.hasEffectiveP → L₂.hasEffectiveP) ∧ (L₁.hasEffectiveD → L₂.hasEffectiveD) ∧
      (L₁.hasT → L₂.hasT) :=
  Iff.rfl

instance instDecidableLE (L₁ L₂ : ModalSystem) : Decidable (L₁ ≤ L₂) :=
  decidable_of_iff
    ((L₁.hasN → L₂.hasN) ∧ (L₁.hasC → L₂.hasC) ∧
     (L₁.hasEffectiveP → L₂.hasEffectiveP) ∧ (L₁.hasEffectiveD → L₂.hasEffectiveD) ∧
     (L₁.hasT → L₂.hasT))
    le_iff.symm

/-- `PartialOrder` structure on the 14 modal systems matching Figs. 1 and 5. -/
instance instPartialOrder : PartialOrder ModalSystem where
  le := (· ≤ ·)
  le_refl _ := ⟨id, id, id, id, id⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun x ↦ h₂.1 (h₁.1 x), fun x ↦ h₂.2.1 (h₁.2.1 x), fun x ↦ h₂.2.2.1 (h₁.2.2.1 x),
     fun x ↦ h₂.2.2.2.1 (h₁.2.2.2.1 x), fun x ↦ h₂.2.2.2.2 (h₁.2.2.2.2 x)⟩
  le_antisymm _ _ h₁ h₂ := by
    apply sigTuple_injective
    refine Prod.ext (Bool.eq_iff_iff.mpr ⟨fun x ↦ h₁.1 x, fun x ↦ h₂.1 x⟩)
      (Prod.ext (Bool.eq_iff_iff.mpr ⟨fun x ↦ h₁.2.1 x, fun x ↦ h₂.2.1 x⟩)
        (Prod.ext (Bool.eq_iff_iff.mpr ⟨fun x ↦ h₁.2.2.1 x, fun x ↦ h₂.2.2.1 x⟩)
          (Prod.ext (Bool.eq_iff_iff.mpr ⟨fun x ↦ h₁.2.2.2.1 x, fun x ↦ h₂.2.2.2.1 x⟩)
            (Bool.eq_iff_iff.mpr ⟨fun x ↦ h₁.2.2.2.2 x, fun x ↦ h₂.2.2.2.2 x⟩))))

end ModalSystem

/-! ### Propositional Modal Formulas, Complexity, Variable Sets, and Subformulas -/

/-- Formulas of the bimodal language $\mathcal{L}$ over atomic propositions `Atm : Type u`.
All propositional connectives ($\land$, $\lor$, $\to$, $\bot$) and modalities ($\Box$, $\Diamond$)
are primitive so constructive sequent calculi and the disjunction property are preserved. -/
inductive Form (Atm : Type u) : Type u
  | var (p : Atm) : Form Atm
  | bot : Form Atm
  | and (A B : Form Atm) : Form Atm
  | or (A B : Form Atm) : Form Atm
  | imp (A B : Form Atm) : Form Atm
  | box (A : Form Atm) : Form Atm
  | dia (A : Form Atm) : Form Atm
  deriving DecidableEq, Repr

namespace Form

variable {Atm : Type u}

instance instInhabited : Inhabited (Form Atm) := ⟨.bot⟩

instance instNontrivial : Nontrivial (Form Atm) := ⟨⟨.bot, .box .bot, by rintro ⟨⟩⟩⟩

/-- Derived verum $\top := \bot \to \bot$. -/
def top : Form Atm := .imp .bot .bot

/-- Definitional expansion of `Form.top`. -/
lemma top_def : (top : Form Atm) = .imp .bot .bot := rfl

/-- Derived negation $\neg A := A \to \bot$. -/
def neg (A : Form Atm) : Form Atm := .imp A .bot

/-- Definitional expansion of `Form.neg`. -/
lemma neg_def (A : Form Atm) : A.neg = .imp A .bot := rfl

/-- Injectivity of `Form.neg`. -/
@[simp, grind =] theorem neg_inj {A B : Form Atm} : A.neg = B.neg ↔ A = B := by
  simp [neg_def]

/-- Derived bi-implication $A \leftrightarrow B := (A \to B) \land (B \to A)$. -/
def biimp (A B : Form Atm) : Form Atm := .and (.imp A B) (.imp B A)

/-- Definitional expansion of `Form.biimp`. -/
lemma biimp_def (A B : Form Atm) : A.biimp B = .and (.imp A B) (.imp B A) := rfl

/-- Injectivity of `Form.biimp`. -/
@[simp, grind =] theorem biimp_inj {A₁ B₁ A₂ B₂ : Form Atm} :
    A₁.biimp B₁ = A₂.biimp B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ (imp.inj (and.inj h).1), by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Logical complexity of a formula: number of binary connectives and modalities occurring in it
(used for cut-elimination induction in cut admissibility (Sec. 3.1)). -/
def complexity : Form Atm → ℕ
  | .var _ | .bot => 0
  | .and A B | .or A B | .imp A B => A.complexity + B.complexity + 1
  | .box A | .dia A => A.complexity + 1

/-- Structural match expansion of `Form.complexity`. -/
lemma complexity_def (A : Form Atm) :
    A.complexity = match A with
      | .var _ | .bot => 0
      | .and B C | .or B C | .imp B C => B.complexity + C.complexity + 1
      | .box B | .dia B => B.complexity + 1 := by
  cases A <;> rfl

@[simp, grind =] theorem complexity_var (p : Atm) : (var p).complexity = 0 := rfl
@[simp, grind =] theorem complexity_bot : (bot : Form Atm).complexity = 0 := rfl
@[simp, grind =] theorem complexity_and (A B : Form Atm) :
    (and A B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp, grind =] theorem complexity_or (A B : Form Atm) :
    (or A B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp, grind =] theorem complexity_imp (A B : Form Atm) :
    (imp A B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp, grind =] theorem complexity_box (A : Form Atm) :
    (box A).complexity = A.complexity + 1 := rfl
@[simp, grind =] theorem complexity_dia (A : Form Atm) :
    (dia A).complexity = A.complexity + 1 := rfl
@[simp, grind =] theorem complexity_top : (top : Form Atm).complexity = 1 := rfl
@[simp, grind =] theorem complexity_neg (A : Form Atm) : A.neg.complexity = A.complexity + 1 := rfl
@[simp, grind =] theorem complexity_biimp (A B : Form Atm) :
    (A.biimp B).complexity = 2 * A.complexity + 2 * B.complexity + 3 := by
  simp only [biimp_def, complexity_and, complexity_imp]; omega

/-- Set of propositional variables `p : Atm` occurring in `A : Form Atm`. -/
def atomSet : Form Atm → Set Atm
  | .var p => {p}
  | .bot => ∅
  | .and A B | .or A B | .imp A B => A.atomSet ∪ B.atomSet
  | .box A | .dia A => A.atomSet

/-- Structural match expansion of `Form.atomSet`. -/
lemma atomSet_def (A : Form Atm) :
    A.atomSet = match A with
      | .var p => {p} | .bot => ∅
      | .and B C | .or B C | .imp B C => B.atomSet ∪ C.atomSet
      | .box B | .dia B => B.atomSet := by
  cases A <;> rfl

@[simp, grind =] theorem atomSet_var (p : Atm) : (var p).atomSet = {p} := rfl
@[simp, grind =] theorem atomSet_bot : (bot : Form Atm).atomSet = ∅ := rfl
@[simp, grind =] theorem atomSet_and (A B : Form Atm) :
    (and A B).atomSet = A.atomSet ∪ B.atomSet := rfl
@[simp, grind =] theorem atomSet_or (A B : Form Atm) :
    (or A B).atomSet = A.atomSet ∪ B.atomSet := rfl
@[simp, grind =] theorem atomSet_imp (A B : Form Atm) :
    (imp A B).atomSet = A.atomSet ∪ B.atomSet := rfl
@[simp, grind =] theorem atomSet_box (A : Form Atm) : (box A).atomSet = A.atomSet := rfl
@[simp, grind =] theorem atomSet_dia (A : Form Atm) : (dia A).atomSet = A.atomSet := rfl
@[simp, grind =] theorem atomSet_top : (top : Form Atm).atomSet = ∅ := by simp [top_def]
@[simp, grind =] theorem atomSet_neg (A : Form Atm) : A.neg.atomSet = A.atomSet := by
  simp [neg_def]
@[simp, grind =] theorem atomSet_biimp (A B : Form Atm) :
    (A.biimp B).atomSet = A.atomSet ∪ B.atomSet := by
  ext p; simp only [biimp_def, atomSet_and, atomSet_imp, Set.mem_union]; tauto

/-- Union of propositional variables occurring in a multiset `Γ` of formulas. -/
def atomSetMultiset (Γ : Multiset (Form Atm)) : Set Atm :=
  {p | ∃ A ∈ Γ, p ∈ A.atomSet}

/-- Definitional expansion of `Form.atomSetMultiset`. -/
lemma atomSetMultiset_def (Γ : Multiset (Form Atm)) :
    atomSetMultiset Γ = {p | ∃ A ∈ Γ, p ∈ A.atomSet} := rfl

@[simp, grind =] theorem mem_atomSetMultiset {Γ : Multiset (Form Atm)} {p : Atm} :
    p ∈ atomSetMultiset Γ ↔ ∃ A ∈ Γ, p ∈ A.atomSet := Iff.rfl

@[simp, grind =] theorem atomSetMultiset_zero : atomSetMultiset (0 : Multiset (Form Atm)) = ∅ := by
  ext p; simp

@[simp, grind =] theorem atomSetMultiset_singleton (A : Form Atm) :
    atomSetMultiset ({A} : Multiset (Form Atm)) = A.atomSet := by
  ext p; simp

@[simp, grind =] theorem atomSetMultiset_add (Γ₁ Γ₂ : Multiset (Form Atm)) :
    atomSetMultiset (Γ₁ + Γ₂) = atomSetMultiset Γ₁ ∪ atomSetMultiset Γ₂ := by
  ext p
  simp only [mem_atomSetMultiset, Multiset.mem_add, Set.mem_union, or_and_right, exists_or]

/-- Propositional variables occurring in an optional succedent formula. -/
def atomSetOpt : Option (Form Atm) → Set Atm
  | none => ∅
  | some A => A.atomSet

/-- Definitional expansion of `Form.atomSetOpt`. -/
lemma atomSetOpt_def (Δ : Option (Form Atm)) :
    atomSetOpt Δ = match Δ with | none => ∅ | some A => A.atomSet := by
  cases Δ <;> rfl

@[simp, grind =] theorem atomSetOpt_none : atomSetOpt (none : Option (Form Atm)) = ∅ := rfl
@[simp, grind =] theorem atomSetOpt_some (A : Form Atm) : atomSetOpt (some A) = A.atomSet := rfl

/-- The interpolation alphabet $\mathrm{var}(A) = \{\bot\} \cup \{p \in \mathrm{Atm} \mid p
\text{ occurs in } A\}$ (Sec. 3.3), encoded in `Option Atm` with `none` representing $\bot$ and
`some p` representing variable $p$. -/
def varSet (A : Form Atm) : Set (Option Atm) :=
  insert none (some '' A.atomSet)

/-- Definitional expansion of `Form.varSet`. -/
lemma varSet_def (A : Form Atm) : varSet A = insert none (some '' A.atomSet) := rfl

@[simp] theorem none_mem_varSet (A : Form Atm) : none ∈ A.varSet :=
  Set.mem_insert none _

@[simp, grind =] theorem some_mem_varSet_iff {p : Atm} {A : Form Atm} :
    some p ∈ A.varSet ↔ p ∈ A.atomSet := by
  simp [varSet_def]

@[simp, grind =] theorem varSet_bot : (bot : Form Atm).varSet = {none} := by
  simp [varSet_def]

@[simp, grind =] theorem varSet_top : (top : Form Atm).varSet = {none} := by
  simp [varSet_def]

@[simp, grind =] theorem varSet_box (A : Form Atm) : (box A).varSet = A.varSet := rfl
@[simp, grind =] theorem varSet_dia (A : Form Atm) : (dia A).varSet = A.varSet := rfl
@[simp, grind =] theorem varSet_neg (A : Form Atm) : A.neg.varSet = A.varSet := by
  simp [varSet_def]

@[simp, grind =] theorem varSet_and (A B : Form Atm) :
    (and A B).varSet = A.varSet ∪ B.varSet := by
  ext x; rcases x with _ | p <;> simp [varSet_def]

@[simp, grind =] theorem varSet_or (A B : Form Atm) :
    (or A B).varSet = A.varSet ∪ B.varSet := by
  ext x; rcases x with _ | p <;> simp [varSet_def]

@[simp, grind =] theorem varSet_imp (A B : Form Atm) :
    (imp A B).varSet = A.varSet ∪ B.varSet := by
  ext x; rcases x with _ | p <;> simp [varSet_def]

@[simp, grind =] theorem varSet_biimp (A B : Form Atm) :
    (A.biimp B).varSet = A.varSet ∪ B.varSet := by
  ext x; rcases x with _ | p <;> simp [varSet_def]

/-- Inclusion `A.varSet ⊆ B.varSet` is equivalent to `A.atomSet ⊆ B.atomSet`. -/
theorem varSet_subset_varSet_iff {A B : Form Atm} :
    A.varSet ⊆ B.varSet ↔ A.atomSet ⊆ B.atomSet := by
  constructor
  · intro h p hp
    exact some_mem_varSet_iff.mp (h (some_mem_varSet_iff.mpr hp))
  · intro h x hx
    rcases x with _ | p
    · exact none_mem_varSet B
    · exact some_mem_varSet_iff.mpr (h (some_mem_varSet_iff.mp hx))

@[simp, grind =] theorem atomSetMultiset_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    atomSetMultiset (A ::ₘ Γ) = A.atomSet ∪ atomSetMultiset Γ := by
  ext p; simp

theorem atomSetMultiset_mono {Γ₁ Γ₂ : Multiset (Form Atm)} (h : Γ₁ ⊆ Γ₂) :
    atomSetMultiset Γ₁ ⊆ atomSetMultiset Γ₂ := by
  rintro p ⟨A, hA, hp⟩; exact ⟨A, h hA, hp⟩

/-- Union of `varSet B` over a multiset `Γ` of formulas (`var(Γ)` in Sec. 3.3). -/
def varSetMultiset (Γ : Multiset (Form Atm)) : Set (Option Atm) :=
  {x | ∃ A ∈ Γ, x ∈ A.varSet}

/-- Definitional expansion of `Form.varSetMultiset`. -/
lemma varSetMultiset_def (Γ : Multiset (Form Atm)) :
    varSetMultiset Γ = {x | ∃ A ∈ Γ, x ∈ A.varSet} := rfl

@[simp, grind =] theorem mem_varSetMultiset {Γ : Multiset (Form Atm)} {x : Option Atm} :
    x ∈ varSetMultiset Γ ↔ ∃ A ∈ Γ, x ∈ A.varSet := Iff.rfl

@[simp, grind =] theorem varSetMultiset_zero : varSetMultiset (0 : Multiset (Form Atm)) = ∅ := by
  ext x; simp

@[simp, grind =] theorem varSetMultiset_singleton (A : Form Atm) :
    varSetMultiset ({A} : Multiset (Form Atm)) = A.varSet := by
  ext x; simp

@[simp, grind =] theorem varSetMultiset_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    varSetMultiset (A ::ₘ Γ) = A.varSet ∪ varSetMultiset Γ := by
  ext x; simp

@[simp, grind =] theorem varSetMultiset_add (Γ₁ Γ₂ : Multiset (Form Atm)) :
    varSetMultiset (Γ₁ + Γ₂) = varSetMultiset Γ₁ ∪ varSetMultiset Γ₂ := by
  ext x
  simp only [mem_varSetMultiset, Multiset.mem_add, Set.mem_union, or_and_right, exists_or]

theorem varSetMultiset_mono {Γ₁ Γ₂ : Multiset (Form Atm)} (h : Γ₁ ⊆ Γ₂) :
    varSetMultiset Γ₁ ⊆ varSetMultiset Γ₂ := by
  rintro x ⟨A, hA, hx⟩; exact ⟨A, h hA, hx⟩

/-- `varSet` of an optional succedent formula. -/
def varSetOpt : Option (Form Atm) → Set (Option Atm)
  | none => ∅
  | some A => A.varSet

/-- Definitional expansion of `Form.varSetOpt`. -/
lemma varSetOpt_def (Δ : Option (Form Atm)) :
    varSetOpt Δ = match Δ with | none => ∅ | some A => A.varSet := by
  cases Δ <;> rfl

@[simp, grind =] theorem varSetOpt_none : varSetOpt (none : Option (Form Atm)) = ∅ := rfl
@[simp, grind =] theorem varSetOpt_some (A : Form Atm) : varSetOpt (some A) = A.varSet := rfl

/-- When `Γ` is nonempty, `varSetMultiset Γ` equals `insert none (some '' atomSetMultiset Γ)`. -/
theorem varSetMultiset_eq_insert_of_ne_zero {Γ : Multiset (Form Atm)} (hΓ : Γ ≠ 0) :
    varSetMultiset Γ = insert none (some '' atomSetMultiset Γ) := by
  ext x
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hΓ
  rcases x with _ | p
  · simp only [mem_varSetMultiset, Set.mem_insert_iff, true_or, iff_true]
    exact ⟨A, hA, none_mem_varSet A⟩
  · simp [varSet_def]

/-- Inclusion `C.varSet ⊆ varSetMultiset Γ₁` holds for nonempty `Γ₁` iff
`C.atomSet ⊆ atomSetMultiset Γ₁`. -/
theorem varSet_subset_varSetMultiset_iff {C : Form Atm} {Γ : Multiset (Form Atm)} (hΓ : Γ ≠ 0) :
    C.varSet ⊆ varSetMultiset Γ ↔ C.atomSet ⊆ atomSetMultiset Γ := by
  rw [varSetMultiset_eq_insert_of_ne_zero hΓ]
  constructor
  · intro h p hp
    have hmem := h (some_mem_varSet_iff.mpr hp)
    simpa using hmem
  · intro h x hx
    rcases x with _ | p
    · exact Set.mem_insert none _
    · right
      exact ⟨p, h (some_mem_varSet_iff.mp hx), rfl⟩

/-- Finite set of all syntactic subformulas of `A : Form Atm`. -/
def subformulas [DecidableEq Atm] : Form Atm → Finset (Form Atm)
  | A@(.var _) => {A}
  | .bot => {.bot}
  | A@(.and B C) => insert A (B.subformulas ∪ C.subformulas)
  | A@(.or B C) => insert A (B.subformulas ∪ C.subformulas)
  | A@(.imp B C) => insert A (B.subformulas ∪ C.subformulas)
  | A@(.box B) => insert A B.subformulas
  | A@(.dia B) => insert A B.subformulas

section Subformulas

variable [DecidableEq Atm]

@[simp, grind =] theorem subformulas_var (p : Atm) :
    (var p).subformulas = {var p} := rfl
@[simp, grind =] theorem subformulas_bot :
    (bot : Form Atm).subformulas = {bot} := rfl
@[simp, grind =] theorem subformulas_and (A B : Form Atm) :
    (and A B).subformulas = insert (and A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp, grind =] theorem subformulas_or (A B : Form Atm) :
    (or A B).subformulas = insert (or A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp, grind =] theorem subformulas_imp (A B : Form Atm) :
    (imp A B).subformulas = insert (imp A B) (A.subformulas ∪ B.subformulas) := rfl
@[simp, grind =] theorem subformulas_box (A : Form Atm) :
    (box A).subformulas = insert (box A) A.subformulas := rfl
@[simp, grind =] theorem subformulas_dia (A : Form Atm) :
    (dia A).subformulas = insert (dia A) A.subformulas := rfl

/-- Every formula belongs to its own subformula set. -/
@[simp] theorem self_mem_subformulas (A : Form Atm) : A ∈ A.subformulas := by
  cases A <;> simp

/-- Subformula membership is transitive via set inclusion of `subformulas`. -/
theorem subformulas_subset_of_mem {A B : Form Atm} (h : A ∈ B.subformulas) :
    A.subformulas ⊆ B.subformulas := by
  induction B with
  | var _ | bot =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | and C D ihC ihD =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hC | hD
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_left)
    · exact (ihD hD).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_right)
  | or C D ihC ihD =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hC | hD
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_left)
    · exact (ihD hD).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_right)
  | imp C D ihC ihD =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hC | hD
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_left)
    · exact (ihD hD).trans (Finset.subset_insert _ _ |>.trans' Finset.subset_union_right)
  | box C ihC =>
    simp only [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | hC
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_insert _ _)
  | dia C ihC =>
    simp only [subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | hC
    · exact Finset.Subset.rfl
    · exact (ihC hC).trans (Finset.subset_insert _ _)

theorem and_left_mem_subformulas {A B C : Form Atm} (h : and A B ∈ C.subformulas) :
    A ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem and_right_mem_subformulas {A B C : Form Atm} (h : and A B ∈ C.subformulas) :
    B ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem or_left_mem_subformulas {A B C : Form Atm} (h : or A B ∈ C.subformulas) :
    A ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem or_right_mem_subformulas {A B C : Form Atm} (h : or A B ∈ C.subformulas) :
    B ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem imp_left_mem_subformulas {A B C : Form Atm} (h : imp A B ∈ C.subformulas) :
    A ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem imp_right_mem_subformulas {A B C : Form Atm} (h : imp A B ∈ C.subformulas) :
    B ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem box_inner_mem_subformulas {A C : Form Atm} (h : box A ∈ C.subformulas) :
    A ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

theorem dia_inner_mem_subformulas {A C : Form Atm} (h : dia A ∈ C.subformulas) :
    A ∈ C.subformulas :=
  subformulas_subset_of_mem h (by simp)

end Subformulas

end Form

/-! ### Modalized Multisets and Sequent Formula Interpretations -/

section SequentOperations

variable {Atm : Type u}

/-- Modalized multiset $\Box \Gamma = [\Box A \mid A \in \Gamma]$. -/
def boxMultiset (Γ : Multiset (Form Atm)) : Multiset (Form Atm) :=
  Γ.map .box

/-- Definitional expansion of `boxMultiset`. -/
lemma boxMultiset_def (Γ : Multiset (Form Atm)) : boxMultiset Γ = Γ.map .box := rfl

@[simp, grind =] theorem boxMultiset_zero : boxMultiset (0 : Multiset (Form Atm)) = 0 := rfl

@[simp, grind =] theorem boxMultiset_singleton (A : Form Atm) :
    boxMultiset ({A} : Multiset (Form Atm)) = {.box A} := rfl

@[simp, grind =] theorem boxMultiset_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    boxMultiset (A ::ₘ Γ) = .box A ::ₘ boxMultiset Γ := by
  simp [boxMultiset_def]

@[simp, grind =] theorem boxMultiset_add (Γ₁ Γ₂ : Multiset (Form Atm)) :
    boxMultiset (Γ₁ + Γ₂) = boxMultiset Γ₁ + boxMultiset Γ₂ := by
  simp [boxMultiset_def]

@[simp, grind =] theorem mem_boxMultiset {A : Form Atm} {Γ : Multiset (Form Atm)} :
    A ∈ boxMultiset Γ ↔ ∃ B ∈ Γ, A = .box B := by
  simp only [boxMultiset_def, Multiset.mem_map, eq_comm]

@[simp, grind =] theorem boxMultiset_eq_zero_iff {Γ : Multiset (Form Atm)} :
    boxMultiset Γ = 0 ↔ Γ = 0 := by
  simp [boxMultiset_def]

@[simp, grind =] theorem atomSetMultiset_boxMultiset (Γ : Multiset (Form Atm)) :
    Form.atomSetMultiset (boxMultiset Γ) = Form.atomSetMultiset Γ := by
  ext p; simp

@[simp, grind =] theorem varSetMultiset_boxMultiset (Γ : Multiset (Form Atm)) :
    Form.varSetMultiset (boxMultiset Γ) = Form.varSetMultiset Γ := by
  ext x; simp

/-- Modalized multiset $\Diamond \Gamma = [\Diamond A \mid A \in \Gamma]$. -/
def diaMultiset (Γ : Multiset (Form Atm)) : Multiset (Form Atm) :=
  Γ.map .dia

/-- Definitional expansion of `diaMultiset`. -/
lemma diaMultiset_def (Γ : Multiset (Form Atm)) : diaMultiset Γ = Γ.map .dia := rfl

@[simp, grind =] theorem diaMultiset_zero : diaMultiset (0 : Multiset (Form Atm)) = 0 := rfl

@[simp, grind =] theorem diaMultiset_singleton (A : Form Atm) :
    diaMultiset ({A} : Multiset (Form Atm)) = {.dia A} := rfl

@[simp, grind =] theorem diaMultiset_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    diaMultiset (A ::ₘ Γ) = .dia A ::ₘ diaMultiset Γ := by
  simp [diaMultiset_def]

@[simp, grind =] theorem diaMultiset_add (Γ₁ Γ₂ : Multiset (Form Atm)) :
    diaMultiset (Γ₁ + Γ₂) = diaMultiset Γ₁ + diaMultiset Γ₂ := by
  simp [diaMultiset_def]

@[simp, grind =] theorem mem_diaMultiset {A : Form Atm} {Γ : Multiset (Form Atm)} :
    A ∈ diaMultiset Γ ↔ ∃ B ∈ Γ, A = .dia B := by
  simp only [diaMultiset_def, Multiset.mem_map, eq_comm]

@[simp, grind =] theorem diaMultiset_eq_zero_iff {Γ : Multiset (Form Atm)} :
    diaMultiset Γ = 0 ↔ Γ = 0 := by
  simp [diaMultiset_def]

@[simp, grind =] theorem atomSetMultiset_diaMultiset (Γ : Multiset (Form Atm)) :
    Form.atomSetMultiset (diaMultiset Γ) = Form.atomSetMultiset Γ := by
  ext p; simp

@[simp, grind =] theorem varSetMultiset_diaMultiset (Γ : Multiset (Form Atm)) :
    Form.varSetMultiset (diaMultiset Γ) = Form.varSetMultiset Γ := by
  ext x; simp

/-- Option-to-multiset coercion representing constructive succedents (`none ↦ 0`, `some A ↦ {A}`).
-/
def optToMultiset : Option (Form Atm) → Multiset (Form Atm)
  | none => 0
  | some A => {A}

/-- Definitional expansion of `optToMultiset`. -/
lemma optToMultiset_def (Δ : Option (Form Atm)) :
    optToMultiset Δ = match Δ with | none => 0 | some A => {A} := by
  cases Δ <;> rfl

@[simp, grind =] theorem optToMultiset_none :
    optToMultiset (none : Option (Form Atm)) = 0 := rfl

@[simp, grind =] theorem optToMultiset_some (A : Form Atm) :
    optToMultiset (some A) = {A} := rfl

@[simp, grind =] theorem mem_optToMultiset {A : Form Atm} {Δ : Option (Form Atm)} :
    A ∈ optToMultiset Δ ↔ Δ = some A := by
  cases Δ <;> simp [optToMultiset_def, eq_comm]

@[simp, grind =] theorem optToMultiset_eq_zero_iff {Δ : Option (Form Atm)} :
    optToMultiset Δ = 0 ↔ Δ = none := by
  cases Δ <;> simp [optToMultiset_def]

@[simp, grind =] theorem atomSetMultiset_optToMultiset (Δ : Option (Form Atm)) :
    Form.atomSetMultiset (optToMultiset Δ) = Form.atomSetOpt Δ := by
  cases Δ <;> simp

@[simp, grind =] theorem varSetMultiset_optToMultiset (Δ : Option (Form Atm)) :
    Form.varSetMultiset (optToMultiset Δ) = Form.varSetOpt Δ := by
  cases Δ <;> simp

/-- Single-succedent formula interpretation $\bigvee \Delta$: `⊥` for `none` and `A` for `some A`.
-/
def optDisj : Option (Form Atm) → Form Atm
  | none => .bot
  | some A => A

/-- Definitional expansion of `optDisj`. -/
lemma optDisj_def (Δ : Option (Form Atm)) :
    optDisj Δ = match Δ with | none => .bot | some A => A := by
  cases Δ <;> rfl

@[simp, grind =] theorem optDisj_none : optDisj (none : Option (Form Atm)) = .bot := rfl
@[simp, grind =] theorem optDisj_some (A : Form Atm) : optDisj (some A) = A := rfl

theorem atomSet_optDisj_subset (Δ : Option (Form Atm)) :
    (optDisj Δ).atomSet ⊆ Form.atomSetOpt Δ := by
  cases Δ <;> simp

/-- Finite list conjunction $\bigwedge l$, evaluating `[] ↦ ⊤`, `[A] ↦ A`, and associating to the
right otherwise. -/
def conjList : List (Form Atm) → Form Atm
  | [] => .top
  | [A] => A
  | A :: B :: l => .and A (conjList (B :: l))

/-- Definitional expansion of `conjList`. -/
lemma conjList_def (l : List (Form Atm)) :
    conjList l = match l with
      | [] => .top | [A] => A | A :: B :: tl => .and A (conjList (B :: tl)) := by
  cases l with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (Form Atm)) = .top := rfl
@[simp, grind =] theorem conjList_singleton (A : Form Atm) : conjList [A] = A := rfl

@[simp, grind =] theorem conjList_cons_cons (A B : Form Atm) (l : List (Form Atm)) :
    conjList (A :: B :: l) = .and A (conjList (B :: l)) := rfl

theorem conjList_cons_of_ne_nil (A : Form Atm) {l : List (Form Atm)} (hl : l ≠ []) :
    conjList (A :: l) = .and A (conjList l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem atomSet_conjList_subset (l : List (Form Atm)) :
    (conjList l).atomSet ⊆ {p | ∃ A ∈ l, p ∈ A.atomSet} := by
  induction l with
  | nil => simp
  | cons A tl ih =>
    cases tl with
    | nil =>
      intro p hp
      exact ⟨A, List.mem_cons_self, hp⟩
    | cons B tl' =>
      intro p hp
      rw [conjList_cons_cons, Form.atomSet_and] at hp
      rcases hp with hpA | hpRest
      · exact ⟨A, List.mem_cons_self, hpA⟩
      · obtain ⟨C, hC, hpC⟩ := ih hpRest
        exact ⟨C, List.mem_cons_of_mem A hC, hpC⟩

/-- Finite list disjunction $\bigvee l$, evaluating `[] ↦ ⊥`, `[A] ↦ A`, and associating to the
right otherwise. -/
def disjList : List (Form Atm) → Form Atm
  | [] => .bot
  | [A] => A
  | A :: B :: l => .or A (disjList (B :: l))

/-- Definitional expansion of `disjList`. -/
lemma disjList_def (l : List (Form Atm)) :
    disjList l = match l with
      | [] => .bot | [A] => A | A :: B :: tl => .or A (disjList (B :: tl)) := by
  cases l with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (Form Atm)) = .bot := rfl
@[simp, grind =] theorem disjList_singleton (A : Form Atm) : disjList [A] = A := rfl

@[simp, grind =] theorem disjList_cons_cons (A B : Form Atm) (l : List (Form Atm)) :
    disjList (A :: B :: l) = .or A (disjList (B :: l)) := rfl

theorem disjList_cons_of_ne_nil (A : Form Atm) {l : List (Form Atm)} (hl : l ≠ []) :
    disjList (A :: l) = .or A (disjList l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem atomSet_disjList_subset (l : List (Form Atm)) :
    (disjList l).atomSet ⊆ {p | ∃ A ∈ l, p ∈ A.atomSet} := by
  induction l with
  | nil => simp
  | cons A tl ih =>
    cases tl with
    | nil =>
      intro p hp
      exact ⟨A, List.mem_cons_self, hp⟩
    | cons B tl' =>
      intro p hp
      rw [disjList_cons_cons, Form.atomSet_or] at hp
      rcases hp with hpA | hpRest
      · exact ⟨A, List.mem_cons_self, hpA⟩
      · obtain ⟨C, hC, hpC⟩ := ih hpRest
        exact ⟨C, List.mem_cons_of_mem A hC, hpC⟩

/-- Conjunction $\bigwedge \Gamma$ of a finite multiset via `Multiset.toList`. Downstream
provability and semantic satisfaction theorems are invariant under list permutation. -/
noncomputable def conjMultiset (Γ : Multiset (Form Atm)) : Form Atm :=
  conjList Γ.toList

/-- Definitional expansion of `conjMultiset`. -/
lemma conjMultiset_def (Γ : Multiset (Form Atm)) : conjMultiset Γ = conjList Γ.toList := rfl

@[simp, grind =] theorem conjMultiset_zero :
    conjMultiset (0 : Multiset (Form Atm)) = .top := by
  simp [conjMultiset_def]

@[simp, grind =] theorem conjMultiset_singleton (A : Form Atm) :
    conjMultiset ({A} : Multiset (Form Atm)) = A := by
  have h : ({A} : Multiset (Form Atm)).toList = [A] := by
    apply Multiset.toList_eq_singleton_iff.mpr rfl
  rw [conjMultiset_def, h, conjList_singleton]

theorem atomSet_conjMultiset_subset (Γ : Multiset (Form Atm)) :
    (conjMultiset Γ).atomSet ⊆ Form.atomSetMultiset Γ := by
  intro p hp
  rw [conjMultiset_def] at hp
  obtain ⟨A, hA, hpA⟩ := atomSet_conjList_subset Γ.toList hp
  exact ⟨A, Multiset.mem_toList.mp hA, hpA⟩

/-- Disjunction $\bigvee \Delta$ of a finite multiset via `Multiset.toList`. Downstream
provability and semantic satisfaction theorems are invariant under list permutation. -/
noncomputable def disjMultiset (Δ : Multiset (Form Atm)) : Form Atm :=
  disjList Δ.toList

/-- Definitional expansion of `disjMultiset`. -/
lemma disjMultiset_def (Δ : Multiset (Form Atm)) : disjMultiset Δ = disjList Δ.toList := rfl

@[simp, grind =] theorem disjMultiset_zero :
    disjMultiset (0 : Multiset (Form Atm)) = .bot := by
  simp [disjMultiset_def]

@[simp, grind =] theorem disjMultiset_singleton (A : Form Atm) :
    disjMultiset ({A} : Multiset (Form Atm)) = A := by
  have h : ({A} : Multiset (Form Atm)).toList = [A] := by
    apply Multiset.toList_eq_singleton_iff.mpr rfl
  rw [disjMultiset_def, h, disjList_singleton]

theorem atomSet_disjMultiset_subset (Δ : Multiset (Form Atm)) :
    (disjMultiset Δ).atomSet ⊆ Form.atomSetMultiset Δ := by
  intro p hp
  rw [disjMultiset_def] at hp
  obtain ⟨A, hA, hpA⟩ := atomSet_disjList_subset Δ.toList hp
  exact ⟨A, Multiset.mem_toList.mp hA, hpA⟩

/-- Formula interpretation of a constructive single-succedent sequent $\Gamma \Rightarrow \Delta$:
$\bigvee \Delta$ when $\Gamma = 0$, and $\bigwedge \Gamma \to \bigvee \Delta$ when $\Gamma \ne 0$.
-/
noncomputable def seqFormula (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) : Form Atm :=
  match Γ.toList with
  | [] => optDisj Δ
  | _ :: _ => (conjMultiset Γ).imp (optDisj Δ)

/-- Definitional expansion of `seqFormula`. -/
lemma seqFormula_def (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    seqFormula Γ Δ = match Γ.toList with
      | [] => optDisj Δ | _ :: _ => (conjMultiset Γ).imp (optDisj Δ) :=
  rfl

@[simp, grind =] theorem seqFormula_zero (Δ : Option (Form Atm)) :
    seqFormula (0 : Multiset (Form Atm)) Δ = optDisj Δ := by
  rw [seqFormula_def, Multiset.toList_zero]

@[simp, grind =] theorem seqFormula_of_ne_zero {Γ : Multiset (Form Atm)} (h : Γ ≠ 0)
    (Δ : Option (Form Atm)) :
    seqFormula Γ Δ = (conjMultiset Γ).imp (optDisj Δ) := by
  cases htl : Γ.toList with
  | nil => exact absurd (Multiset.toList_eq_nil.mp htl) h
  | cons _ _ => rw [seqFormula_def, htl]

@[grind =] theorem seqFormula_singleton (A : Form Atm) (Δ : Option (Form Atm)) :
    seqFormula ({A} : Multiset (Form Atm)) Δ = A.imp (optDisj Δ) := by
  rw [seqFormula_of_ne_zero (Multiset.singleton_ne_zero A), conjMultiset_singleton]

theorem atomSet_seqFormula_subset (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    (seqFormula Γ Δ).atomSet ⊆ Form.atomSetMultiset Γ ∪ Form.atomSetOpt Δ := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    rw [seqFormula_zero]
    exact (atomSet_optDisj_subset Δ).trans Set.subset_union_right
  · rw [seqFormula_of_ne_zero hΓ, Form.atomSet_imp]
    exact Set.union_subset ((atomSet_conjMultiset_subset Γ).trans Set.subset_union_left)
      ((atomSet_optDisj_subset Δ).trans Set.subset_union_right)

/-- Formula interpretation of a classical multi-succedent sequent $\Gamma \Rightarrow \Delta$:
$\bigvee \Delta$ when $\Gamma = 0$, and $\bigwedge \Gamma \to \bigvee \Delta$ when $\Gamma \ne 0$.
-/
noncomputable def cSeqFormula (Γ Δ : Multiset (Form Atm)) : Form Atm :=
  match Γ.toList with
  | [] => disjMultiset Δ
  | _ :: _ => (conjMultiset Γ).imp (disjMultiset Δ)

/-- Definitional expansion of `cSeqFormula`. -/
lemma cSeqFormula_def (Γ Δ : Multiset (Form Atm)) :
    cSeqFormula Γ Δ = match Γ.toList with
      | [] => disjMultiset Δ | _ :: _ => (conjMultiset Γ).imp (disjMultiset Δ) :=
  rfl

@[simp, grind =] theorem cSeqFormula_zero (Δ : Multiset (Form Atm)) :
    cSeqFormula (0 : Multiset (Form Atm)) Δ = disjMultiset Δ := by
  rw [cSeqFormula_def, Multiset.toList_zero]

@[simp, grind =] theorem cSeqFormula_of_ne_zero {Γ : Multiset (Form Atm)} (h : Γ ≠ 0)
    (Δ : Multiset (Form Atm)) :
    cSeqFormula Γ Δ = (conjMultiset Γ).imp (disjMultiset Δ) := by
  cases htl : Γ.toList with
  | nil => exact absurd (Multiset.toList_eq_nil.mp htl) h
  | cons _ _ => rw [cSeqFormula_def, htl]

@[grind =] theorem cSeqFormula_singleton (A B : Form Atm) :
    cSeqFormula ({A} : Multiset (Form Atm)) {B} = A.imp B := by
  rw [cSeqFormula_of_ne_zero (Multiset.singleton_ne_zero A), conjMultiset_singleton,
    disjMultiset_singleton]

theorem atomSet_cSeqFormula_subset (Γ Δ : Multiset (Form Atm)) :
    (cSeqFormula Γ Δ).atomSet ⊆ Form.atomSetMultiset Γ ∪ Form.atomSetMultiset Δ := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    rw [cSeqFormula_zero]
    exact (atomSet_disjMultiset_subset Δ).trans Set.subset_union_right
  · rw [cSeqFormula_of_ne_zero hΓ, Form.atomSet_imp]
    exact Set.union_subset ((atomSet_conjMultiset_subset Γ).trans Set.subset_union_left)
      ((atomSet_disjMultiset_subset Δ).trans Set.subset_union_right)

end SequentOperations

end Papers.arxiv_2210_09937
