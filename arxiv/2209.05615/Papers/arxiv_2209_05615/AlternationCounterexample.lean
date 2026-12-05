module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.Infinitary.Semantics

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-!
# Alternation of Infinitary Truth Under Elementary Extensions

This module constructs the relational language `altLang`, the base structure `AltBase`
(`altBaseStruct`) of countably many disjoint standard blocks, and the
$\mathcal{L}_{\omega_1,\omega}$ sentence `altSentence` whose truth value can be flipped
arbitrarily in proper elementary extensions of any elementary extension of `AltBase`.

Via a finite-reduct back-and-forth argument, every embedding between models of the first-order
block theory `IsBlockModel` is elementary. This yields three concrete proper elementary
extensions of any elementary extension `B` of `AltBase` in an arbitrary universe `w`: adding one
disjoint standard block, adding one non-standard element to every block, and adding one
non-standard element to a single specified root.

## Main declarations

- `Papers.arxiv_2209_05615.AltRel`, `Papers.arxiv_2209_05615.altLang`: the relational
  signature `{Q, R, P_n (n ∈ ℕ)}`.
- `Papers.arxiv_2209_05615.AltBase`, `Papers.arxiv_2209_05615.altBaseStruct`: the base
  structure of countably many disjoint standard blocks.
- `Papers.arxiv_2209_05615.altSentence`, `Papers.arxiv_2209_05615.realize_altSentence_iff`:
  the $\mathcal{L}_{\omega_1,\omega}$ sentence asserting every block contains a non-standard
  element, and its semantic characterization.
- `Papers.arxiv_2209_05615.IsBlockModel`, `Papers.arxiv_2209_05615.IsBlockMatch`,
  `Papers.arxiv_2209_05615.IsBlockModel.toElementaryEmbedding`: first-order block axioms and
  finite-reduct back-and-forth model completeness.
- `Papers.arxiv_2209_05615.addStandardBlock_elementaryEmbedding`,
  `Papers.arxiv_2209_05615.addNonstandardToAll_elementaryEmbedding`,
  `Papers.arxiv_2209_05615.addNonstandardToRoot_elementaryEmbedding`: proper elementary
  extensions toggling `altSentence` and adding a non-standard witness to a single root.
- `Papers.arxiv_2209_05615.theorem_alternation`: instability of $\mathcal{L}_{\omega_1,\omega}$
  satisfaction under proper elementary extensions.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 3: `altLang`, `AltBase`, `altBaseStruct`, `altSentence`,
  `addStandardBlock_elementaryEmbedding`, `addNonstandardToAll_elementaryEmbedding`,
  `theorem_alternation`.
- Section 3.1 (Example following ):
  `addNonstandardToRoot_elementaryEmbedding`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe w u₁ u₂

namespace Papers.arxiv_2209_05615

/-! ### Language, Base Structure, and Infinitary Sentence -/

/-- Relation symbols of the block-structure signature: a unary root predicate `Q`, a binary
attachment relation `R`, and unary predicates `P n` for `n : ℕ`. -/
inductive AltRel : ℕ → Type
  /-- Unary predicate identifying block roots. -/
  | Q : AltRel 1
  /-- Binary relation attaching block elements to their root. -/
  | R : AltRel 2
  /-- Countably many unary predicates identifying standard elements in each block. -/
  | P (n : ℕ) : AltRel 1
  deriving DecidableEq

/-- The purely relational language with relation symbols `AltRel`. -/
abbrev altLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := AltRel

/-- `altLang` is a purely relational language. -/
theorem isRelational_altLang : altLang.IsRelational := fun _ ↦ inferInstance

/-- `altLang` has countably many relation symbols across all arities. -/
instance instCountableSigmaAltRel : Countable (Σ n, AltRel n) := by
  let f : (Σ n, AltRel n) → Bool ⊕ ℕ
    | ⟨_, .Q⟩ => .inl false
    | ⟨_, .R⟩ => .inl true
    | ⟨_, .P n⟩ => .inr n
  refine Function.Injective.countable (f := f) fun a b h ↦ ?_
  rcases a with ⟨n₁, r₁⟩; rcases b with ⟨n₂, r₂⟩
  cases r₁ <;> cases r₂ <;> simp_all [f]

/-- `altLang` has a countable symbol set. -/
instance instCountableAltLangSymbols : Countable altLang.Symbols := inferInstance

/-- Evaluation of the unary root predicate `Q` in an `altLang`-structure. -/
def holdsQ {M : Type w} [altLang.Structure M] (x : M) : Prop :=
  Structure.RelMap (L := altLang) AltRel.Q ![x]

/-- Evaluation of the binary attachment relation `R` in an `altLang`-structure. -/
def holdsR {M : Type w} [altLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := altLang) AltRel.R ![x, y]

/-- Evaluation of the `n`-th unary predicate `P n` in an `altLang`-structure. -/
def holdsP {M : Type w} [altLang.Structure M] (n : ℕ) (x : M) : Prop :=
  Structure.RelMap (L := altLang) (AltRel.P n) ![x]

theorem holdsQ_def {M : Type w} [altLang.Structure M] (x : M) :
    holdsQ x ↔ Structure.RelMap (L := altLang) AltRel.Q ![x] := Iff.rfl

theorem holdsR_def {M : Type w} [altLang.Structure M] (x y : M) :
    holdsR x y ↔ Structure.RelMap (L := altLang) AltRel.R ![x, y] := Iff.rfl

theorem holdsP_def {M : Type w} [altLang.Structure M] (n : ℕ) (x : M) :
    holdsP n x ↔ Structure.RelMap (L := altLang) (AltRel.P n) ![x] := Iff.rfl

private theorem vec1_eq {M : Type w} (v : Fin 1 → M) : v = ![v 0] := by
  funext i; rw [Subsingleton.elim i 0]; rfl

private theorem vec2_eq {M : Type w} (v : Fin 2 → M) : v = ![v 0, v 1] := by
  funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

/-- Carrier of the base structure `𝒜`: countably many disjoint standard blocks, where `(i, none)`
is the `i`-th root and `(i, some n)` is the `n`-th standard element in the `i`-th block. -/
abbrev AltBase : Type := ℕ × Option ℕ

/-- The base structure carrier `AltBase` is countable. -/
theorem countable_altBase : Countable AltBase := inferInstance

/-- The `altLang`-structure on `AltBase` consisting of countably many disjoint standard blocks. -/
@[instance_reducible]
def altBaseStruct : altLang.Structure AltBase where
  funMap f := f.elim
  RelMap
    | .Q, v => (v 0).2 = none
    | .R, v => (v 0).2 = none ∧ (v 1).1 = (v 0).1 ∧ (v 1).2.isSome
    | .P n, v => (v 0).2 = some n

/-- Canonical `altLang.Structure` instance on `AltBase`. -/
instance instAltBaseStruct : altLang.Structure AltBase := altBaseStruct

@[simp, grind =]
theorem altBase_holdsQ (x : AltBase) : holdsQ x ↔ x.2 = none := Iff.rfl

@[simp, grind =]
theorem altBase_holdsR (x y : AltBase) :
    holdsR x y ↔ x.2 = none ∧ y.1 = x.1 ∧ y.2.isSome := Iff.rfl

@[simp, grind =]
theorem altBase_holdsP (n : ℕ) (x : AltBase) : holdsP n x ↔ x.2 = some n := Iff.rfl

/-- The $\mathcal{L}_{\omega_1,\omega}$ sentence
$\forall x \,(Q(x) \to \exists y \,(R(x, y) \wedge \bigwedge_n \neg P_n(y)))$. -/
def altSentence : altLang.Sentenceω :=
  (BoundedFormulaInf.imp
    (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) AltRel.Q
      ![Term.var (Sum.inr (0 : Fin 1))])
    (BoundedFormulaInf.ex
      (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) AltRel.R
          ![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr (1 : Fin 2))] ⊓
        BoundedFormulaInf.iInf fun n : ℕ ↦
          (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) (AltRel.P n)
            ![Term.var (Sum.inr (1 : Fin 2))]).not))).all

/-- Definitional unfolding of `altSentence`. -/
theorem altSentence_def :
    altSentence =
      (BoundedFormulaInf.imp
        (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) AltRel.Q
          ![Term.var (Sum.inr (0 : Fin 1))])
        (BoundedFormulaInf.ex
          (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) AltRel.R
              ![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr (1 : Fin 2))] ⊓
            BoundedFormulaInf.iInf fun n : ℕ ↦
              (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) (AltRel.P n)
                ![Term.var (Sum.inr (1 : Fin 2))]).not))).all :=
  rfl

/-- Semantic characterization of `altSentence`: every `Q`-element has an `R`-attached element
satisfying no `P n`. -/
theorem realize_altSentence_iff {M : Type w} [altLang.Structure M] :
    SentenceInf.Realize altSentence M ↔
      ∀ x : M, holdsQ x → ∃ y : M, holdsR x y ∧ ∀ n : ℕ, ¬ holdsP n y := by
  rw [altSentence_def, SentenceInf.realize_def, FormulaInf.realize_def]
  simp only [BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_imp,
    BoundedFormulaInf.realize_ex, BoundedFormulaInf.realize_inf,
    BoundedFormulaInf.realize_iInf, BoundedFormulaInf.realize_not,
    BoundedFormulaInf.realize_rel]
  refine forall_congr' fun x ↦ imp_congr ?_ (exists_congr fun y ↦ and_congr ?_ ?_)
  · rw [vec1_eq (fun i : Fin 1 ↦ _)]; rfl
  · rw [vec2_eq (fun i : Fin 2 ↦ _)]; rfl
  · refine forall_congr' fun n ↦ not_congr ?_
    rw [vec1_eq (fun i : Fin 1 ↦ _)]; rfl

/-- The base structure `AltBase` falsifies `altSentence`, since every block is standard. -/
theorem not_realize_altSentence_altBase : ¬ SentenceInf.Realize altSentence AltBase := by
  rw [realize_altSentence_iff]
  intro hall
  obtain ⟨⟨i, o⟩, ⟨_, _, ho⟩, hnotp⟩ := hall (0, none) rfl
  cases o with
  | none => simp at ho
  | some n => exact hnotp n rfl

/-! ### First-Order Axioms of the Block Theory -/

/-- First-order axioms satisfied by all structures elementarily equivalent to `AltBase`. -/
structure IsBlockModel (M : Type w) [altLang.Structure M] : Prop where
  /-- Every left endpoint of `R` satisfies `Q`. -/
  r_left_q : ∀ r y : M, holdsR r y → holdsQ r
  /-- No right endpoint of `R` satisfies `Q`. -/
  r_right_not_q : ∀ r y : M, holdsR r y → ¬ holdsQ y
  /-- Every non-`Q` element is attached via `R` to a unique element. -/
  not_q_imp_existsUnique_r : ∀ y : M, ¬ holdsQ y → ∃! r : M, holdsR r y
  /-- No `Q`-element satisfies any `P n`. -/
  p_not_q : ∀ n : ℕ, ∀ x : M, holdsP n x → ¬ holdsQ x
  /-- Distinct predicates `P m` and `P n` are disjoint. -/
  p_disjoint : ∀ m n : ℕ, m ≠ n → ∀ x : M, holdsP m x → ¬ holdsP n x
  /-- Every `Q`-element has a unique `R`-attached element satisfying `P n`. -/
  existsUnique_p : ∀ r : M, holdsQ r → ∀ n : ℕ, ∃! y : M, holdsR r y ∧ holdsP n y
  /-- For every finite tuple in `M`, there is a `Q`-element outside its range. -/
  infinite_q : ∀ (k : ℕ) (xs : Fin k → M), ∃ r : M, holdsQ r ∧ ∀ i : Fin k, r ≠ xs i

/-- The base structure `AltBase` satisfies the block axioms. -/
theorem isBlockModel_altBase : IsBlockModel AltBase where
  r_left_q := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨h, _, _⟩; exact h
  r_right_not_q := by rintro ⟨_, _⟩ ⟨_, o₂⟩ ⟨_, _, h⟩ hq; rw [altBase_holdsQ] at hq; simp [hq] at h
  not_q_imp_existsUnique_r := by
    rintro ⟨i, o⟩ hnq
    refine ⟨(i, none), ⟨rfl, rfl, Option.isSome_iff_ne_none.mpr hnq⟩, ?_⟩
    rintro ⟨_, _⟩ ⟨ho', hj, _⟩; exact Prod.ext hj.symm ho'
  p_not_q := by
    rintro n ⟨_, o⟩ hp hq
    have h1 : o = none := hq; have h2 : o = some n := hp
    exact Option.some_ne_none n (h2.symm.trans h1)
  p_disjoint := by rintro _ _ hne ⟨_, _⟩ hm hn; exact hne (Option.some.inj (hm.symm.trans hn))
  existsUnique_p := by
    rintro ⟨i, _⟩ ho n
    refine ⟨(i, some n), ⟨⟨ho, rfl, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, _⟩ ⟨⟨_, hj, _⟩, ho'⟩; exact Prod.ext hj ho'
  infinite_q := by
    intro k xs
    let m : ℕ := (Finset.univ.sup fun i : Fin k ↦ (xs i).1) + 1
    refine ⟨(m, none), rfl, fun i h ↦ ?_⟩
    have hle : (xs i).1 ≤ Finset.univ.sup fun j : Fin k ↦ (xs j).1 :=
      Finset.le_sup (f := fun j : Fin k ↦ (xs j).1) (Finset.mem_univ i)
    have heq : m = (xs i).1 := congrArg Prod.fst h
    omega

section BlockAxiomSentences

private abbrev varB {k : ℕ} (i : Fin k) : altLang.Term (Empty ⊕ Fin k) := Term.var (Sum.inr i)
private abbrev fQ {k : ℕ} (i : Fin k) : altLang.BoundedFormula Empty k :=
  BoundedFormula.rel AltRel.Q ![varB i]
private abbrev fR {k : ℕ} (i j : Fin k) : altLang.BoundedFormula Empty k :=
  BoundedFormula.rel AltRel.R ![varB i, varB j]
private abbrev fP {k : ℕ} (n : ℕ) (i : Fin k) : altLang.BoundedFormula Empty k :=
  BoundedFormula.rel (AltRel.P n) ![varB i]
private abbrev fEq {k : ℕ} (i j : Fin k) : altLang.BoundedFormula Empty k :=
  BoundedFormula.equal (varB i) (varB j)

private theorem realize_fQ {M : Type w} [altLang.Structure M] {k : ℕ} (i : Fin k)
    (v : Empty → M) (xs : Fin k → M) : (fQ i).Realize v xs ↔ holdsQ (xs i) := by
  change Structure.RelMap (L := altLang) AltRel.Q (fun j : Fin 1 ↦ _) ↔ holdsQ (xs i)
  rw [vec1_eq (fun j : Fin 1 ↦ _)]; rfl

private theorem realize_fR {M : Type w} [altLang.Structure M] {k : ℕ} (i j : Fin k)
    (v : Empty → M) (xs : Fin k → M) : (fR i j).Realize v xs ↔ holdsR (xs i) (xs j) := by
  change Structure.RelMap (L := altLang) AltRel.R (fun l : Fin 2 ↦ _) ↔ holdsR (xs i) (xs j)
  rw [vec2_eq (fun l : Fin 2 ↦ _)]; rfl

private theorem realize_fP {M : Type w} [altLang.Structure M] {k : ℕ} (n : ℕ) (i : Fin k)
    (v : Empty → M) (xs : Fin k → M) : (fP n i).Realize v xs ↔ holdsP n (xs i) := by
  change Structure.RelMap (L := altLang) (AltRel.P n) (fun j : Fin 1 ↦ _) ↔ holdsP n (xs i)
  rw [vec1_eq (fun j : Fin 1 ↦ _)]; rfl

private theorem realize_fEq {M : Type w} [altLang.Structure M] {k : ℕ} (i j : Fin k)
    (v : Empty → M) (xs : Fin k → M) : (fEq i j).Realize v xs ↔ xs i = xs j := Iff.rfl

private theorem snoc1_0 {M : Type w} (a : M) :
    Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a 0 = a := rfl
private theorem snoc2_0 {M : Type w} (a b : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a) b 0 = a := rfl
private theorem snoc2_1 {M : Type w} (a b : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a) b 1 = b := rfl
private theorem snoc3_0 {M : Type w} (a b c : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a) b) c 0 = a := rfl
private theorem snoc3_1 {M : Type w} (a b c : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a) b) c 1 = b := rfl
private theorem snoc3_2 {M : Type w} (a b c : M) :
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (default : Fin 0 → M) a) b) c 2 = c := rfl

private theorem realize_sentRLeftQ {M : Type w} [altLang.Structure M] :
    M ⊨ ((fR (0 : Fin 2) 1).imp (fQ 0)).all.all ↔ ∀ r y : M, holdsR r y → holdsQ r := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_fR, realize_fQ, snoc2_0, snoc2_1]

private theorem realize_sentRRightNotQ {M : Type w} [altLang.Structure M] :
    M ⊨ ((fR (0 : Fin 2) 1).imp (fQ 1).not).all.all ↔ ∀ r y : M, holdsR r y → ¬ holdsQ y := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_fR, realize_fQ,
    snoc2_0, snoc2_1]

private theorem realize_sentNotQExistsR {M : Type w} [altLang.Structure M] :
    M ⊨ ((fQ (0 : Fin 1)).not.imp (fR (1 : Fin 2) 0).ex).all ↔
      ∀ y : M, ¬ holdsQ y → ∃ r : M, holdsR r y := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_fQ, realize_fR, snoc1_0, snoc2_0, snoc2_1]

private theorem realize_sentRUnique {M : Type w} [altLang.Structure M] :
    M ⊨ ((fR (1 : Fin 3) 0).imp ((fR 2 0).imp (fEq 1 2))).all.all.all ↔
      ∀ y r₁ r₂ : M, holdsR r₁ y → holdsR r₂ y → r₁ = r₂ := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_fR, realize_fEq, snoc3_0, snoc3_1, snoc3_2]

private theorem realize_sentPNotQ {M : Type w} [altLang.Structure M] (n : ℕ) :
    M ⊨ ((fP n (0 : Fin 1)).imp (fQ 0).not).all ↔ ∀ x : M, holdsP n x → ¬ holdsQ x := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_fP, realize_fQ, snoc1_0]

private theorem realize_sentPDisjoint {M : Type w} [altLang.Structure M] (m n : ℕ) :
    M ⊨ ((fP m (0 : Fin 1)).imp (fP n 0).not).all ↔ ∀ x : M, holdsP m x → ¬ holdsP n x := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_fP, snoc1_0]

private theorem realize_sentExistsP {M : Type w} [altLang.Structure M] (n : ℕ) :
    M ⊨ ((fQ (0 : Fin 1)).imp ((fR (0 : Fin 2) 1) ⊓ fP n 1).ex).all ↔
      ∀ r : M, holdsQ r → ∃ y : M, holdsR r y ∧ holdsP n y := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fQ, realize_fR, realize_fP, snoc1_0, snoc2_0, snoc2_1]

private theorem realize_sentUniqueP {M : Type w} [altLang.Structure M] (n : ℕ) :
    M ⊨ ((fR (0 : Fin 3) 1).imp
        ((fP n 1).imp ((fR 0 2).imp ((fP n 2).imp (fEq 1 2))))).all.all.all ↔
      ∀ r y₁ y₂ : M, holdsR r y₁ → holdsP n y₁ → holdsR r y₂ → holdsP n y₂ → y₁ = y₂ := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_fR, realize_fP, realize_fEq, snoc3_0, snoc3_1, snoc3_2]

private theorem realize_sentInfiniteQ {M : Type w} [altLang.Structure M] (k : ℕ) :
    M ⊨ ((fQ (Fin.last k)) ⊓
      ((List.finRange k).map fun i : Fin k ↦ (fEq (Fin.last k) i.castSucc).not).foldr
        (· ⊓ ·) ⊤).ex.alls ↔
      ∀ xs : Fin k → M, ∃ r : M, holdsQ r ∧ ∀ i : Fin k, r ≠ xs i := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf, realize_fQ, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    BoundedFormula.realize_not, realize_fEq, Fin.snoc_last, Fin.snoc_castSucc]

end BlockAxiomSentences

/-- Any structure elementarily equivalent to `AltBase` satisfies the block axioms. -/
theorem IsBlockModel.of_elementarilyEquivalent {B : Type w} [altLang.Structure B]
    (h : AltBase ≅[altLang] B) : IsBlockModel B where
  r_left_q := by
    rw [← realize_sentRLeftQ, ← h.realize_sentence, realize_sentRLeftQ]
    exact isBlockModel_altBase.r_left_q
  r_right_not_q := by
    rw [← realize_sentRRightNotQ, ← h.realize_sentence, realize_sentRRightNotQ]
    exact isBlockModel_altBase.r_right_not_q
  not_q_imp_existsUnique_r := by
    have hex : ∀ y : B, ¬ holdsQ y → ∃ r : B, holdsR r y := by
      rw [← realize_sentNotQExistsR, ← h.realize_sentence, realize_sentNotQExistsR]
      intro y hnq; obtain ⟨r, hr, _⟩ := isBlockModel_altBase.not_q_imp_existsUnique_r y hnq
      exact ⟨r, hr⟩
    have hun : ∀ y r₁ r₂ : B, holdsR r₁ y → holdsR r₂ y → r₁ = r₂ := by
      rw [← realize_sentRUnique, ← h.realize_sentence, realize_sentRUnique]
      intro y r₁ r₂ h₁ h₂
      exact (isBlockModel_altBase.not_q_imp_existsUnique_r y
        (isBlockModel_altBase.r_right_not_q r₁ y h₁)).unique h₁ h₂
    intro y hnq; obtain ⟨r, hr⟩ := hex y hnq
    exact ⟨r, hr, fun r' hr' ↦ hun y r' r hr' hr⟩
  p_not_q n := by
    rw [← realize_sentPNotQ, ← h.realize_sentence, realize_sentPNotQ]
    exact isBlockModel_altBase.p_not_q n
  p_disjoint m n hne := by
    rw [← realize_sentPDisjoint, ← h.realize_sentence, realize_sentPDisjoint]
    exact isBlockModel_altBase.p_disjoint m n hne
  existsUnique_p r hr n := by
    have hex : ∀ r' : B, holdsQ r' → ∃ y : B, holdsR r' y ∧ holdsP n y := by
      rw [← realize_sentExistsP, ← h.realize_sentence, realize_sentExistsP]
      intro r' hr'; obtain ⟨y, hy, _⟩ := isBlockModel_altBase.existsUnique_p r' hr' n
      exact ⟨y, hy⟩
    have hun : ∀ r' y₁ y₂ : B,
        holdsR r' y₁ → holdsP n y₁ → holdsR r' y₂ → holdsP n y₂ → y₁ = y₂ := by
      rw [← realize_sentUniqueP, ← h.realize_sentence, realize_sentUniqueP]
      intro r' y₁ y₂ hr₁ hp₁ hr₂ hp₂
      exact (isBlockModel_altBase.existsUnique_p r'
        (isBlockModel_altBase.r_left_q r' y₁ hr₁) n).unique ⟨hr₁, hp₁⟩ ⟨hr₂, hp₂⟩
    obtain ⟨y, hy⟩ := hex r hr
    exact ⟨y, hy, fun y' hy' ↦ hun r y' y hy'.1 hy'.2 hy.1 hy.2⟩
  infinite_q k := by
    rw [← realize_sentInfiniteQ, ← h.realize_sentence, realize_sentInfiniteQ]
    exact isBlockModel_altBase.infinite_q k

/-- Any elementary extension of `AltBase` satisfies the block axioms. -/
theorem IsBlockModel.of_elementaryEmbedding {B : Type w} [altLang.Structure B]
    (e : AltBase ↪ₑ[altLang] B) : IsBlockModel B :=
  IsBlockModel.of_elementarilyEquivalent e.elementarilyEquivalent

/-! ### Block Roots and Finite-Reduct Back-and-Forth -/

/-- The unique block root associated with `x : M`: `x` itself if `Q(x)`, and otherwise the unique
`r` with `R(r, x)`. -/
noncomputable def IsBlockModel.rootOf {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) (x : M) : M :=
  let _ := Classical.propDecidable (holdsQ x)
  if hq : holdsQ x then x else (h.not_q_imp_existsUnique_r x hq).choose

/-- Every `Q`-element is its own block root. -/
theorem IsBlockModel.rootOf_of_q {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {x : M} (hq : holdsQ x) : h.rootOf x = x := by
  unfold rootOf; split_ifs; rfl

/-- Every non-`Q` element is attached via `R` to its block root. -/
theorem IsBlockModel.r_rootOf {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {x : M} (hnq : ¬ holdsQ x) : holdsR (h.rootOf x) x := by
  unfold rootOf; split_ifs; exact (h.not_q_imp_existsUnique_r x hnq).choose_spec.1

/-- Every block root satisfies `Q`. -/
theorem IsBlockModel.q_rootOf {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) (x : M) : holdsQ (h.rootOf x) := by
  by_cases hq : holdsQ x
  · rwa [h.rootOf_of_q hq]
  · exact h.r_left_q _ _ (h.r_rootOf hq)

/-- If `R(r, x)` holds, then `r` is the block root of `x`. -/
theorem IsBlockModel.rootOf_eq_of_r {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {r x : M} (hr : holdsR r x) : h.rootOf x = r :=
  (h.not_q_imp_existsUnique_r x (h.r_right_not_q r x hr)).unique
    (h.r_rootOf (h.r_right_not_q r x hr)) hr

/-- Characterization of `R` in terms of `Q` and block roots. -/
theorem IsBlockModel.r_iff_rootOf {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {x y : M} :
    holdsR x y ↔ holdsQ x ∧ ¬ holdsQ y ∧ h.rootOf x = h.rootOf y := by
  refine ⟨fun hr ↦ ⟨h.r_left_q x y hr, h.r_right_not_q x y hr, ?_⟩, ?_⟩
  · rw [h.rootOf_of_q (h.r_left_q x y hr), h.rootOf_eq_of_r hr]
  · rintro ⟨hqx, hnqy, heq⟩; rw [h.rootOf_of_q hqx] at heq; exact heq ▸ h.r_rootOf hnqy

/-- Finite-reduct partial isomorphism condition for tuples in two block models, matching equality,
`Q`, `P n` for all `n < N`, and block membership (`rootOf` equality). -/
structure IsBlockMatch {M₁ : Type u₁} {M₂ : Type u₂} [altLang.Structure M₁] [altLang.Structure M₂]
    (N : ℕ) (h₁ : IsBlockModel M₁) (h₂ : IsBlockModel M₂)
    {ι : Type*} (f₁ : ι → M₁) (f₂ : ι → M₂) : Prop where
  /-- Tuples satisfy the same equalities. -/
  eq_iff : ∀ i j : ι, f₁ i = f₁ j ↔ f₂ i = f₂ j
  /-- Tuples agree on the root predicate `Q`. -/
  q_iff : ∀ i : ι, holdsQ (f₁ i) ↔ holdsQ (f₂ i)
  /-- Tuples agree on `P n` for all `n < N`. -/
  p_iff : ∀ i : ι, ∀ n < N, holdsP n (f₁ i) ↔ holdsP n (f₂ i)
  /-- Tuples agree on sharing a block root. -/
  sameRoot_iff : ∀ i j : ι, h₁.rootOf (f₁ i) = h₁.rootOf (f₁ j) ↔
    h₂.rootOf (f₂ i) = h₂.rootOf (f₂ j)

/-- Matching tuples in block models automatically agree on the attachment relation `R`. -/
theorem IsBlockMatch.r_iff {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    {N : ℕ} {h₁ : IsBlockModel M₁} {h₂ : IsBlockModel M₂}
    {ι : Type*} {f₁ : ι → M₁} {f₂ : ι → M₂} (hm : IsBlockMatch N h₁ h₂ f₁ f₂) (i j : ι) :
    holdsR (f₁ i) (f₁ j) ↔ holdsR (f₂ i) (f₂ j) := by
  rw [h₁.r_iff_rootOf, h₂.r_iff_rootOf]
  exact and_congr (hm.q_iff i) (and_congr (not_congr (hm.q_iff j)) (hm.sameRoot_iff i j))

/-- Symmetry of the block-match relation. -/
theorem IsBlockMatch.symm {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    {N : ℕ} {h₁ : IsBlockModel M₁} {h₂ : IsBlockModel M₂}
    {ι : Type*} {f₁ : ι → M₁} {f₂ : ι → M₂} (hm : IsBlockMatch N h₁ h₂ f₁ f₂) :
    IsBlockMatch N h₂ h₁ f₂ f₁ :=
  ⟨fun i j ↦ (hm.eq_iff i j).symm, fun i ↦ (hm.q_iff i).symm,
    fun i n hn ↦ (hm.p_iff i n hn).symm, fun i j ↦ (hm.sameRoot_iff i j).symm⟩

private theorem IsBlockModel.exists_fresh_root {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {ι : Type*} [Finite ι] (f : ι → M) :
    ∃ r : M, holdsQ r ∧ ∀ i : ι, r ≠ f i := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨r, hrQ, hrNe⟩ := h.infinite_q k (f ∘ e.symm)
  exact ⟨r, hrQ, fun i ↦ by simpa [e.symm_apply_apply] using hrNe (e i)⟩

private theorem IsBlockModel.exists_fresh_above {M : Type w} [altLang.Structure M]
    (h : IsBlockModel M) {r : M} (hr : holdsQ r) (N : ℕ) {ι : Type*} [Finite ι] (f : ι → M) :
    ∃ y : M, holdsR r y ∧ (∀ n < N, ¬ holdsP n y) ∧ ∀ i : ι, y ≠ f i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let g : ℕ → M := fun m ↦ (h.existsUnique_p r hr (N + m)).choose
  have hg : ∀ m : ℕ, holdsR r (g m) ∧ holdsP (N + m) (g m) :=
    fun m ↦ (h.existsUnique_p r hr (N + m)).choose_spec.1
  have hginj : Function.Injective g := fun m₁ m₂ heq ↦ by
    by_contra hne
    exact h.p_disjoint (N + m₁) (N + m₂) (by omega) (g m₁) (hg m₁).2 (heq ▸ (hg m₂).2)
  obtain ⟨_, ⟨m, rfl⟩, hnotmem⟩ :=
    (Set.infinite_range_of_injective hginj).exists_notMem_finset (Finset.univ.image f)
  exact ⟨g m, (hg m).1, fun n hn ↦ h.p_disjoint (N + m) n (by omega) (g m) (hg m).2,
    fun i heq ↦ hnotmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)⟩

private theorem p_iff_of_holdsP {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    (h₁ : IsBlockModel M₁) (h₂ : IsBlockModel M₂) {n : ℕ} {x : M₁} {y : M₂}
    (hx : holdsP n x) (hy : holdsP n y) (m : ℕ) : holdsP m x ↔ holdsP m y := by
  by_cases hmn : m = n
  · subst hmn; exact iff_of_true hx hy
  · exact iff_of_false (h₁.p_disjoint n m (Ne.symm hmn) x hx)
      (h₂.p_disjoint n m (Ne.symm hmn) y hy)

private theorem IsBlockMatch.exists_extend {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    {N : ℕ} {h₁ : IsBlockModel M₁} {h₂ : IsBlockModel M₂}
    {ι : Type*} [Finite ι] {f₁ : ι → M₁} {f₂ : ι → M₂}
    (hm : IsBlockMatch N h₁ h₂ f₁ f₂) (x : M₁) :
    ∃ y : M₂,
      (∀ i : ι, x = f₁ i ↔ y = f₂ i) ∧ (holdsQ x ↔ holdsQ y) ∧
      (∀ n < N, holdsP n x ↔ holdsP n y) ∧
      (∀ i : ι, h₁.rootOf x = h₁.rootOf (f₁ i) ↔ h₂.rootOf y = h₂.rootOf (f₂ i)) := by
  by_cases hmem : ∃ i : ι, x = f₁ i
  · obtain ⟨i, rfl⟩ := hmem
    exact ⟨f₂ i, fun j ↦ hm.eq_iff i j, hm.q_iff i, hm.p_iff i, fun j ↦ hm.sameRoot_iff i j⟩
  push Not at hmem
  by_cases hroot : ∃ i : ι, h₁.rootOf x = h₁.rootOf (f₁ i)
  · obtain ⟨i₀, hi₀⟩ := hroot
    let r₂ : M₂ := h₂.rootOf (f₂ i₀)
    have hr₂ : holdsQ r₂ := h₂.q_rootOf (f₂ i₀)
    by_cases hqx : holdsQ x
    · refine ⟨r₂, fun j ↦ iff_of_false (hmem j) ?_, iff_of_true hqx hr₂, fun n _ ↦
        iff_of_false (fun hp ↦ h₁.p_not_q n x hp hqx) (fun hp ↦ h₂.p_not_q n r₂ hp hr₂),
        fun j ↦ by rw [hi₀, h₂.rootOf_of_q hr₂]; exact hm.sameRoot_iff i₀ j⟩
      intro heq
      have hqfj₂ : holdsQ (f₂ j) := heq ▸ hr₂
      have hsr₁ : h₁.rootOf (f₁ i₀) = h₁.rootOf (f₁ j) :=
        (hm.sameRoot_iff i₀ j).mpr (by rw [h₂.rootOf_of_q hqfj₂, ← heq])
      exact hmem j (by
        rw [← h₁.rootOf_of_q hqx, hi₀, hsr₁, h₁.rootOf_of_q ((hm.q_iff j).mpr hqfj₂)])
    · by_cases hp : ∃ n < N, holdsP n x
      · obtain ⟨n, hn, hpn⟩ := hp
        obtain ⟨y, ⟨hry, hpny⟩, _⟩ := h₂.existsUnique_p r₂ hr₂ n
        have hnqy : ¬ holdsQ y := h₂.r_right_not_q r₂ y hry
        have hyr : h₂.rootOf y = r₂ := h₂.rootOf_eq_of_r hry
        refine ⟨y, fun j ↦ iff_of_false (hmem j) ?_, iff_of_false hqx hnqy,
          fun m _ ↦ p_iff_of_holdsP h₁ h₂ hpn hpny m,
          fun j ↦ by rw [hi₀, hyr]; exact hm.sameRoot_iff i₀ j⟩
        intro heq
        have hsr₁ : h₁.rootOf (f₁ i₀) = h₁.rootOf (f₁ j) :=
          (hm.sameRoot_iff i₀ j).mpr (by rw [← heq, hyr])
        have hrfj : holdsR (h₁.rootOf x) (f₁ j) := by
          rw [hi₀, hsr₁]; exact h₁.r_rootOf ((hm.q_iff j).not.mpr (heq ▸ hnqy))
        exact hmem j ((h₁.existsUnique_p (h₁.rootOf x) (h₁.q_rootOf x) n).unique
          ⟨h₁.r_rootOf hqx, hpn⟩ ⟨hrfj, (hm.p_iff j n hn).mpr (heq ▸ hpny)⟩)
      · push Not at hp
        obtain ⟨y, hry, hpny, hney⟩ := h₂.exists_fresh_above hr₂ N f₂
        exact ⟨y, fun j ↦ iff_of_false (hmem j) (hney j),
          iff_of_false hqx (h₂.r_right_not_q r₂ y hry),
          fun m hmN ↦ iff_of_false (hp m hmN) (hpny m hmN),
          fun j ↦ by rw [hi₀, h₂.rootOf_eq_of_r hry]; exact hm.sameRoot_iff i₀ j⟩
  · push Not at hroot
    obtain ⟨r₂, hr₂, hr₂_ne⟩ := h₂.exists_fresh_root (fun i ↦ h₂.rootOf (f₂ i))
    have mk : ∀ (y : M₂), h₂.rootOf y = r₂ → (holdsQ x ↔ holdsQ y) →
        (∀ n < N, holdsP n x ↔ holdsP n y) →
        (∀ i : ι, x = f₁ i ↔ y = f₂ i) ∧ (holdsQ x ↔ holdsQ y) ∧
        (∀ n < N, holdsP n x ↔ holdsP n y) ∧
        (∀ i : ι, h₁.rootOf x = h₁.rootOf (f₁ i) ↔ h₂.rootOf y = h₂.rootOf (f₂ i)) :=
      fun y hyr hq hp ↦
        ⟨fun i ↦ iff_of_false (hmem i) fun hyeq ↦ hr₂_ne i (hyr ▸ congrArg h₂.rootOf hyeq),
          hq, hp, fun i ↦ iff_of_false (hroot i) (hyr ▸ hr₂_ne i)⟩
    by_cases hqx : holdsQ x
    · exact ⟨r₂, mk r₂ (h₂.rootOf_of_q hr₂) (iff_of_true hqx hr₂)
        fun n _ ↦ iff_of_false (fun hp ↦ h₁.p_not_q n x hp hqx)
          (fun hp ↦ h₂.p_not_q n r₂ hp hr₂)⟩
    · by_cases hp : ∃ n < N, holdsP n x
      · obtain ⟨n, _, hpn⟩ := hp
        obtain ⟨y, ⟨hry, hpny⟩, _⟩ := h₂.existsUnique_p r₂ hr₂ n
        exact ⟨y, mk y (h₂.rootOf_eq_of_r hry) (iff_of_false hqx (h₂.r_right_not_q r₂ y hry))
          fun m _ ↦ p_iff_of_holdsP h₁ h₂ hpn hpny m⟩
      · push Not at hp
        obtain ⟨y, ⟨hry, hpNy⟩, _⟩ := h₂.existsUnique_p r₂ hr₂ N
        exact ⟨y, mk y (h₂.rootOf_eq_of_r hry) (iff_of_false hqx (h₂.r_right_not_q r₂ y hry))
          fun m hmN ↦ iff_of_false (hp m hmN) (h₂.p_disjoint N m (by omega) y hpNy)⟩

private theorem option_eq_iff {α β ι : Type*} {a : α} {b : β} {f : ι → α} {g : ι → β}
    (hfg : ∀ i j, f i = f j ↔ g i = g j) (hab : ∀ i, a = f i ↔ b = g i) (o₁ o₂ : Option ι) :
    Option.elim o₁ a f = Option.elim o₂ a f ↔ Option.elim o₁ b g = Option.elim o₂ b g := by
  cases o₁ <;> cases o₂
  · simp
  · exact hab _
  · simpa [eq_comm] using hab _
  · exact hfg _ _

private theorem IsBlockMatch.snoc {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    {N : ℕ} {h₁ : IsBlockModel M₁} {h₂ : IsBlockModel M₂}
    {α : Type*} {k : ℕ} {v₁ : α → M₁} {xs₁ : Fin k → M₁} {v₂ : α → M₂} {xs₂ : Fin k → M₂}
    (hm : IsBlockMatch N h₁ h₂ (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂)) {x : M₁} {y : M₂}
    (heq : ∀ i, x = Sum.elim v₁ xs₁ i ↔ y = Sum.elim v₂ xs₂ i)
    (hq : holdsQ x ↔ holdsQ y) (hp : ∀ n < N, holdsP n x ↔ holdsP n y)
    (hsr : ∀ i, h₁.rootOf x = h₁.rootOf (Sum.elim v₁ xs₁ i) ↔
      h₂.rootOf y = h₂.rootOf (Sum.elim v₂ xs₂ i)) :
    IsBlockMatch N h₁ h₂ (Sum.elim v₁ (Fin.snoc xs₁ x)) (Sum.elim v₂ (Fin.snoc xs₂ y)) := by
  let split : α ⊕ Fin (k + 1) → Option (α ⊕ Fin k)
    | .inl a => some (.inl a)
    | .inr j => Fin.lastCases none (fun i ↦ some (.inr i)) j
  have hval₁ : ∀ u, Sum.elim v₁ (Fin.snoc xs₁ x) u = Option.elim (split u) x (Sum.elim v₁ xs₁) := by
    rintro (_ | j); · rfl
    · refine Fin.lastCases ?_ ?_ j <;> simp [split]
  have hval₂ : ∀ u, Sum.elim v₂ (Fin.snoc xs₂ y) u = Option.elim (split u) y (Sum.elim v₂ xs₂) := by
    rintro (_ | j); · rfl
    · refine Fin.lastCases ?_ ?_ j <;> simp [split]
  refine ⟨fun u₁ u₂ ↦ ?_, fun u ↦ ?_, fun u n hn ↦ ?_, fun u₁ u₂ ↦ ?_⟩
  · rw [hval₁ u₁, hval₁ u₂, hval₂ u₁, hval₂ u₂]
    exact option_eq_iff hm.eq_iff heq (split u₁) (split u₂)
  · rw [hval₁ u, hval₂ u]; cases split u with | none => exact hq | some i => exact hm.q_iff i
  · rw [hval₁ u, hval₂ u]
    cases split u with | none => exact hp n hn | some i => exact hm.p_iff i n hn
  · have hr₁ : ∀ u, h₁.rootOf (Sum.elim v₁ (Fin.snoc xs₁ x) u) =
        Option.elim (split u) (h₁.rootOf x) (fun i ↦ h₁.rootOf (Sum.elim v₁ xs₁ i)) := fun u ↦ by
      rw [hval₁ u]; cases split u <;> rfl
    have hr₂ : ∀ u, h₂.rootOf (Sum.elim v₂ (Fin.snoc xs₂ y) u) =
        Option.elim (split u) (h₂.rootOf y) (fun i ↦ h₂.rootOf (Sum.elim v₂ xs₂ i)) := fun u ↦ by
      rw [hval₂ u]; cases split u <;> rfl
    rw [hr₁ u₁, hr₁ u₂, hr₂ u₁, hr₂ u₂]
    exact option_eq_iff hm.sameRoot_iff hsr (split u₁) (split u₂)

/-- Strict upper bound on the indices `n` of predicates `P n` occurring in a finitary
`altLang`-formula. -/
def predBound {α : Type*} : ∀ {k : ℕ}, altLang.BoundedFormula α k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel .Q _ => 0
  | _, .rel .R _ => 0
  | _, .rel (.P n) _ => n + 1
  | _, .imp φ ψ => max (predBound φ) (predBound ψ)
  | _, .all φ => predBound φ

private def termToVar {α : Type*} : altLang.Term α → α
  | .var a => a
  | .func f _ => f.elim

private theorem term_realize_eq {M : Type w} [altLang.Structure M] {α : Type*}
    (t : altLang.Term α) (v : α → M) : t.realize v = v (termToVar t) := by
  cases t with | var _ => rfl | func f _ => exact f.elim

/-- Finite-reduct back-and-forth invariance: any finitary `altLang`-formula whose predicate indices
lie strictly below `N` has the same truth value under matching tuples in any two block models. -/
theorem IsBlockMatch.realize_iff {M₁ : Type u₁} {M₂ : Type u₂}
    [altLang.Structure M₁] [altLang.Structure M₂]
    {h₁ : IsBlockModel M₁} {h₂ : IsBlockModel M₂} {α : Type*} [Finite α] :
    ∀ {k : ℕ} (φ : altLang.BoundedFormula α k) {N : ℕ}, predBound φ ≤ N →
      ∀ {v₁ : α → M₁} {xs₁ : Fin k → M₁} {v₂ : α → M₂} {xs₂ : Fin k → M₂},
      IsBlockMatch N h₁ h₂ (Sum.elim v₁ xs₁) (Sum.elim v₂ xs₂) →
      (φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂)
  | _, .falsum, _, _, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, _, _, _, _, _, hm => by
    simp only [BoundedFormula.Realize, term_realize_eq]
    exact hm.eq_iff (termToVar t₁) (termToVar t₂)
  | _, .rel r ts, N, hN, v₁, xs₁, v₂, xs₂, hm => by
    cases r with
    | Q =>
      simp only [BoundedFormula.Realize, term_realize_eq]
      rw [vec1_eq (fun j : Fin 1 ↦ Sum.elim v₁ xs₁ (termToVar (ts j))),
        vec1_eq (fun j : Fin 1 ↦ Sum.elim v₂ xs₂ (termToVar (ts j)))]
      exact hm.q_iff (termToVar (ts 0))
    | R =>
      simp only [BoundedFormula.Realize, term_realize_eq]
      rw [vec2_eq (fun j : Fin 2 ↦ Sum.elim v₁ xs₁ (termToVar (ts j))),
        vec2_eq (fun j : Fin 2 ↦ Sum.elim v₂ xs₂ (termToVar (ts j)))]
      exact hm.r_iff (termToVar (ts 0)) (termToVar (ts 1))
    | P n =>
      simp only [BoundedFormula.Realize, term_realize_eq]
      rw [vec1_eq (fun j : Fin 1 ↦ Sum.elim v₁ xs₁ (termToVar (ts j))),
        vec1_eq (fun j : Fin 1 ↦ Sum.elim v₂ xs₂ (termToVar (ts j)))]
      exact hm.p_iff (termToVar (ts 0)) n (Nat.lt_of_succ_le hN)
  | _, .imp φ ψ, N, hN, v₁, xs₁, v₂, xs₂, hm => by
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (IsBlockMatch.realize_iff φ (le_trans (le_max_left _ _) hN) hm)
      (IsBlockMatch.realize_iff ψ (le_trans (le_max_right _ _) hN) hm)
  | _, .all φ, N, hN, v₁, xs₁, v₂, xs₂, hm => by
    simp only [BoundedFormula.realize_all]
    refine ⟨fun hall y ↦ ?_, fun hall x ↦ ?_⟩
    · obtain ⟨x, heq, hq, hp, hsr⟩ := hm.symm.exists_extend y
      exact (IsBlockMatch.realize_iff φ hN (hm.snoc (fun i ↦ (heq i).symm) hq.symm
        (fun n hn ↦ (hp n hn).symm) (fun i ↦ (hsr i).symm))).mp (hall x)
    · obtain ⟨y, heq, hq, hp, hsr⟩ := hm.exists_extend x
      exact (IsBlockMatch.realize_iff φ hN (hm.snoc heq hq hp hsr)).mpr (hall y)

/-- Model completeness of the block theory: every `altLang`-embedding between two models of
`IsBlockModel` is an elementary embedding. -/
def IsBlockModel.toElementaryEmbedding
    {B : Type u₁} {C : Type u₂} [altLang.Structure B] [altLang.Structure C]
    (hB : IsBlockModel B) (hC : IsBlockModel C) (j : B ↪[altLang] C) :
    B ↪ₑ[altLang] C where
  toFun := j
  map_formula' := by
    intro n φ v
    have hq_map : ∀ x : B, holdsQ (j x) ↔ holdsQ x := fun x ↦ by
      rw [holdsQ_def, holdsQ_def, ← j.map_rel AltRel.Q ![x], vec1_eq (j ∘ ![x])]; rfl
    have hr_map : ∀ x y : B, holdsR (j x) (j y) ↔ holdsR x y := fun x y ↦ by
      rw [holdsR_def, holdsR_def, ← j.map_rel AltRel.R ![x, y], vec2_eq (j ∘ ![x, y])]; rfl
    have hp_map : ∀ m (x : B), holdsP m (j x) ↔ holdsP m x := fun m x ↦ by
      rw [holdsP_def, holdsP_def, ← j.map_rel (AltRel.P m) ![x], vec1_eq (j ∘ ![x])]; rfl
    have hroot : ∀ x : B, hC.rootOf (j x) = j (hB.rootOf x) := fun x ↦ by
      by_cases hq : holdsQ x
      · rw [hB.rootOf_of_q hq, hC.rootOf_of_q ((hq_map x).mpr hq)]
      · exact hC.rootOf_eq_of_r ((hr_map (hB.rootOf x) x).mpr (hB.r_rootOf hq))
    have hm : IsBlockMatch (predBound φ) hB hC
        (Sum.elim v (default : Fin 0 → B)) (Sum.elim (j ∘ v) (default : Fin 0 → C)) := by
      have hcomp : Sum.elim (j ∘ v) (default : Fin 0 → C) =
          j ∘ Sum.elim v (default : Fin 0 → B) := by
        funext u; cases u with | inl _ => rfl | inr i => exact Fin.elim0 i
      rw [hcomp]
      refine ⟨fun _ _ ↦ j.injective.eq_iff.symm, fun _ ↦ (hq_map _).symm,
        fun _ m _ ↦ (hp_map m _).symm, fun _ _ ↦ ?_⟩
      simp only [Function.comp_apply, hroot]; exact j.injective.eq_iff.symm
    exact (IsBlockMatch.realize_iff φ le_rfl hm).symm

@[simp]
theorem IsBlockModel.toElementaryEmbedding_apply
    {B : Type u₁} {C : Type u₂} [altLang.Structure B] [altLang.Structure C]
    (hB : IsBlockModel B) (hC : IsBlockModel C) (j : B ↪[altLang] C) (x : B) :
    hB.toElementaryEmbedding hC j x = j x := rfl

/-! ### Three Proper Elementary Extensions of Block Models -/

private theorem infinite_q_of_inj {B : Type u₁} {C : Type u₂}
    [altLang.Structure B] [altLang.Structure C]
    (hB : IsBlockModel B) (j : B → C) (hinj : Function.Injective j)
    (hQ : ∀ b : B, holdsQ b → holdsQ (j b)) :
    ∀ (k : ℕ) (xs : Fin k → C), ∃ r : C, holdsQ r ∧ ∀ i : Fin k, r ≠ xs i := by
  classical
  obtain ⟨b₀, _, _⟩ := hB.infinite_q 0 Fin.elim0
  intro k xs
  let xsB : Fin k → B := fun i ↦ if h : ∃ b : B, j b = xs i then h.choose else b₀
  obtain ⟨r, hrQ, hrNe⟩ := hB.infinite_q k xsB
  refine ⟨j r, hQ r hrQ, fun i heq ↦ ?_⟩
  have hex : ∃ b : B, j b = xs i := ⟨r, heq⟩
  have hchoose : j (xsB i) = xs i := by dsimp only [xsB]; split_ifs; exact hex.choose_spec
  exact hrNe i (hinj (heq.trans hchoose.symm))

/-- The `altLang`-structure obtained from `B` by adjoining one disjoint standard block
`Option ℕ`. -/
@[instance_reducible]
def addStandardBlockStruct (B : Type w) [altLang.Structure B] :
    altLang.Structure (B ⊕ Option ℕ) where
  funMap f := f.elim
  RelMap
    | .Q, v => match v 0 with | .inl b => holdsQ b | .inr o => o = none
    | .R, v => match v 0, v 1 with
      | .inl b₁, .inl b₂ => holdsR b₁ b₂
      | .inr o₁, .inr o₂ => o₁ = none ∧ o₂.isSome
      | _, _ => False
    | .P n, v => match v 0 with | .inl b => holdsP n b | .inr o => o = some n

private theorem isBlockModel_addStandardBlock {B : Type w} [altLang.Structure B]
    (hB : IsBlockModel B) :
    @IsBlockModel (B ⊕ Option ℕ) (addStandardBlockStruct B) := by
  let _ : altLang.Structure (B ⊕ Option ℕ) := addStandardBlockStruct B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, infinite_q_of_inj hB Sum.inl Sum.inl_injective fun _ h ↦ h⟩
  · rintro (b₁ | o₁) (b₂ | o₂) hr
    · exact hB.r_left_q b₁ b₂ hr
    · exact hr.elim
    · exact hr.elim
    · exact hr.1
  · rintro (b₁ | o₁) (b₂ | o₂) hr hq
    · exact hB.r_right_not_q b₁ b₂ hr hq
    · exact hr.elim
    · exact hr.elim
    · change o₂ = none at hq; have : o₂.isSome := hr.2; simp [hq] at this
  · rintro (b | o) hnq
    · obtain ⟨r, hr, hun⟩ := hB.not_q_imp_existsUnique_r b hnq
      refine ⟨Sum.inl r, hr, ?_⟩
      rintro (r' | _) hr'; · exact congrArg Sum.inl (hun r' hr')
      · exact hr'.elim
    · refine ⟨Sum.inr none, ⟨rfl, Option.isSome_iff_ne_none.mpr hnq⟩, ?_⟩
      rintro (_ | _) hr'; · exact hr'.elim
      · exact congrArg Sum.inr hr'.1
  · rintro n (b | o) hp hq
    · exact hB.p_not_q n b hp hq
    · change o = some n at hp; change o = none at hq; simp [hq] at hp
  · rintro m n hne (b | o) hm hn
    · exact hB.p_disjoint m n hne b hm hn
    · change o = some m at hm; change o = some n at hn
      exact hne (Option.some.inj (hm.symm.trans hn))
  · rintro (r | o) hr n
    · obtain ⟨y, hy, hun⟩ := hB.existsUnique_p r hr n
      refine ⟨Sum.inl y, hy, ?_⟩
      rintro (y' | _) ⟨hr', hp'⟩; · exact congrArg Sum.inl (hun y' ⟨hr', hp'⟩)
      · exact hr'.elim
    · change o = none at hr
      refine ⟨Sum.inr (some n), ⟨⟨hr, rfl⟩, rfl⟩, ?_⟩
      rintro (_ | _) ⟨hr', hp'⟩; · exact hr'.elim
      · exact congrArg Sum.inr hp'

/-- Adjoining a disjoint standard block `Option ℕ` to any elementary extension `B` of `AltBase`
yields a proper elementary extension falsifying `altSentence`. -/
theorem addStandardBlock_elementaryEmbedding {B : Type w} [altLang.Structure B]
    (e : AltBase ↪ₑ[altLang] B) :
    ∃ (_ : altLang.Structure (B ⊕ Option ℕ)) (j : B ↪ₑ[altLang] (B ⊕ Option ℕ)),
      (∀ x, j x = Sum.inl x) ∧ ¬ Function.Surjective j ∧
        ¬ SentenceInf.Realize altSentence (B ⊕ Option ℕ) := by
  let _ : altLang.Structure (B ⊕ Option ℕ) := addStandardBlockStruct B
  have hB : IsBlockModel B := IsBlockModel.of_elementaryEmbedding e
  let emb : B ↪[altLang] (B ⊕ Option ℕ) :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_fun' := fun f _ ↦ f.elim
      map_rel' := by
        intro _ r v
        cases r with
        | Q => rw [vec1_eq v]; rfl
        | R => rw [vec2_eq v]; rfl
        | P _ => rw [vec1_eq v]; rfl }
  refine ⟨addStandardBlockStruct B,
    hB.toElementaryEmbedding (isBlockModel_addStandardBlock hB) emb,
    fun _ ↦ rfl, fun hsurj ↦ ?_, ?_⟩
  · obtain ⟨_, hb⟩ := hsurj (Sum.inr none); exact Sum.inl_ne_inr hb
  · rw [realize_altSentence_iff]
    intro hall; obtain ⟨y, hry, hnotp⟩ := hall (Sum.inr none) rfl
    cases y with
    | inl _ => exact hry
    | inr o => cases o with
      | none => exact absurd hry.2 (by decide)
      | some n => exact hnotp n rfl

/-- The `altLang`-structure obtained from `B` by attaching one new non-standard element `Sum.inr i`
to `target i : B` for each `i : I`. -/
@[instance_reducible]
def attachNonstandardStruct {B : Type w} [altLang.Structure B] {I : Type w}
    (target : I → B) : altLang.Structure (B ⊕ I) where
  funMap f := f.elim
  RelMap
    | .Q, v => match v 0 with | .inl b => holdsQ b | .inr _ => False
    | .R, v => match v 0, v 1 with
      | .inl b₁, .inl b₂ => holdsR b₁ b₂
      | .inl b₁, .inr i => b₁ = target i
      | _, _ => False
    | .P n, v => match v 0 with | .inl b => holdsP n b | .inr _ => False

private theorem isBlockModel_attachNonstandard {B : Type w} [altLang.Structure B] {I : Type w}
    (hB : IsBlockModel B) (target : I → B) (htarget : ∀ i : I, holdsQ (target i)) :
    @IsBlockModel (B ⊕ I) (attachNonstandardStruct target) := by
  let _ : altLang.Structure (B ⊕ I) := attachNonstandardStruct target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, infinite_q_of_inj hB Sum.inl Sum.inl_injective fun _ h ↦ h⟩
  · rintro (b₁ | _) (b₂ | i₂) hr
    · exact hB.r_left_q b₁ b₂ hr
    · change b₁ = target i₂ at hr; exact hr ▸ htarget i₂
    · exact hr.elim
    · exact hr.elim
  · rintro (b₁ | _) (b₂ | _) hr hq
    · exact hB.r_right_not_q b₁ b₂ hr hq
    · exact hq
    · exact hr.elim
    · exact hr.elim
  · rintro (b | i) hnq
    · obtain ⟨r₀, hr₀, hun⟩ := hB.not_q_imp_existsUnique_r b hnq
      refine ⟨Sum.inl r₀, hr₀, ?_⟩
      rintro (r' | _) hr'; · exact congrArg Sum.inl (hun r' hr')
      · exact hr'.elim
    · refine ⟨Sum.inl (target i), rfl, ?_⟩
      rintro (r' | _) hr'; · exact congrArg Sum.inl hr'
      · exact hr'.elim
  · rintro n (b | _) hp hq; · exact hB.p_not_q n b hp hq
    · exact hp.elim
  · rintro m n hne (b | _) hm hn; · exact hB.p_disjoint m n hne b hm hn
    · exact hm.elim
  · rintro (r | _) hr n
    · obtain ⟨y, hy, hun⟩ := hB.existsUnique_p r hr n
      refine ⟨Sum.inl y, hy, ?_⟩
      rintro (y' | _) ⟨hr', hp'⟩; · exact congrArg Sum.inl (hun y' ⟨hr', hp'⟩)
      · exact hp'.elim
    · exact hr.elim

private def attachNonstandardElemEmb {B : Type w} [altLang.Structure B] {I : Type w}
    (hB : IsBlockModel B) (target : I → B) (htarget : ∀ i : I, holdsQ (target i)) :
    @ElementaryEmbedding altLang B (B ⊕ I) _ (attachNonstandardStruct target) :=
  let _ : altLang.Structure (B ⊕ I) := attachNonstandardStruct target
  let emb : B ↪[altLang] (B ⊕ I) :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_fun' := fun f _ ↦ f.elim
      map_rel' := by
        intro _ r v
        cases r with
        | Q => rw [vec1_eq v]; rfl
        | R => rw [vec2_eq v]; rfl
        | P _ => rw [vec1_eq v]; rfl }
  hB.toElementaryEmbedding (isBlockModel_attachNonstandard hB target htarget) emb

/-- Attaching one new non-standard element to every `Q`-element of an elementary extension `B` of
`AltBase` yields a proper elementary extension satisfying `altSentence`. -/
theorem addNonstandardToAll_elementaryEmbedding {B : Type w} [altLang.Structure B]
    (e : AltBase ↪ₑ[altLang] B) :
    ∃ (_ : altLang.Structure (B ⊕ { r : B // holdsQ r }))
      (j : B ↪ₑ[altLang] (B ⊕ { r : B // holdsQ r })),
      (∀ x, j x = Sum.inl x) ∧ ¬ Function.Surjective j ∧
        SentenceInf.Realize altSentence (B ⊕ { r : B // holdsQ r }) := by
  let _ : altLang.Structure (B ⊕ { r : B // holdsQ r }) :=
    attachNonstandardStruct (Subtype.val : { r : B // holdsQ r } → B)
  have hB : IsBlockModel B := IsBlockModel.of_elementaryEmbedding e
  refine ⟨attachNonstandardStruct Subtype.val,
    attachNonstandardElemEmb hB Subtype.val (fun r ↦ r.2),
    fun _ ↦ rfl, fun hsurj ↦ ?_, ?_⟩
  · obtain ⟨r₀, hr₀, _⟩ := hB.infinite_q 0 Fin.elim0
    obtain ⟨_, hb⟩ := hsurj (Sum.inr ⟨r₀, hr₀⟩); exact Sum.inl_ne_inr hb
  · rw [realize_altSentence_iff]
    rintro (r | _) hr; · exact ⟨Sum.inr ⟨r, hr⟩, rfl, fun _ h ↦ h⟩
    · exact hr.elim

/-- The `altLang`-structure on `Option B` attaching one new non-standard element `none` to a fixed
root `a : B`. -/
@[instance_reducible]
def addNonstandardToRootStruct {B : Type w} [altLang.Structure B] (a : B) :
    altLang.Structure (Option B) where
  funMap f := f.elim
  RelMap
    | .Q, v => match v 0 with | some b => holdsQ b | none => False
    | .R, v => match v 0, v 1 with
      | some b₁, some b₂ => holdsR b₁ b₂
      | some b₁, none => b₁ = a
      | _, _ => False
    | .P n, v => match v 0 with | some b => holdsP n b | none => False

/-- Attaching one new non-standard element `none` to a single root `a` of an elementary extension
`B` of `AltBase` yields a proper elementary embedding `B ↪ₑ[altLang] Option B`. -/
theorem addNonstandardToRoot_elementaryEmbedding {B : Type w} [altLang.Structure B]
    (e : AltBase ↪ₑ[altLang] B) {a : B} (ha : holdsQ a) :
    ∃ (_ : altLang.Structure (Option B)) (j : B ↪ₑ[altLang] Option B),
      (∀ x, j x = some x) ∧ ¬ Function.Surjective j ∧
        holdsR (j a) (none : Option B) ∧ ∀ n : ℕ, ¬ holdsP n (none : Option B) := by
  let _ : altLang.Structure (Option B) := addNonstandardToRootStruct a
  let _ : altLang.Structure (B ⊕ PUnit.{w + 1}) :=
    attachNonstandardStruct (fun _ : PUnit.{w + 1} ↦ a)
  have hB : IsBlockModel B := IsBlockModel.of_elementaryEmbedding e
  let jSum : B ↪ₑ[altLang] (B ⊕ PUnit.{w + 1}) :=
    attachNonstandardElemEmb hB (fun _ : PUnit.{w + 1} ↦ a) (fun _ ↦ ha)
  let eqv : (B ⊕ PUnit.{w + 1}) ≃[altLang] Option B :=
    { toFun := fun x ↦ match x with | .inl b => some b | .inr _ => none
      invFun := fun x ↦ match x with | some b => .inl b | none => .inr PUnit.unit
      left_inv := by rintro (_ | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl
      map_fun' := fun f _ ↦ f.elim
      map_rel' := by
        intro _ r v; cases r with
        | Q => rw [vec1_eq v]; cases v 0 <;> rfl
        | R => rw [vec2_eq v]; cases v 0 <;> cases v 1 <;> rfl
        | P _ => rw [vec1_eq v]; cases v 0 <;> rfl }
  refine ⟨addNonstandardToRootStruct a, eqv.toElementaryEmbedding.comp jSum,
    fun _ ↦ rfl, fun hsurj ↦ ?_, rfl, fun _ h ↦ h⟩
  obtain ⟨b, hb⟩ := hsurj none; exact Option.some_ne_none b hb

/-! ### Main Theorem -/

/-- There exist a countable relational language `L`, an $\mathcal{L}_{\omega_1,\omega}$ sentence
`ψ`, and a countable `L`-structure `A` such that for every elementary extension `B` of `A` in any
universe `w`, if `B ⊨ ψ` then `B` admits a proper elementary extension `C ⊨ ¬ ψ`, and if
`B ⊨ ¬ ψ` then `B` admits a proper elementary extension `C ⊨ ψ`. -/
theorem theorem_alternation :
    ∃ (L : Language.{0, 0}) (ψ : L.Sentenceω) (A : Type) (_ : L.Structure A),
      L.IsRelational ∧ Countable L.Symbols ∧ Countable A ∧
      (∀ (B : Type w) [L.Structure B], (A ↪ₑ[L] B) → SentenceInf.Realize ψ B →
        ∃ (C : Type w) (_ : L.Structure C) (j : B ↪ₑ[L] C),
          ¬ Function.Surjective j ∧ SentenceInf.Realize ψ.not C) ∧
      (∀ (B : Type w) [L.Structure B], (A ↪ₑ[L] B) → SentenceInf.Realize ψ.not B →
        ∃ (C : Type w) (_ : L.Structure C) (j : B ↪ₑ[L] C),
          ¬ Function.Surjective j ∧ SentenceInf.Realize ψ C) := by
  refine ⟨altLang, altSentence, AltBase, altBaseStruct, isRelational_altLang,
    instCountableAltLangSymbols, countable_altBase, ?_, ?_⟩
  · intro B _ e _
    obtain ⟨S, j, _, hns, hnot⟩ := addStandardBlock_elementaryEmbedding e
    exact ⟨B ⊕ Option ℕ, S, j, hns, SentenceInf.realize_not.mpr hnot⟩
  · intro B _ e _
    obtain ⟨S, j, _, hns, hsat⟩ := addNonstandardToAll_elementaryEmbedding e
    exact ⟨B ⊕ { r : B // holdsQ r }, S, j, hns, hsat⟩

end Papers.arxiv_2209_05615
